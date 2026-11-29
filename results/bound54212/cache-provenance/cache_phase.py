from pathlib import Path
import argparse
import fcntl
import hashlib
import io
import json
import os
import shutil
import signal
import subprocess
import tarfile
import time
import traceback

base = Path('/tmp/oec/pnp-54212-bound/setup')
parser = argparse.ArgumentParser()
parser.add_argument('phase', choices=['pack', 'restore'])
parser.add_argument('--materialize-bytes', type=int, default=0)
args = parser.parse_args()
pid = os.getpid()
started = time.monotonic()
held = []

def seal(fd):
    fcntl.fcntl(fd, 1033, 0x0001 | 0x0002 | 0x0004 | 0x0008)

def save(name, value):
    (base / name).write_text(json.dumps(value, indent=2) + '\n')
    print(json.dumps(value), flush=True)

def digest_stream(stream):
    digest = hashlib.sha256()
    while chunk := stream.read(1024 * 1024):
        digest.update(chunk)
    return digest.hexdigest()

try:
    if args.phase == 'pack':
        old_pid = int((base / 'verifier-memfd.pid').read_text())
        manifest_path = base / 'verifier-restored-manifest.jsonl'
        if not manifest_path.exists():
            manifest_path = base / 'verifier-handoff-manifest.jsonl'
        entries = [entry for line in manifest_path.read_text().splitlines()
                   if isinstance((entry := json.loads(line)).get('fd'), int)]
        fd = os.memfd_create('pequalnp-compressed-verifier-cache', os.MFD_ALLOW_SEALING)
        held.append(fd)
        with (base / 'cache-pack-zstd.stderr').open('w') as err:
            compressor = subprocess.Popen(['zstd', '-3', '-q', '-c'], stdin=subprocess.PIPE, stdout=fd, stderr=err)
            with tarfile.open(fileobj=compressor.stdin, mode='w|') as archive:
                manifest = json.dumps(entries).encode()
                info = tarfile.TarInfo('manifest.json')
                info.size = len(manifest)
                archive.addfile(info, io.BytesIO(manifest))
                for index, entry in enumerate(entries):
                    path = Path(entry['path'])
                    if not path.is_symlink() or str(path.readlink()).split('/')[2] != str(old_pid):
                        raise RuntimeError('unexpected verifier-only holder link')
                    info = tarfile.TarInfo(str(index))
                    info.size = entry['bytes']
                    info.mode = 0o444
                    with path.open('rb') as stream:
                        archive.addfile(info, stream)
            compressor.stdin.close()
            if compressor.wait() != 0:
                raise RuntimeError('compression failed')
        seal(fd)
        archive_path = '/proc/' + str(pid) + '/fd/' + str(fd)
        with (base / 'cache-pack-verify-zstd.stderr').open('w') as err:
            reader = subprocess.Popen(['zstd', '-d', '-q', '-c'], stdin=open(archive_path, 'rb'), stdout=subprocess.PIPE, stderr=err)
            with tarfile.open(fileobj=reader.stdout, mode='r|') as archive:
                first = archive.next()
                observed = json.loads(archive.extractfile(first).read())
                if observed != entries:
                    raise RuntimeError('archive manifest changed')
                for index, entry in enumerate(entries):
                    member = archive.next()
                    if member.name != str(index) or member.size != entry['bytes']:
                        raise RuntimeError('archive member metadata changed')
                    if digest_stream(archive.extractfile(member)) != entry['sha256']:
                        raise RuntimeError('archive member checksum changed')
                if archive.next() is not None:
                    raise RuntimeError('unexpected extra archive members')
            reader.stdout.read()
            reader.stdout.close()
            if reader.wait() != 0:
                raise RuntimeError('verification decompression failed')
        with open(archive_path, 'rb') as stream:
            archive_hash = digest_stream(stream)
        status = {'state': 'compressed', 'pid': pid, 'fd': fd,
                  'old_holder_pid': old_pid, 'archive_path': archive_path,
                  'archive_bytes': os.fstat(fd).st_size, 'archive_sha256': archive_hash,
                  'uncompressed_bytes': sum(entry['bytes'] for entry in entries),
                  'files': len(entries), 'wall_seconds': time.monotonic() - started}
        save('verifier-archive-status.json', status)
        save('verifier-phase-status.json', status)
        os.kill(old_pid, signal.SIGTERM)
        print('FULL_CACHE_RAM_RELEASED', flush=True)
    else:
        packed = json.loads((base / 'verifier-archive-status.json').read_text())
        with (base / 'cache-restore-zstd.stderr').open('w') as err, (base / 'verifier-restored-manifest.jsonl').open('w') as log:
            reader = subprocess.Popen(['zstd', '-d', '-q', '-c'], stdin=open(packed['archive_path'], 'rb'), stdout=subprocess.PIPE, stderr=err)
            with tarfile.open(fileobj=reader.stdout, mode='r|') as archive:
                first = archive.next()
                entries = json.loads(archive.extractfile(first).read())
                disk_budget = max(0, min(args.materialize_bytes, shutil.disk_usage(base).free - 128 * 1024 * 1024))
                disk_indices = set()
                disk_bytes = 0
                for index, entry in sorted(enumerate(entries), key=lambda pair: pair[1]['bytes'], reverse=True):
                    if entry['path'].endswith('.olean.private') and disk_bytes + entry['bytes'] <= disk_budget:
                        disk_indices.add(index)
                        disk_bytes += entry['bytes']
                for index, entry in enumerate(entries):
                    member = archive.next()
                    if member.name != str(index) or member.size != entry['bytes']:
                        raise RuntimeError('archive member metadata changed')
                    path = Path(entry['path'])
                    if index in disk_indices:
                        temporary = path.with_name(path.name + '.restoring-data')
                        target = temporary.open('wb')
                        fd = None
                    else:
                        fd = os.memfd_create('pequalnp-verifier-cache-restored', os.MFD_ALLOW_SEALING)
                        held.append(fd)
                        target = os.fdopen(fd, 'wb', closefd=False)
                    digest = hashlib.sha256()
                    with target:
                        source = archive.extractfile(member)
                        while chunk := source.read(1024 * 1024):
                            digest.update(chunk)
                            target.write(chunk)
                        target.flush()
                    observed_size = temporary.stat().st_size if fd is None else os.fstat(fd).st_size
                    if digest.hexdigest() != entry['sha256'] or observed_size != entry['bytes']:
                        raise RuntimeError('restored artifact checksum changed')
                    if fd is None:
                        temporary.chmod(0o444)
                    else:
                        seal(fd)
                        temporary = path.with_name(path.name + '.restoring')
                        temporary.symlink_to('/proc/' + str(pid) + '/fd/' + str(fd))
                    temporary.replace(path)
                    log.write(json.dumps({**entry, 'fd': fd, 'storage': 'disk' if fd is None else 'memfd'}) + '\n')
                    if index % 1000 == 0:
                        log.flush()
                        print('RESTORED', index, flush=True)
                if archive.next() is not None:
                    raise RuntimeError('unexpected extra archive members')
            reader.stdout.read()
            reader.stdout.close()
            if reader.wait() != 0:
                raise RuntimeError('restoration decompression failed')
        (base / 'verifier-memfd.pid').write_text(str(pid) + '\n')
        status = {'state': 'complete', 'pid': pid, 'archive_holder_pid': packed['pid'],
                  'memfd_files': len(held), 'memfd_bytes': sum(entry['bytes'] for entry in entries) - disk_bytes,
                  'materialized_files': len(disk_indices), 'materialized_bytes': disk_bytes,
                  'disk_free': shutil.disk_usage(base).free,
                  'wall_seconds': time.monotonic() - started}
        save('verifier-restored-status.json', status)
        save('verifier-memfd-status.json', status)
        save('verifier-phase-status.json', status)
        os.kill(packed['pid'], signal.SIGTERM)
        print('COMPRESSED_ARCHIVE_RAM_RELEASED', flush=True)
except Exception:
    (base / ('cache-' + args.phase + '-failure.txt')).write_text(traceback.format_exc())
    print('CACHE_PHASE_FAILED_OLD_BACKING_RETAINED', flush=True)
while True:
    signal.pause()
