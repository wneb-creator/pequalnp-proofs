from pathlib import Path
import hashlib
import json
import os
import signal
import subprocess
import tarfile
import time
import traceback

base = Path('/tmp/oec/pnp-54212-bound/setup')
pid = os.getpid()
started = time.monotonic()
archive_source = '/proc/50766/fd/3'
fd = os.open(archive_source, os.O_RDONLY)
archive_path = '/proc/' + str(pid) + '/fd/' + str(fd)
entries = [json.loads(line) for line in (base / 'verifier-handoff-manifest.jsonl').read_text().splitlines()]
try:
    with (base / 'cache-pack-final-verify.stderr').open('w') as err:
        reader = subprocess.Popen(['zstd', '-d', '-q', '-c'], stdin=open(archive_path, 'rb'), stdout=subprocess.PIPE, stderr=err)
        with tarfile.open(fileobj=reader.stdout, mode='r|') as archive:
            first = archive.next()
            if json.loads(archive.extractfile(first).read()) != entries:
                raise RuntimeError('archive manifest differs')
            for index, entry in enumerate(entries):
                member = archive.next()
                if member.name != str(index) or member.size != entry['bytes']:
                    raise RuntimeError('archive metadata differs')
                digest = hashlib.sha256()
                stream = archive.extractfile(member)
                while chunk := stream.read(1024 * 1024):
                    digest.update(chunk)
                if digest.hexdigest() != entry['sha256']:
                    raise RuntimeError('archive artifact checksum differs')
            if archive.next() is not None:
                raise RuntimeError('extra archive member')
        reader.stdout.read()
        reader.stdout.close()
        if reader.wait() != 0:
            raise RuntimeError('decompression failed')
    with open(archive_path, 'rb') as stream:
        archive_hash = hashlib.file_digest(stream, 'sha256').hexdigest()
    old_pid = int((base / 'verifier-memfd.pid').read_text())
    status = {'state': 'compressed', 'pid': pid, 'fd': fd,
              'old_holder_pid': old_pid, 'archive_path': archive_path,
              'archive_bytes': os.fstat(fd).st_size, 'archive_sha256': archive_hash,
              'uncompressed_bytes': sum(entry['bytes'] for entry in entries),
              'files': len(entries), 'verification_seconds': time.monotonic() - started}
    for name in ['verifier-archive-status.json', 'verifier-phase-status.json']:
        (base / name).write_text(json.dumps(status, indent=2) + '\n')
    os.kill(old_pid, signal.SIGTERM)
    os.kill(50766, signal.SIGTERM)
    print(json.dumps(status), flush=True)
    print('FULL_CACHE_RAM_RELEASED', flush=True)
except Exception:
    (base / 'cache-pack-final-failure.txt').write_text(traceback.format_exc())
    print('VERIFICATION_FAILED_BACKING_RETAINED', flush=True)
while True:
    signal.pause()
