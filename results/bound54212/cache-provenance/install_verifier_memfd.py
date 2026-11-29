from pathlib import Path
import fcntl
import hashlib
import json
import os
import shutil
import signal
import subprocess
import time

base = Path('/tmp/oec/pnp-54212-bound/setup')
packages = Path('/workspace/pequalnp-proofs/lean/.lake/packages')
stage = base / 'verifier-memfd-stage'
binary = base / 'lean-4.36.0-linux/bin/leantar'
package_names = {'Mathlib': 'mathlib', 'Batteries': 'batteries', 'Aesop': 'aesop',
                 'Qq': 'Qq', 'ProofWidgets': 'proofwidgets', 'Plausible': 'plausible',
                 'ImportGraph': 'importGraph', 'LeanSearchClient': 'LeanSearchClient',
                 'Cli': 'Cli', 'Archive': 'mathlib', 'Counterexamples': 'mathlib'}
olean_suffixes = ('.olean', '.olean.server', '.olean.private')
runtime_suffixes = olean_suffixes + ('.ir', '.ir.sig')
fds = []
held_bytes = 0
disk_bytes = 0
done = 0
started = time.monotonic()
pid = os.getpid()
(base / 'verifier-memfd.pid').write_text(str(pid) + '\n')

def status(state):
    memory = {}
    for line in Path('/sys/fs/cgroup/memory.stat').read_text().splitlines():
        key, value = line.split()
        if key in ('anon', 'shmem', 'kernel', 'file'):
            memory[key] = int(value)
    result = {'state': state, 'pid': pid, 'archives': done,
              'memfd_files': len(fds), 'memfd_bytes': held_bytes,
              'new_disk_bytes': disk_bytes, 'disk_free': shutil.disk_usage(base).free,
              'wall_seconds': time.monotonic() - started, 'cgroup_memory': memory}
    (base / 'verifier-memfd-status.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result), flush=True)

with (base / 'verifier-memfd-manifest.jsonl').open('a') as manifest, (base / 'verifier-memfd-unpack.stdout').open('ab') as out, (base / 'verifier-memfd-unpack.stderr').open('ab') as err:
    for archive in sorted((base / 'mathlib-cache').glob('*.ltar')):
        if stage.exists():
            shutil.rmtree(stage)
        stage.mkdir()
        result = subprocess.run([str(binary), '-x', '-C', str(stage), str(archive)], stdout=out, stderr=err)
        if result.returncode:
            status('unpack_failed')
            break
        files = [p for p in stage.rglob('*') if p.is_file()]
        oleans = [p for p in files if p.name.endswith('.olean')]
        if len(oleans) != 1:
            raise RuntimeError('unexpected module archive ' + archive.name)
        parts = oleans[0].relative_to(stage).parts
        lib_index = next(i for i in range(len(parts) - 1) if parts[i:i+2] == ('lib', 'lean'))
        top = parts[lib_index + 2].split('.')[0]
        destination = packages / package_names[top] / '.lake/build/lib/lean'
        retained = []
        for p in files:
            if not p.name.endswith(runtime_suffixes):
                continue
            rel_parts = p.relative_to(stage).parts
            if rel_parts[lib_index:lib_index + 2] != ('lib', 'lean'):
                raise RuntimeError('unexpected runtime path ' + str(p))
            target = destination.joinpath(*rel_parts[lib_index + 2:])
            if target.exists():
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            size = p.stat().st_size
            if p.name.endswith(olean_suffixes):
                if len(fds) >= 16200:
                    raise RuntimeError('memfd descriptor budget exhausted')
                data = p.read_bytes()
                digest = hashlib.sha256(data).hexdigest()
                fd = os.memfd_create('pequalnp-verifier-cache', os.MFD_ALLOW_SEALING)
                with os.fdopen(fd, 'wb', closefd=False) as memory_file:
                    memory_file.write(data)
                    memory_file.flush()
                os.lseek(fd, 0, os.SEEK_SET)
                fcntl.fcntl(fd, 1024 + 9, 0x0001 | 0x0002 | 0x0004 | 0x0008)
                fds.append(fd)
                target.symlink_to('/proc/' + str(pid) + '/fd/' + str(fd))
                held_bytes += size
                retained.append({'path': str(target), 'bytes': size, 'sha256': digest, 'fd': fd})
                del data
            else:
                p.replace(target)
                disk_bytes += size
                retained.append({'path': str(target), 'bytes': size})
        manifest.write(json.dumps({'archive': archive.name, 'files': retained}) + '\n')
        manifest.flush()
        archive.unlink()
        shutil.rmtree(stage)
        done += 1
        if done % 250 == 0:
            status('installing')
    else:
        status('complete')
while True:
    signal.pause()
