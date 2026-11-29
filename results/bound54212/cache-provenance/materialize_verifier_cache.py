from pathlib import Path
import hashlib
import json
import os
import shutil
import signal
import time
import traceback

base = Path('/tmp/oec/pnp-54212-bound/setup')
old_pid = int((base / 'verifier-memfd.pid').read_text())
pid = os.getpid()
fds = []
retained = []
materialized = []
started = time.monotonic()
entries = []
for line in (base / 'verifier-memfd-manifest.jsonl').read_text().splitlines():
    for entry in json.loads(line)['files']:
        if 'fd' in entry:
            entries.append(entry)
expected_bytes = sum(entry['bytes'] for entry in entries)
budget = min(280_000_000, shutil.disk_usage(base).free - 128 * 1024 * 1024)
selected = []
selected_bytes = 0
for entry in sorted(entries, key=lambda item: item['bytes'], reverse=True):
    if entry['path'].endswith('.olean.private') and selected_bytes + entry['bytes'] <= budget:
        selected.append(entry)
        selected_bytes += entry['bytes']
selected_paths = {entry['path'] for entry in selected}
try:
    with (base / 'verifier-materialized-manifest.jsonl').open('w') as log:
        for entry in selected:
            path = Path(entry['path'])
            if not path.is_symlink() or str(path.readlink()).split('/')[2] != str(old_pid):
                raise RuntimeError('unexpected cache holder path')
            temp = path.with_name(path.name + '.materializing')
            shutil.copyfile(path, temp)
            with temp.open('rb') as stream:
                digest = hashlib.file_digest(stream, 'sha256').hexdigest()
            if digest != entry['sha256'] or temp.stat().st_size != entry['bytes']:
                temp.unlink()
                raise RuntimeError('materialized artifact differs from original')
            temp.chmod(0o444)
            temp.replace(path)
            materialized.append(entry)
            log.write(json.dumps(entry) + '\n')
            log.flush()
    for entry in entries:
        if entry['path'] in selected_paths:
            continue
        path = Path(entry['path'])
        if not path.is_symlink() or str(path.readlink()).split('/')[2] != str(old_pid):
            raise RuntimeError('unexpected remaining cache holder path')
        original = path.stat()
        fd = os.open(path, os.O_RDONLY)
        observed = os.fstat(fd)
        if (observed.st_dev, observed.st_ino, observed.st_size) != (original.st_dev, original.st_ino, original.st_size):
            raise RuntimeError('descriptor handoff changed backing object')
        fds.append(fd)
        retained.append({**entry, 'old_fd': entry['fd'], 'fd': fd})
    with (base / 'verifier-handoff-manifest.jsonl').open('w') as log:
        for entry in retained:
            path = Path(entry['path'])
            temp = path.with_name(path.name + '.holder-handoff')
            temp.symlink_to('/proc/' + str(pid) + '/fd/' + str(entry['fd']))
            temp.replace(path)
            if path.stat().st_size != entry['bytes']:
                raise RuntimeError('new holder artifact size changed')
            log.write(json.dumps(entry) + '\n')
        log.flush()
    (base / 'verifier-memfd.pid').write_text(str(pid) + '\n')
    status = {'state': 'complete', 'pid': pid, 'original_holder_pid': old_pid,
              'memfd_files': len(retained), 'memfd_bytes': sum(x['bytes'] for x in retained),
              'materialized_files': len(materialized), 'materialized_bytes': sum(x['bytes'] for x in materialized),
              'original_memfd_bytes': expected_bytes, 'disk_free': shutil.disk_usage(base).free,
              'wall_seconds': time.monotonic() - started}
    (base / 'verifier-handoff-status.json').write_text(json.dumps(status, indent=2) + '\n')
    (base / 'verifier-memfd-status.json').write_text(json.dumps(status, indent=2) + '\n')
    os.kill(old_pid, signal.SIGTERM)
    print(json.dumps(status), flush=True)
except Exception:
    (base / 'verifier-handoff-failure.txt').write_text(traceback.format_exc())
    print('handoff failed; both holders retained for recovery', flush=True)
while True:
    signal.pause()
