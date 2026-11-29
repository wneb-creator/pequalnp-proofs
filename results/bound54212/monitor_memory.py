from pathlib import Path
import argparse
import json
import os
import signal
import subprocess
import time

parser = argparse.ArgumentParser()
parser.add_argument('--prefix', type=Path, required=True)
parser.add_argument('--unreclaimable-gib', type=float, default=7.4)
parser.add_argument('command', nargs=argparse.REMAINDER)
args = parser.parse_args()
command = args.command[1:] if args.command[:1] == ['--'] else args.command
if not command:
    parser.error('a child command is required')
args.prefix.parent.mkdir(parents=True, exist_ok=True)
start = time.monotonic()
stopped = False
peak_current = 0
peak_unreclaimable = 0
samples = 0
process = subprocess.Popen(command, start_new_session=True)
stopped_process = None
group_fallback = False

def largest_group_process():
    candidates = []
    for entry in Path('/proc').iterdir():
        if not entry.name.isdigit():
            continue
        pid = int(entry.name)
        try:
            if os.getpgid(pid) != process.pid:
                continue
            fields = dict(line.split(':', 1) for line in
                          (entry / 'status').read_text().splitlines() if ':' in line)
            candidates.append({'pid': pid, 'name': fields['Name'].strip(),
                               'rss_kib': int(fields.get('VmRSS', '0 kB').split()[0]),
                               'hwm_kib': int(fields.get('VmHWM', '0 kB').split()[0])})
        except (FileNotFoundError, PermissionError, ProcessLookupError):
            continue
    return max(candidates, key=lambda row: row['rss_kib'], default=None)

def interrupted(signum, frame):
    raise SystemExit(128 + signum)

signal.signal(signal.SIGTERM, interrupted)
signal.signal(signal.SIGINT, interrupted)
try:
    with Path(str(args.prefix) + '.jsonl').open('w') as log:
        while process.poll() is None:
            fields = dict(line.split() for line in Path('/sys/fs/cgroup/memory.stat').read_text().splitlines())
            row = {'elapsed_seconds': time.monotonic() - start,
                   'current': int(Path('/sys/fs/cgroup/memory.current').read_text()),
                   **{k: int(fields[k]) for k in ['anon', 'shmem', 'kernel', 'file']}}
            unreclaimable = row['anon'] + row['shmem'] + row['kernel']
            row['unreclaimable_estimate'] = unreclaimable
            peak_current = max(peak_current, row['current'])
            peak_unreclaimable = max(peak_unreclaimable, unreclaimable)
            log.write(json.dumps(row) + '\n')
            log.flush()
            samples += 1
            if unreclaimable > args.unreclaimable_gib * 1024 ** 3:
                stopped_process = largest_group_process()
                try:
                    if stopped_process is not None:
                        os.kill(stopped_process['pid'], signal.SIGTERM)
                    else:
                        group_fallback = True
                        os.killpg(process.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                stopped = True
                break
            time.sleep(0.1)
    try:
        code = process.wait(timeout=10 if stopped else None)
    except subprocess.TimeoutExpired:
        group_fallback = True
        os.killpg(process.pid, signal.SIGKILL)
        code = process.wait()
finally:
    if process.poll() is None:
        os.killpg(process.pid, signal.SIGTERM)
        try:
            process.wait(timeout=10)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
summary = {'command': command, 'exit_code': code, 'stopped_memory_pressure': stopped,
           'stopped_process': stopped_process, 'group_fallback': group_fallback,
           'wall_seconds': time.monotonic() - start, 'samples': samples,
           'peak_cgroup_current': peak_current,
           'peak_unreclaimable_estimate': peak_unreclaimable,
           'unreclaimable_limit_bytes': int(args.unreclaimable_gib * 1024 ** 3)}
Path(str(args.prefix) + '.json').write_text(json.dumps(summary, indent=2) + '\n')
raise SystemExit(124 if stopped else code if code >= 0 else 128 - code)
