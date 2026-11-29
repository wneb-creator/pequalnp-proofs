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
                os.killpg(process.pid, signal.SIGTERM)
                stopped = True
                break
            time.sleep(0.1)
    try:
        code = process.wait(timeout=10 if stopped else None)
    except subprocess.TimeoutExpired:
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
           'wall_seconds': time.monotonic() - start, 'samples': samples,
           'peak_cgroup_current': peak_current,
           'peak_unreclaimable_estimate': peak_unreclaimable,
           'unreclaimable_limit_bytes': int(args.unreclaimable_gib * 1024 ** 3)}
Path(str(args.prefix) + '.json').write_text(json.dumps(summary, indent=2) + '\n')
raise SystemExit(124 if stopped else code if code >= 0 else 128 - code)
