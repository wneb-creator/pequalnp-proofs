#!/usr/bin/env python3
"""Run one experiment with GNU time and preserve complete output.

Linux process-tree samples supplement GNU time's maximum individual-process RSS.
The measured command is supplied as argv after --. No environment is recorded.
"""

import argparse
import csv
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time


def process_tree(root):
    census = subprocess.run(["ps", "-e", "-o", "pid=,ppid="],
                            check=True, capture_output=True, text=True)
    children = {}
    for line in census.stdout.splitlines():
        pid, parent = map(int, line.split())
        children.setdefault(parent, []).append(pid)
    pending, seen, rows = [root], set(), []
    while pending:
        pid = pending.pop()
        if pid in seen:
            continue
        seen.add(pid)
        pending.extend(children.get(pid, []))
        try:
            status = Path(f"/proc/{pid}/status").read_text()
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
        name = re.search(r"^Name:\s+(.*)$", status, re.M)
        rss = re.search(r"^VmRSS:\s+(\d+) kB$", status, re.M)
        hwm = re.search(r"^VmHWM:\s+(\d+) kB$", status, re.M)
        rows.append((pid, name[1] if name else "unknown",
                     int(rss[1]) if rss else 0, int(hwm[1]) if hwm else 0))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--time", required=True, type=Path,
                        help="GNU time binary, supporting -v and -o")
    parser.add_argument("--prefix", required=True, type=Path)
    parser.add_argument("--cwd", required=True, type=Path)
    parser.add_argument("--wall-limit", type=float, default=1200)
    parser.add_argument("--tree-limit-kib", type=int, default=12 * 1024 * 1024)
    parser.add_argument("--physical-monitor", action="store_true",
                        help="Also guard cgroup anonymous+kernel memory and machine availability")
    parser.add_argument("--anonymous-limit-kib", type=int, default=12 * 1024 * 1024)
    parser.add_argument("--available-min-kib", type=int, default=2 * 1024 * 1024)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command
    if command and command[0] == "--":
        command = command[1:]
    if not command:
        parser.error("a command after -- is required")
    prefix = args.prefix.resolve()
    prefix.parent.mkdir(parents=True, exist_ok=True)
    paths = {kind: Path(str(prefix) + suffix) for kind, suffix in {
        "stdout": ".stdout", "stderr": ".stderr", "time": ".time.txt",
        "samples": ".rss.csv", "result": ".json"}.items()}
    if args.physical_monitor:
        paths["physical"] = Path(str(prefix) + ".physical.jsonl")
    if any(path.exists() for path in paths.values()):
        parser.error("output prefix already exists; refusing to overwrite measurements")
    start = time.monotonic()
    started_unix = time.time()
    maximum_tree, maximum_lean, stopped = 0, 0, None
    last_physical = -1.0
    with paths["stdout"].open("wb") as out, paths["stderr"].open("wb") as err, \
            paths["samples"].open("w", newline="") as samples:
        writer = csv.writer(samples)
        writer.writerow(["elapsed_s", "pid", "name", "rss_kib", "hwm_kib"])
        process = subprocess.Popen(
            [str(args.time.resolve()), "-v", "-o", str(paths["time"]), *command],
            cwd=args.cwd, stdout=out, stderr=err, start_new_session=True)
        try:
            while process.poll() is None:
                elapsed = time.monotonic() - start
                rows = process_tree(process.pid)
                tree_rss = sum(row[2] for row in rows)
                maximum_tree = max(maximum_tree, tree_rss)
                for pid, name, rss, hwm in rows:
                    writer.writerow([round(elapsed, 3), pid, name, rss, hwm])
                    if name == "lean" or name == "checklemma":
                        maximum_lean = max(maximum_lean, hwm)
                samples.flush()
                if args.physical_monitor and elapsed - last_physical >= 1:
                    last_physical = elapsed
                    mem = {line.split(":")[0]: int(line.split()[1])
                           for line in Path("/proc/meminfo").read_text().splitlines()}
                    cg = dict(line.split() for line in
                              Path("/sys/fs/cgroup/memory.stat").read_text().splitlines())
                    anonymous = int(cg["anon"]) + int(cg["kernel"])
                    physical = {"elapsed_s": round(elapsed, 3),
                                "cgroup_current_bytes": int(Path("/sys/fs/cgroup/memory.current").read_text()),
                                "anonymous_kernel_bytes": anonymous,
                                "available_kib": mem["MemAvailable"]}
                    with paths["physical"].open("a") as log:
                        log.write(json.dumps(physical) + "\n")
                    if anonymous > args.anonymous_limit_kib * 1024:
                        stopped = "anonymous_memory_limit"
                    elif mem["MemAvailable"] < args.available_min_kib:
                        stopped = "available_memory_limit"
                if elapsed > args.wall_limit:
                    stopped = "wall_limit"
                elif tree_rss > args.tree_limit_kib:
                    stopped = "tree_rss_limit"
                if stopped:
                    os.killpg(process.pid, signal.SIGTERM)
                    try:
                        process.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        os.killpg(process.pid, signal.SIGKILL)
                    break
                time.sleep(0.25)
        finally:
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGTERM)
            returncode = process.wait()
    time_text = paths["time"].read_text() if paths["time"].exists() else ""
    maximum = re.search(r"Maximum resident set size \(kbytes\): (\d+)", time_text)
    result = {"command": command, "cwd": str(args.cwd.resolve()),
              "started_unix_s": started_unix, "started_monotonic_s": start,
              "returncode": returncode, "stopped": stopped,
              "elapsed_s": round(time.monotonic() - start, 3),
              "gnu_time_max_rss_kib": int(maximum[1]) if maximum else None,
              "sampled_tree_peak_kib": maximum_tree,
              "sampled_lean_hwm_kib": maximum_lean,
              "files": {key: str(value) for key, value in paths.items()}}
    paths["result"].write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
    raise SystemExit(returncode if returncode >= 0 else 128 - returncode)


if __name__ == "__main__":
    main()
