#!/usr/bin/env python3
"""Measure one command with GNU time, retaining full output and bounded RSS samples."""

import argparse
import csv
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time


def descendants(root):
    result = subprocess.run(["ps", "-e", "-o", "pid=,ppid="],
                            check=True, capture_output=True, text=True)
    children = {}
    for line in result.stdout.splitlines():
        pid, parent = map(int, line.split())
        children.setdefault(parent, []).append(pid)
    pending, rows = [(root, 0)], []
    while pending:
        pid, depth = pending.pop()
        pending.extend((p, depth + 1) for p in children.get(pid, []))
        try:
            status = Path(f"/proc/{pid}/status").read_text()
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
        rss = re.search(r"^VmRSS:\s+(\d+) kB$", status, re.M)
        hwm = re.search(r"^VmHWM:\s+(\d+) kB$", status, re.M)
        name = re.search(r"^Name:\s+(.*)$", status, re.M)
        rows.append((pid, depth, name[1] if name else "unknown",
                     int(rss[1]) if rss else 0, int(hwm[1]) if hwm else 0))
    return rows


def terminate(pid, sig):
    try:
        os.kill(pid, sig)
    except ProcessLookupError:
        pass


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--time", type=Path, default=Path("/usr/bin/time"))
    parser.add_argument("--prefix", required=True, type=Path)
    parser.add_argument("--cwd", required=True, type=Path)
    parser.add_argument("--seconds", type=float, default=1200)
    parser.add_argument("--rss-kib", type=int, default=6_347_656,
                        help="sampled aggregate RSS cutoff; default about 6.5 decimal GB")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command or args.seconds <= 0 or args.rss_kib <= 0:
        parser.error("a command and positive resource limits are required")
    prefix = args.prefix.resolve()
    paths = {kind: Path(str(prefix) + suffix) for kind, suffix in {
        "stdout": ".stdout", "stderr": ".stderr", "time": ".time.txt",
        "samples": ".rss.csv", "result": ".json"}.items()}
    if any(p.exists() for p in paths.values()):
        parser.error("measurement prefix already exists")
    started = time.monotonic()
    stopped, stop_at = None, None
    peak_tree, peak_process = 0, 0
    with paths["stdout"].open("xb") as out, paths["stderr"].open("xb") as err, \
            paths["samples"].open("x") as sample:
        writer = csv.writer(sample)
        writer.writerow(["elapsed_s", "pid", "depth", "name", "rss_kib", "hwm_kib"])
        process = subprocess.Popen([str(args.time.resolve()), "-v", "-o", str(paths["time"]),
                                    *command], cwd=args.cwd, stdout=out, stderr=err,
                                   start_new_session=True)
        try:
            while process.poll() is None:
                elapsed = time.monotonic() - started
                rows = descendants(process.pid)
                tree = sum(r[3] for r in rows)
                peak_tree = max(peak_tree, tree)
                peak_process = max(peak_process, max((r[4] for r in rows), default=0))
                for row in rows:
                    writer.writerow([round(elapsed, 3), *row])
                sample.flush()
                if stopped is None and (tree > args.rss_kib or elapsed >= args.seconds):
                    stopped = "aggregate_rss_cutoff" if tree > args.rss_kib else "wall_cutoff"
                    stop_at = elapsed
                    # Kill the largest worker first, leaving its parents and GNU time
                    # alive to reap it, report the failure, and retain resource accounting.
                    workers = [r for r in rows if r[0] != process.pid]
                    if workers:
                        terminate(max(workers, key=lambda r: r[3])[0], signal.SIGKILL)
                if stop_at is not None and elapsed - stop_at > 5:
                    for row in sorted(rows, key=lambda r: r[1], reverse=True):
                        if row[0] != process.pid:
                            terminate(row[0], signal.SIGKILL)
                if stop_at is not None and elapsed - stop_at > 10:
                    terminate(process.pid, signal.SIGKILL)
                    break
                time.sleep(0.1)
        finally:
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGKILL)
            code = process.wait()
            # A killed parent can orphan workers, removing them from the tree
            # census. They still belong to this private process group.
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
    elapsed = time.monotonic() - started
    timing = paths["time"].read_text() if paths["time"].exists() else ""
    maximum = re.search(r"Maximum resident set size \(kbytes\): (\d+)", timing)
    result = {
        "command": command, "cwd": str(args.cwd.resolve()),
        "gnu_time_path": str(args.time.resolve()), "returncode": code,
        "stopped": stopped, "stop_at_s": stop_at, "elapsed_s": round(elapsed, 3),
        "gnu_time_peak_rss_kib": int(maximum[1]) if maximum else None,
        "sampled_peak_process_hwm_kib": peak_process,
        "sampled_peak_aggregate_rss_kib": peak_tree,
        "rss_cutoff_kib": args.rss_kib, "wall_cutoff_s": args.seconds,
        "accounting": "GNU time is maximum process RSS; aggregate samples can double-count shared pages. The sampled cutoff is not a hard cgroup limit.",
    }
    paths["result"].write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
    raise SystemExit(124 if stopped else code if code >= 0 else 128 - code)


if __name__ == "__main__":
    main()
