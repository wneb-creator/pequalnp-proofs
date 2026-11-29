#!/usr/bin/env python3
"""Retain complete command output and Linux wait4-style resource measurements."""
import argparse
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", required=True, type=Path)
    parser.add_argument("--seconds", type=float, default=1800)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command
    if command[:1] == ["--"]:
        command = command[1:]
    if not command:
        parser.error("a command is required")
    args.prefix.parent.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    timed_out = False
    with Path(str(args.prefix) + ".stdout").open("wb") as out, Path(
        str(args.prefix) + ".stderr"
    ).open("wb") as err:
        process = subprocess.Popen(command, stdout=out, stderr=err, start_new_session=True)
        try:
            status = process.wait(timeout=args.seconds)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGTERM)
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
            status = 124
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    result = {
        "command": command,
        "cwd": str(Path.cwd()),
        "exit_code": status,
        "timed_out": timed_out,
        "wall_seconds": time.monotonic() - start,
        "peak_rss_kib": usage.ru_maxrss,
        "user_seconds": usage.ru_utime,
        "system_seconds": usage.ru_stime,
        "measurement": "Linux RUSAGE_CHILDREN ru_maxrss; maximum child/descendant RSS, not simultaneous aggregate RSS",
    }
    Path(str(args.prefix) + ".json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
    raise SystemExit(status if status >= 0 else 128 - status)


if __name__ == "__main__":
    main()
