#!/usr/bin/env python3
"""Produce closed namespace prefixes for untrusted diagnostic builds only."""

import argparse
import json
from pathlib import Path
import re


DECL = re.compile(r"^(?:(?:noncomputable|private|protected) )*(?:abbrev|def|lemma|theorem) (\S+)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--before", action="append", default=[], help="Declaration name to omit and stop before")
    parser.add_argument("--after", action="append", default=[], help="Declaration name to include and stop after")
    parser.add_argument("--profiler", action="store_true", help="Diagnostic-only option; refused by proof guard")
    args = parser.parse_args()
    lines = args.input.read_text(encoding="utf-8").splitlines(keepends=True)
    declarations = []
    for i, line in enumerate(lines):
        match = DECL.match(line)
        if match:
            start = i
            while start and lines[start - 1].startswith("set_option "):
                start -= 1
            declarations.append((match[1], start, i))
    points = {}
    for name in args.before:
        found = [d for d in declarations if d[0] == name]
        if len(found) != 1:
            raise ValueError(f"expected one declaration {name}, found {len(found)}")
        points[f"before_{name}"] = found[0][1]
    for name in args.after:
        found = [i for i,d in enumerate(declarations) if d[0] == name]
        if len(found) != 1:
            raise ValueError(f"expected one declaration {name}, found {len(found)}")
        n = found[0]
        stop = declarations[n + 1][1] if n + 1 < len(declarations) else len(lines)
        points[f"after_{name}"] = stop
    args.directory.mkdir(parents=True, exist_ok=True)
    reports = []
    for name, stop in points.items():
        prefix = lines[:stop]
        stack = []
        for line in prefix:
            command = line.strip()
            if command.startswith("namespace ") or command.startswith("section ") or command == "section":
                stack.append(command.split(maxsplit=1)[1] if " " in command else "")
            elif command == "end" or command.startswith("end "):
                if not stack:
                    raise ValueError("unbalanced namespace/section")
                stack.pop()
        if args.profiler:
            i = 0
            while i < len(prefix) and prefix[i].startswith("import "):
                i += 1
            prefix.insert(i, "\nset_option profiler true\n")
        result = "".join(prefix) + "\n" + "".join(f"end {scope}\n" for scope in reversed(stack))
        path = args.directory / f"{name}.lean"
        path.write_text(result, encoding="utf-8")
        reports.append({"path": str(path), "source_prefix_lines": stop, "bytes": len(result.encode())})
    print(json.dumps(reports, indent=2))


if __name__ == "__main__":
    main()
