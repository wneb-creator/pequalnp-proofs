#!/usr/bin/env python3
"""Prepare an UNTESTED Lean kernel-block split; does not run Lean or prove a memory bound.

Usage: python3 split_kernel_blocks.py INPUT.lean OUTPUT.lean --max-rows 32
Intended for the exact Interval/block_range layout in L_meta_43022.lean.
Output must be separately built and checked against its original statement.
"""

import argparse
import hashlib
import json
import re
from pathlib import Path


BLOCK = re.compile(
    r"(?P<options>(?:^set_option (?:maxRecDepth|maxHeartbeats) \d+ in\n)*)"
    r"^(?P<kind>lemma|theorem) (?P<name>\w+) : Interval "
    r"(?P<atlas>\w+) (?P<level>\d+) (?P<start>\d+) (?P<rows>\d+) := "
    r"block_range \(n:=(?P=rows)\) \(by decide \+kernel\)$",
    re.MULTILINE,
)


def transform(source: str, maximum: int):
    if maximum < 1:
        raise ValueError("max-rows must be positive")
    changed = []
    matches = list(BLOCK.finditer(source))
    if not matches:
        raise ValueError("No recognized Interval/block_range declarations")

    def replace(match):
        item = match.groupdict()
        start, rows = int(item["start"]), int(item["rows"])
        if rows <= maximum:
            return match.group()
        names, pieces, intervals = [], [], []
        for part, offset in enumerate(range(0, rows, maximum)):
            count = min(maximum, rows - offset)
            name = item["name"] + "_split" + str(part)
            if re.search(r"\b" + re.escape(name) + r"\b", source):
                raise ValueError("Generated declaration name already exists: " + name)
            names.append(name)
            intervals.append([start + offset, count])
            pieces.append(
                item["options"]
                + f'{item["kind"]} {name} : Interval {item["atlas"]} '
                + f'{item["level"]} {start + offset} {count} := '
                + f'block_range (n:={count}) (by decide +kernel)'
            )
        expression = names[0]
        for name in names[1:]:
            expression = f"(concat {expression} {name})"
        pieces.append(
            f'{item["kind"]} {item["name"]} : Interval {item["atlas"]} '
            + f'{item["level"]} {start} {rows} := {expression}'
        )
        changed.append({"name": item["name"], "start": start, "rows": rows,
                        "pieces": intervals})
        return "\n".join(pieces)

    output = BLOCK.sub(replace, source)
    leaves = list(BLOCK.finditer(output))
    if max(int(x["rows"]) for x in leaves) > maximum:
        raise AssertionError("Unsplit recognized leaf")
    if sum(int(x["rows"]) for x in leaves) != sum(int(x["rows"]) for x in matches):
        raise AssertionError("Leaf row coverage changed")
    return output, {
        "status": "UNVERIFIED_NO_LEAN_BUILD_NO_RSS_MEASUREMENT",
        "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
        "output_sha256": hashlib.sha256(output.encode()).hexdigest(),
        "source_bytes": len(source.encode()), "output_bytes": len(output.encode()),
        "original_blocks": len(matches), "rewritten_blocks": len(changed),
        "resulting_leaf_blocks": len(leaves), "maximum_leaf_rows": maximum,
        "covered_rows": sum(int(x["rows"]) for x in matches),
        "changes": changed,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--max-rows", type=int, default=32)
    args = parser.parse_args()
    if args.input.resolve() == args.output.resolve() or args.output.exists():
        parser.error("Output must be a new file different from input")
    rewritten, summary = transform(args.input.read_text(), args.max_rows)
    args.output.write_text(rewritten)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
