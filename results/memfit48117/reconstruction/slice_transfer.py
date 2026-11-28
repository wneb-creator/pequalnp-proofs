#!/usr/bin/env python3
"""Check a cofactor permutation and emit existing slice_correct arguments.

The old Atlas and its certificate are left unchanged. Permutation q means that
new coordinate i reads old coordinate q[i]. Row moves apply q first, then fix
the new coordinate to zero. This is a finite preparatory check; Lean must check
the emitted side conditions and the reused certificate.
"""

import argparse
import json
from pathlib import Path


def swaps_for(permutation):
    if sorted(permutation) != list(range(6)):
        raise ValueError("permutation must contain each coordinate 0 through 5 once")
    current = list(range(6))
    swaps = []
    for i, wanted in enumerate(permutation):
        if current[i] == wanted:
            continue
        j = current.index(wanted)
        assert i < j
        swaps.append((i, j))
        current[i], current[j] = current[j], current[i]
    assert current == list(permutation)
    return swaps


def move_row(row, swaps, fixed, dual=False):
    for i, j in swaps:
        if ((row >> i) ^ (row >> j)) & 1:
            row ^= (1 << i) | (1 << j)
    if dual:
        row ^= 63
    return row & ~(1 << fixed)


def describe_transfer(new_table, old_cofactor, new_fixed, old_fixed, permutation, dual=False):
    if not (0 <= new_table < 2**64 and 0 <= old_cofactor < 2**64):
        raise ValueError("tables must be 64-bit unsigned words")
    if not (0 <= new_fixed < 6 and 0 <= old_fixed < 6):
        raise ValueError("fixed coordinates must lie in 0 through 5")
    swaps = swaps_for(permutation)
    if permutation[new_fixed] != old_fixed:
        raise ValueError("the fixed new coordinate must map to the omitted old root")
    for row in range(64):
        mapped = move_row(row, swaps, new_fixed, dual)
        direct = sum((((row >> permutation[i]) & 1) ^ int(dual)) << i for i in range(6)) & ~(1 << new_fixed)
        assert mapped == direct
        if ((new_table >> mapped) & 1) != (((old_cofactor >> row) & 1) ^ int(dual)):
            raise ValueError(f"cofactor equality fails at row {row}")
        # Each nonconstant transformed root is one of the old five roots.
        for i in range(6):
            if i == new_fixed:
                assert ((mapped >> i) & 1) == 0
            else:
                assert permutation[i] != old_fixed
                assert ((mapped >> i) & 1) == (((row >> permutation[i]) & 1) ^ int(dual))
    codes = [i + 16*j for i, j in swaps]
    steps = "[" + ",".join(f"swapRows {code}" for code in codes) + "]"
    components = [steps] if codes else []
    if dual:
        components.append("[" + ",".join(f"memfitFlipRows {i}" for i in range(6) if i != new_fixed) + "]")
    components.append(f"fixRows {1 << new_fixed} 0")
    expression = " ++ ".join(components)
    helper = "memfitSignedSlice" if dual else "slice_correct"
    lower = "(memfitLowerNeg (OLD_BOUNDS OLD_CERTIFICATE))" if dual else "(OLD_BOUNDS OLD_CERTIFICATE)"
    return {
        "new_table": new_table, "old_cofactor": old_cofactor,
        "new_fixed": new_fixed, "old_fixed": old_fixed,
        "dual": dual,
        "new_to_old_coordinates": permutation, "swaps": swaps,
        "swap_codes": codes, "lean_ms_expression": expression,
        "all_64_rows_checked": True,
        "lean_application_template": (
            f"{helper} (ms:={expression}) (by decide +kernel) (by decide +kernel) "
            f"(proper_of _ (by decide +kernel)) {lower}"
        ),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--new-table", type=lambda x: int(x, 0), required=True)
    parser.add_argument("--old-cofactor", type=lambda x: int(x, 0), required=True)
    parser.add_argument("--new-fixed", type=int, required=True)
    parser.add_argument("--old-fixed", type=int, required=True)
    parser.add_argument("--permutation", required=True, help="comma-separated new-to-old coordinate map")
    parser.add_argument("--dual", action="store_true", help="Complement unfixed inputs and the old target; requires signed helpers")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    permutation = [int(value) for value in args.permutation.split(",")]
    report = describe_transfer(args.new_table, args.old_cofactor, args.new_fixed, args.old_fixed, permutation, args.dual)
    text = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
