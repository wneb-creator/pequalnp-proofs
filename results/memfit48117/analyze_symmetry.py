#!/usr/bin/env python3
"""Exhaustive small truth-table diagnostics, independent of proof generation.

Permutations act on input coordinates. A dead input is one whose flip never
changes the truth-table bit. The optional proof scan counts distinct witness
row pairs; it does not certify any Lean theorem or propose dropping witnesses.
"""

import argparse
import itertools
import json
from pathlib import Path
import re


def analyze_table(gap, high, low):
    if not (0 <= high < 2**32 and 0 <= low < 2**32):
        raise ValueError("each word must be an unsigned 32-bit integer")
    table = high * 2**32 + low

    def bit(row):
        return (table >> row) & 1

    essential = [i for i in range(6) if any(bit(row) != bit(row ^ (1 << i)) for row in range(64))]
    autos = []
    for permutation in itertools.permutations(range(6)):
        if all(
            bit(row) == bit(sum(((row >> i) & 1) << permutation[i] for i in range(6)))
            for row in range(64)
        ):
            autos.append(list(permutation))
    unseen = set(range(6))
    orbits = []
    while unseen:
        i = min(unseen)
        orbit = sorted({p[i] for p in autos})
        orbits.append(orbit)
        unseen.difference_update(orbit)
    return {
        "gap": gap,
        "table_high": high,
        "table_low": low,
        "table_hex": hex(table),
        "one_rows": table.bit_count(),
        "essential_inputs": essential,
        "dead_inputs": sorted(set(range(6)) - set(essential)),
        "permutations_checked": 720,
        "automorphisms": autos,
        "input_orbits": orbits,
    }


def analyze_proof(path):
    source = path.read_text(encoding="utf-8")
    width = re.search(r"^abbrev Bits := BitVec (\d+)$", source, re.MULTILINE)
    if not width:
        raise ValueError(f"witness width declaration missing in {path}")
    bits = int(width[1])
    output = {"path": str(path), "witness_bits": bits, "atlases": {}}
    for atlas in [f"s{i}" for i in range(6)] + ["gb"]:
        rows = []
        for tag in ["Pos", "Neg"]:
            columns = re.search(
                rf"^def {atlas}{tag} : Nat → Bits\n(.*?)(?=^(?:def|theorem|lemma|end|namespace) )",
                source, re.MULTILINE | re.DOTALL,
            )
            if not columns:
                raise ValueError(f"missing {atlas}{tag} in {path}")
            values = {int(i): int(v, 16) for i, v in re.findall(r"\| (\d+) => (0x[0-9a-fA-F]+)", columns[1])}
            if any(i >= 6 and value for i, value in values.items()):
                raise ValueError("witness column outside six-input family")
            rows.append([
                sum(((values.get(j, 0) >> i) & 1) << j for j in range(6))
                for i in range(bits)
            ])
        pairs = list(zip(*rows))
        output["atlases"][atlas] = {
            "row_pairs": len(pairs),
            "distinct_row_pairs": len(set(pairs)),
            "duplicate_row_pairs": len(pairs) - len(set(pairs)),
        }
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--unit", nargs=3, action="append", metavar=("GAP", "HIGH32", "LOW32"), required=True)
    parser.add_argument("--proof", type=Path, action="append", default=[])
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = {
        "method": "Python exhaustive truth-table evaluation; all 720 permutations and 64 rows",
        "units": [analyze_table(gap, int(high), int(low)) for gap, high, low in args.unit],
        "proof_witnesses": [analyze_proof(path) for path in args.proof],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    for unit in result["units"]:
        print(f"{unit['gap']}: {len(unit['automorphisms'])} automorphisms; "
              f"orbits={unit['input_orbits']}; dead_inputs={unit['dead_inputs']}")


if __name__ == "__main__":
    main()
