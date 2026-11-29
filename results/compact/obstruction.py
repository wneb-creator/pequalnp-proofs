#!/usr/bin/env python3
"""Check the finite cases in obstruction.md; this is not a Lean refutation."""

import itertools
import json
from pathlib import Path

from gen import posted_row


def main():
    document = json.loads((Path(__file__).parent / "row.json").read_text())
    _, spec = posted_row(document, "L-meta-54212")
    if spec != (4, 6, 288361, 10):
        raise ValueError("this diagnostic is specific to the recorded target")
    n, m, mask, budget = spec
    matrix = [[(mask >> (m * u + v)) & 1 for v in range(m)] for u in range(n)]
    rows = [{v for v in range(m) if matrix[u][v]} for u in range(n)]
    cols = [{u for u in range(n) if matrix[u][v]} for v in range(m)]
    if not all(0 < len(r) < m for r in rows) or not all(0 < len(c) < n for c in cols):
        raise ValueError("the nonisolated/nonfull hypotheses do not hold")

    certificates = []
    for bits in range(1, 1 << (n + m)):
        left = [u for u in range(n) if (bits >> u) & 1]
        right = [v for v in range(m) if (bits >> (n + v)) & 1]
        if any(matrix[u][v] for u in left for v in right):
            continue
        if any(rows[u] != rows[w] for u in left for w in left):
            continue
        if any(cols[v] != cols[w] for v in right for w in right):
            continue
        remaining_left = [u for u in range(n) if u not in left]
        remaining_right = [v for v in range(m) if v not in right]
        witness = next((
            {"rows": list(us), "cols": list(vs),
             "matrix": [[matrix[u][v] for v in vs] for u in us]}
            for us in itertools.combinations(remaining_left, 2)
            for vs in itertools.combinations(remaining_right, 2)
            if sum(matrix[u][v] for u in us for v in vs) == 3
        ), None)
        if witness is None:
            raise ValueError(f"the obstruction fails after deleting {left}, {right}")
        certificates.append({"deleted_rows": left, "deleted_cols": right,
                             "remaining_induced_P4": witness})
    if len(certificates) != 29:
        raise ValueError("unexpected eligible subset count")
    print(json.dumps({
        "gap": "L-meta-54212", "n": n, "m": m, "mask": mask, "budget": budget,
        "matrix": matrix, "row_neighborhoods": [sorted(r) for r in rows],
        "column_neighborhoods": [sorted(c) for c in cols],
        "no_isolated_or_full_vertices": True, "nonempty_subsets_examined": 1023,
        "eligible_sets": len(certificates), "all_deletions_have_induced_P4": True,
        "certificates": certificates,
        "qualification": "Finite enumeration only. Structural lemmas are in obstruction.md and are not Lean-checked."
    }, indent=2))


if __name__ == "__main__":
    main()
