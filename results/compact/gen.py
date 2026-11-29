#!/usr/bin/env python3
"""Emit a compact Lean witness for a posted bipartite RepSizeAtMost unit."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import time
import urllib.request


STATEMENT = re.compile(
    r"PEqualNP\.Represents\.RepSizeAtMost \(fun \(u : Fin ([0-9]+)\) "
    r"\(v : Fin ([0-9]+)\) => \(([0-9]+) : ℕ\)\.testBit "
    r"\(([0-9]+) \* u\.val \+ v\.val\)\) ([0-9]+)"
)


def posted_row(document, gap):
    if not isinstance(document, dict) or not isinstance(document.get("gaps"), list):
        raise ValueError("row document must contain a gaps list")
    rows = [r for r in document["gaps"] if isinstance(r, dict) and r.get("id") == gap]
    if len(rows) != 1:
        raise ValueError("gap must occur exactly once in the posted gaps list")
    row = rows[0]
    name = gap.replace("-", "_")
    if row.get("file") != f"lean/PEqualNP/Outside/{name}.lean":
        raise ValueError("posted file does not match gap")
    if row.get("module") != f"PEqualNP.Outside.{name}":
        raise ValueError("posted module does not match gap")
    if row.get("kind", "check") != "check":
        raise ValueError("only positive check units are supported")
    allowed = row.get("imports")
    if (not isinstance(allowed, list) or "PEqualNP.Defs" not in allowed
            or any(not isinstance(m, str) or not re.fullmatch(r"PEqualNP(?:\.[A-Za-z][A-Za-z0-9_]*)+", m)
                   for m in allowed)):
        raise ValueError("the posted imports must allow PEqualNP.Defs")
    statement = row.get("statement")
    match = STATEMENT.fullmatch(statement) if isinstance(statement, str) else None
    if not match:
        raise ValueError("unsupported statement; expected the exact numeric RepSizeAtMost form")
    n, m, mask, stride, budget = map(int, match.groups())
    if not (n > 0 and m > 0 and n * m <= 64 and stride == m and budget <= 32):
        raise ValueError("unsupported dimensions, matrix stride, or gate budget")
    if mask >= 1 << (n * m):
        raise ValueError("mask contains bits outside the matrix")
    return row, (n, m, mask, budget)


def verify(witness, n, m, mask, budget):
    """Scalar evaluation, separate from the solver's packed bit-vector encoding."""
    if not isinstance(witness, dict) or not isinstance(witness.get("gates"), list):
        raise ValueError("witness must contain a gates list")
    gates, output = witness["gates"], witness.get("output")
    if len(gates) > budget:
        raise ValueError("witness exceeds the posted gate budget")
    if type(output) is not int or not 0 <= output <= n + m + len(gates):
        raise ValueError("output must name an existing wire or the next missing wire")
    for index, gate in enumerate(gates):
        if not isinstance(gate, dict) or gate.get("op") not in ("and", "or"):
            raise ValueError("only AND/OR gates are supported")
        inputs = gate.get("inputs")
        if not isinstance(inputs, list) or len(inputs) > 2:
            raise ValueError("each generated gate must have at most two inputs")
        if any(type(i) is not int or not 0 <= i < n + m + index for i in inputs):
            raise ValueError("gate input is not an earlier wire")
    for u in range(n):
        for v in range(m):
            values = [i == u for i in range(n)] + [j == v for j in range(m)]
            for gate in gates:
                arguments = [values[i] for i in gate["inputs"]]
                values.append(all(arguments) if gate["op"] == "and" else any(arguments))
            actual = values[output] if output < len(values) else False
            if actual != bool((mask >> (m * u + v)) & 1):
                raise ValueError(f"witness is incorrect at row {u}, column {v}")


def emit(row, witness):
    gates = ", ".join(
        f"⟨.{g['op']}, [{', '.join(map(str, g['inputs']))}]⟩" for g in witness["gates"]
    )
    return (
        "import PEqualNP.Defs\n\n"
        f"theorem {row['module']} :\n    {row['statement']} := by\n"
        f"  refine ⟨⟨[{gates}], {witness['output']}⟩, ?_, by decide, by decide +kernel⟩\n"
        "  simp [PEqualNP.MetaComplexity.Monotone2]\n"
    )


def write_new(path, data):
    """Permit exact replay, but never replace a different existing artifact."""
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError(f"refusing to replace different existing file: {path}")
    else:
        with path.open("xb") as stream:
            stream.write(data)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise ValueError("desk row unexpectedly redirected; use a saved --row document")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gap", help="posted gap id, e.g. L-meta-54212")
    parser.add_argument("--row", type=Path, help="saved public /desk/row JSON; otherwise fetch read-only")
    parser.add_argument("--witness", type=Path, help="replay a saved circuit instead of synthesis")
    parser.add_argument("--z3-python", type=Path, help="directory containing a prebuilt z3 Python package")
    parser.add_argument("--timeout", type=int, default=600, help="synthesis limit in seconds (1..1200)")
    parser.add_argument("--output", type=Path, help="Lean output path; default stdout")
    parser.add_argument("--statement", type=Path, help="save exact posted statement bytes for checker")
    parser.add_argument("--receipt", type=Path, help="save replayable witness and generation metadata")
    args = parser.parse_args()
    if not re.fullmatch(r"L-[a-z0-9]+(?:-[a-z0-9]+)*", args.gap):
        parser.error("malformed gap id")
    if not 1 <= args.timeout <= 1200:
        parser.error("timeout must be 1..1200 seconds")
    try:
        if args.row:
            raw = args.row.read_bytes()
        else:
            opener = urllib.request.build_opener(NoRedirect)
            with opener.open(f"https://pequalnp.com/desk/row?gap={args.gap}", timeout=30) as response:
                raw = response.read(2_000_001)
        if len(raw) > 2_000_000:
            raise ValueError("row document exceeds the size limit")
        row, spec = posted_row(json.loads(raw), args.gap)
        n, m, mask, budget = spec
        started = time.monotonic()
        if args.witness:
            witness = json.loads(args.witness.read_text())
        else:
            if args.z3_python:
                sys.path.insert(0, str(args.z3_python.resolve()))
            from synth import synthesize
            witness = synthesize(n, m, mask, budget, args.timeout)
        verify(witness, *spec)
        elapsed = time.monotonic() - started
        source = emit(row, witness).encode("utf-8")
        if len(source) > 512 * 1024:
            raise ValueError("generated file exceeds the plain-file size limit")
        receipt = {
            "gap": args.gap, "dimensions": [n, m], "mask": mask, "budget": budget,
            "gates": witness["gates"], "output": witness["output"],
            "mode": "replay" if args.witness else "synthesis", "generation_seconds": elapsed,
            "synthesis_method": witness.get("method", witness.get("synthesis_method")),
            "solver": witness.get("solver"),
            "scalar_cases_verified": n * m,
            "statement_sha256": hashlib.sha256(row["statement"].encode()).hexdigest(),
            "lean_sha256": hashlib.sha256(source).hexdigest(), "lean_bytes": len(source),
        }
        if args.statement:
            write_new(args.statement, row["statement"].encode())
        if args.receipt:
            write_new(args.receipt, (json.dumps(receipt, indent=2) + "\n").encode())
        if args.output:
            write_new(args.output, source)
        else:
            sys.stdout.buffer.write(source)
    except (ValueError, OSError, ImportError, RuntimeError) as error:
        parser.exit(1, f"generation failed: {error}\n")


if __name__ == "__main__":
    main()
