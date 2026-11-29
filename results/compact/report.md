# Compact circuit witness pilot

**Generator delivered; the selected posted bound is false by an independently
reviewed mathematical argument. No Lean checker verdict or checker-fit result
was obtained.** L-meta-54212 asks for ten gates, while the argument in
[obstruction.md](obstruction.md) gives a lower bound of eleven, and the separate
[eleven-gate witness](upper11-not-a-solution.json) matches every promise input.
The lower-bound argument is **not Lean-checked**. No upstream PR or desk lease
was created. This is the false-statement exception to the requested minimum
working time, not an inference from unsuccessful search.

Unless explicitly marked page-confirmed, numerical observations here are
**UNVERIFIED as independently published figures**: they are local measurements,
source counts, or computations, with the corresponding evidence retained.
The mathematical argument has two independent reviews but no repository
checker acceptance.

## Pattern chosen

Use odinfree's inline existential circuit: a topologically ordered list of
AND/OR gates and an output wire; `simp [PEqualNP.MetaComplexity.Monotone2]`
discharges gate shape, `decide` discharges size, and `decide +kernel` checks the
finite promise inputs. It emits no certificate atlas or regenerated tables.
The [pinned L-meta-53581 source](https://github.com/open-goat/pequalnp-proofs/blob/63656844dfd087268b52faf6233b45e794682a3d/lean/PEqualNP/Outside/L_meta_53581.lean)
says **“6 lines (5 loc) · 511 Bytes”** (page-confirmed, read 2026-11-28).

Zigler's compared witness adds a Boolean shape checker and soundness helpers;
foudress's uses explicit membership cases. Both are sound alternatives, but
the inline pattern needs less helper code for this family. The source links,
merged-PR confirmations, sizes and tactic comparison are in
[patterns.md](patterns.md). Source size is not an RSS prediction.

## Unit selection and exact failure

I first read the required diagnosis and candidate table at fork commit
`c433774d3a7d9d5da992d76b9c24d8c7ba82f0f5`, the `pnp/memfit-analysis` results,
and the later `pnp/memfit-48117` report. Their RSS predictions are unavailable;
the requested “smallest predicted RSS” therefore cannot be selected honestly.
The older twenty-row watchlist had no offerable entries on the refreshed board.

The read-only board snapshot updated **2026-11-28 23:40:50.123 UTC** had one
offerable row among the 342 matching small bipartite monotone upper-bound titles:
**L-meta-54212**, a 4×6 matrix, mask **288361**, budget **10**. Its finite evaluation
proxy is 24 promise pairs × 10 gates = 240 gate evaluations. It is outside the
oversized universal six-input comparison family. This is availability and a
structural proxy, not a calibrated memory forecast. See
[selection.tsv](selection.tsv), [the complete matching refreshed census](refreshed-candidates.tsv),
and [snapshot hashes and the exact selection predicate](provenance.json).

The [public row](https://pequalnp.com/desk/row?gap=L-meta-54212) was fetched without
taking a lease. Its exact statement is preserved in [statement.txt](statement.txt)
and [row.json](row.json). Availability/publication observations are UNVERIFIED
as rendered-page figures because the browser could not render the row; the
public JSON was actually read. A later read still posted the same statement.

The first measured generator invocation stopped at **witness synthesis**:
Z3 returned `unknown: timeout`. The generator emitted no Lean file. Three
separate bounded Kissat configurations also returned `UNKNOWN`; none established
unsatisfiability. An eleven-gate construction passes all 24 scalar cases, but
the generator correctly rejects it against the posted ten-gate budget.

The subsequent obstruction is independent of these search outcomes. No isolated
vertices or full rows/columns forces all ten indicators to be used. A circuit
with at most ten binary gates is therefore read-once or has exactly one shared
wire. The latter forces a shared OR support S that is independent, contains
only twins on each side, and leaves disjoint bicliques after deletion. Every
eligible S instead leaves an induced four-vertex path. The full argument has
a short handwritten case split as well as [29 explicit finite witnesses](obstruction.json).
Two reviewers independently audited normalization against the actual Lean
circuit conventions and the structural argument; separate enumerations agree.

## Measurements and checker status

GNU time 1.9 `-v` was used. `/usr/bin/time` was absent and `/usr/bin` unwritable,
so the genuine GNU executable was built under scratch; see
[time-recovery.txt](time-recovery.txt). KiB below is GNU time's reported `kbytes`.
Full stdout/stderr/time logs are retained, including failures.

| Stage | Wall seconds | Peak RSS, KiB | Result |
|---|---:|---:|---|
| Cached project preparation: Defs + checker binary | 255.24 | 2,997,324 | Build exit 0; not the target proof |
| Actual generator, Z3, recorded posted unit | 601.37 | 74,576 | Exit 1, synthesis timeout |
| Kissat default, same finite problem | 600.00 | 22,728 | `UNKNOWN` |
| Kissat SAT preset, same finite problem | 600.00 | 28,576 | `UNKNOWN` |
| Kissat UNSAT preset, same finite problem | 600.01 | 20,560 | `UNKNOWN` |
| Target Lean build / repository checker | N/A | N/A | **NOT RUN: no valid ten-gate witness** |

Sources: [preparation](logs/preparation.time.txt),
[generator](logs/generation.time.txt), [generator stderr](logs/generation.stderr),
[Kissat default](logs/kissat.time.txt), [SAT preset](logs/kissat-sat1.time.txt),
[UNSAT preset](logs/kissat-unsat2.time.txt). Preparation used pinned Lean 4.36.0,
prebuilt Mathlib, and one build worker. `lake exe cache get` completed before
any project build, and `lake build --no-build +Mathlib` confirmed the cache;
Mathlib mathematical source was not built.

The generator measurement had a 1,200-second outer limit and a sampled aggregate
RSS cutoff of 6,347,656 KiB (about 6.5 decimal GB); neither cutoff fired. Aggregate
RSS may double-count shared mappings and can overshoot between samples. It is
not a hard cgroup limit. No claim that the final proof/checker fits the requested
budget follows from generator or preparation measurements.

## Generator usage

`gen.py` supports the exact numeric bipartite `RepSizeAtMost` statement form,
with at most 64 promise pairs and a gate budget at most 32.
It fetches only the read-only public row unless `--row` supplies a saved copy,
validates the gap/module/path/statement, attempts a constructive cover followed
by bounded Z3 synthesis, and independently evaluates every promised pair before
emitting Lean. It preserves the posted statement byte-for-byte. It reports
search failure without treating it as a refutation. Existing differing output
files are never overwritten.

General usage line (replace GAP, FILE and the package path):

```sh
python3 -B results/compact/gen.py GAP --z3-python /path/to/z3-python --timeout 600 --output FILE
```

Z3's Python package is required only when the constructive covers fail;
this run used the official Z3 5.3.3 wheel. A saved valid circuit can instead be
provided with `--witness CIRCUIT.json`, requiring only Python's standard library.
`--statement` saves the exact checker input; `--receipt` saves the checked
circuit, source hash and generation metadata. Use a fresh receipt path for each
timed invocation. The measured invocation, including all arguments, is in
[generation.json](logs/generation.json). Re-running it on this false bound is
expected to fail rather than emit a proof.

Reproduce the finite obstruction without a SAT solver:

```sh
python3 -B results/compact/obstruction.py > /tmp/oec/pnp-compact-witness/reproduced-obstruction.json
```

The next-best encoding is a named circuit with separate shape, size and finite
evaluation lemmas, splitting evaluation by row if needed. It is unbenchmarked
here and cannot repair a false gate budget. A future positive pilot should first
have a witness within the exact posted bound; this job tested no second posted
unit and obtained no target checker acceptance.
