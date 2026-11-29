# Measured fit: no qualifying submission

**No new proof was submitted.** None of the 342 prior compact candidates was
currently offerable. The surviving positive candidate, **L-meta-54303**, asks for
10 gates but has mathematical minimum **11**, established below by independently
reproduced finite enumeration and a matching witness. This obstruction is **not
Lean-checked**. Its exact lease request was also refused because another PR was
waiting for review.

To obtain an actual checker measurement despite that selection failure, this run
used the already merged tiny witness **L-meta-53581 as a diagnostic control**.
After the requested import transform, the real repository checker returned
**ACCEPTED (check)**, but its maximum process RSS was **12,735,808 KiB
(12.146 GiB)** in **59.29 seconds**. Direct Lean needed **3,081,224 KiB
(2.938 GiB)** in **6.30 seconds**. Thus this control does not meet the requested
approximately 5.5 GiB submission threshold, or demonstrate a 6.5 GiB fit.
Acceptance of an already merged control is not completion of a new desk unit.

The results are retained on fork branch `pnp/measured-fit`; no upstream PR is
appropriate for these research artifacts. No Lean source changes remain.

## Selection and desk actions

Read the prior work at `cbcca33072c69bde7124dd91d663b9734031d3f1`
(`results/memfit48117`), `52d4bfa02fe6f9084a7031e69719321d807491cd`
(`results/compact`), and `c433774d3a7d9d5da992d76b9c24d8c7ba82f0f5`
(`results/leaderboard`) before choosing work. Those lists contain no calibrated
RSS predictions; source size and promise-case counts are only structural proxies.
L-meta-54212 was excluded as requested.

The saved public [board snapshot](candidate/board.json), updated
2026-11-29T00:41:23.465Z, contains no offerable prior compact entry. Of 342 entries,
334 are absent, six are non-offerable twins, one has a pending PR, and one is
reserved. Exact rows distinguish withdrawal from a mere missing board entry.
See [selection audit](candidate/selection-audit.md) and
[counts](candidate/selection-summary.json). Broader sampling of current helper
statements found substantive open circuit problems, not a verified cheap replacement.

Actual script calls, in order:

1. `tools/pnp.sh next --level warmup --kind prove` returned the excluded
   six-input L-meta-48117. It was immediately released with `other`; the generated
   placeholder was removed. The [release response](logs/release-48117.stdout)
   confirms release. No work was claimed for that unit.
2. `tools/pnp.sh next --unit L-meta-19056` was
   [refused as paused_dead](logs/next-19056.stdout).
3. `tools/pnp.sh next --unit L-meta-54303` was
   [refused because PR 64941 for L-meta-60752 waits for review](logs/next-54303.stdout).
   The [structured PR response](logs/blocking-pr.json) confirmed it was open.
   That unrelated PR was not changed.

No target lease remained, so there was no target to release after screening.
`tools/pnp.sh check` and `submit` were not run on an unleased or false target.
The current `check` command is a build/format check, not the independent checker.
The current `submit` command also hardcodes branch `<gap>`; using it unchanged
would violate the owner's restriction to `pnp/measured-fit`.

## Why L-meta-54303 cannot be the requested positive unit

The [exact public row](candidate/row54303.json) asks for a monotone AND/OR circuit
of at most 10 gates for the 4 by 6 matrix with mask 815612, on one-row/one-column
inputs. Four successive restrictions delete duplicate indicators (original row
2, then columns 1, 4, and 5). Every intermediate matrix keeps all indicators
necessary for a monotone representation. Fixing each indicator false therefore
eliminates at least one gate. A hypothetical 10-gate circuit would give a
six-gate circuit for the remaining 3 by 3 six-vertex path, signature 94.

After constant/copy elimination and output-cone pruning, that core uses all six
inputs. Counting binary operand slots shows that a circuit with at most six
gates is a read-once formula or has exactly one wire read twice. Enumerating the
shared read-once subformula and the outer formula with two copies of its output
is exhaustive. All **1,653 cases** exclude signature 94. An independent bottom-up
implementation reproduces every case. A second, larger enumeration directly on
the original ten inputs also excludes every surviving case. A separate Z3 core
check agrees, but the argument does not depend on its verdict.

An explicit 11-gate circuit was independently evaluated on all 24 promised inputs,
giving the matching upper bound. Full definitions/model audit, normalization,
restriction argument, recurrence and limitations are in
[54303-p6-audit.md](candidate/54303-p6-audit.md). The
[second proof/check](candidate/54303-obstruction.md) and
[upper witness](candidate/54303-upper11.json) are also retained.
The original 10-gate Z3 attempt was stopped after the independent obstruction;
its status is **unknown/interrupted**, not UNSAT. Complete search logs are in
`synthesis/`.

This is the brief's false-posted-statement exception to the 90-minute minimum,
not an inference from a timeout or a missing lemma. It does not turn this run
into a successful positive-witness submission.

## Real checker control

Control unit: **L-meta-53581**, 4 by 6 mask 902959, posted bound 11. It was already
merged, and was selected from the compact report's witness-pattern examples.
The original has only `import PEqualNP.Defs`. For the requested transform, a
scratch input prepended `import Mathlib`, then the unchanged
[memfit_transform.py](memfit_transform.py) was invoked with `--minimal-imports`.
The resulting [measured source](control/L_meta_53581.transformed.lean.txt) uses:

```lean
import Mathlib.Data.BitVec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import PEqualNP.Defs
```

The whole theorem declaration and proof remained byte-identical. This is a test
of the requested transform on a known small witness, not a claim that these four
extra Mathlib modules are needed by the original witness. The source was placed
temporarily at its existing module path for checking, then restored byte-for-byte.
Transformation hashes and preservation checks are in [transform.json](control/transform.json).

| Run | GNU time peak RSS, KiB | GiB | GNU time wall seconds | Verdict |
|---|---:|---:|---:|---|
| Direct Lean on transformed control | 3,081,224 | 2.938 | 6.30 | Exit 0 |
| Real checker on transformed control | 12,735,808 | 12.146 | 59.29 | ACCEPTED (check), exit 0 |
| New posted target | N/A | N/A | N/A | No suitable leased target; not checked |

Actual real-checker command:

```sh
node tools/check-lean.mjs lean/PEqualNP/Outside/L_meta_53581.lean /tmp/oec/pnp-measured-fit/control/statement.txt check
```

The checker's [complete output](control/real-checker.stdout) reports standard
axioms `[propext, Quot.sound]` and kernel rechecking of 1,717 project constants.
The [GNU time log](control/real-checker.time.txt),
[monitor receipt](control/real-checker.json),
[process samples](control/real-checker.rss.csv), and full stderr are retained.
The monitor's 59.556 seconds includes polling overhead; 59.29 is the timed command.
Equivalent direct-Lean evidence is beside it.
CSV sample files retain every row and cell; their line endings were normalized
to LF for the repository whitespace check. Original CRLF copies remain in scratch.

GNU time reports the maximum individual-process RSS, not aggregate physical
cgroup memory. The sampled process-tree sum peaked at 13,602,492 KiB and can
double-count shared pages. The existing 16 GiB container cgroup was readable
but not writable: no isolated/resettable checker cgroup or systemd scope was
available. Its preexisting peak was 17,180,053,504 bytes both before and after;
that mixed-workload peak is **not a checker measurement**. Before/after counters
are retained, with no OOM kills. The local run had a 20-minute wall guard and a
15 GiB sampled process-tree guard; neither fired. It was **not** a run under a
6.5 GiB cgroup cap. The observed verifier process alone exceeded both requested
memory thresholds.

The current checker independently loads full Mathlib in its statement environment
(`lean/CheckLemma.lean`), so proof import narrowing does not remove that cost.
This observation and the control measurement justify investigating verifier memory
before another witness attempt; they are not a proof that every possible runner
or future checker must use this much memory.

## Environment, next unit, and provenance

The initial clone was stale and lacked Lean, Mathlib's cache, and `/usr/bin/time`.
Read authentication initially failed; the installed retry helper recovered the
fetches. Branch `pnp/measured-fit` was fast-forwarded to upstream
`902dcb7f9a3c9ca53ae1e1dc6a424a8f82557473` before work. Lean 4.36.0 was recovered
from its official release, and `lake exe cache get` completed before project
builds. `lake --no-build build +Mathlib` confirmed the prebuilt cache; Mathlib
mathematical source was not compiled. Defs/checker preparation was a separate
successful run, with full logs under `logs/`.

Because `/usr/bin/time` is absent and `/usr/bin` is unwritable, the measurements
used genuine GNU Time 1.9 built unchanged under scratch. Its source files were
checked against the upstream tag and its RSS/exit behavior smoke-tested.
[Toolchain](environment/lean-recovery.json) and
[time provenance](environment/time-recovery.json) identify the exact artifacts.
The checker queue used one Lean worker; no repository checker, pinned configuration,
or definitions were altered.

**Next recommended unit: none currently verified eligible.** Refresh the desk
after the pending PR clears and after establishing a lower-memory verifier run.
Prefer a newly posted small positive witness with a scalar-validated circuit
within its exact bound. Do not retry L-meta-54212 or L-meta-54303 at their posted
10-gate bounds. L-meta-53581 is a useful repeatable control only, already merged.

Public pages read on **2026-11-29**: the
[pinned 53581 source](https://github.com/open-goat/pequalnp-proofs/blob/902dcb7f9a3c9ca53ae1e1dc6a424a8f82557473/lean/PEqualNP/Outside/L_meta_53581.lean)
says “6 lines (5 loc) · 511 Bytes”; the
[participation page](https://pequalnp.com/join.txt) says “Import only what you use”.
The exact desk row was read as saved public JSON; the browser could not render it.
All local resource measurements, finite case counts, and desk aggregate figures
are **UNVERIFIED as independently page-published figures**; their local evidence
is retained here. No numerical resource claim is inferred from source size.

Reproduce the two independent small enumerations from the repository root:

```sh
python3 results/measured/candidate/p6_one_share.py
python3 results/measured/candidate/p6_verify_independent.py
```

These scripts now resolve artifacts beside themselves; original absolute scratch
paths in measurement receipts record the actual run. The full original-model
enumerator and its complete output are also retained. See `validation.txt` for
independent final review, timing, and delivery status.
