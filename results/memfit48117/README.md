# memfit48117: partial memory experiment

**No complete L-meta-48117 proof or checker fit was obtained.** The useful completed
increment is a generic import transformation and a full 43022 proof that compiles
at **4.87 decimal GB peak RSS**. This is direct Lean compilation, not acceptance by
the repository's independent checker. No PR was opened. All deliverables stay in
`results/memfit48117/` on fork branch `pnp/memfit-48117`.

## Completed measurements

GNU time 1.9 `-v` on Linux; KB in its output means KiB. GB below means decimal
GB, so the requested 5 GB target is about 4.657 GiB. Complete stdout, stderr and
GNU time output are in `logs/`; exact machine-readable figures in
`measurements.json`.

| Unit / variant | Peak KiB | Peak GB | Wall seconds | Result |
|---|---:|---:|---:|---|
| 43022, unchanged merged proof | 9,139,884 | 9.36 | 309.78 | Lean exit 0 |
| 43022, minimal imports | 4,756,408 | 4.87 | 314.99 | Lean exit 0; source guard passed |
| 43022, minimal imports + 64-bit signatures | 4,912,544 | 5.03 | 323.04 | Lean exit 0 |
| `True`, import Defs, real repository checker | 13,129,928 | 13.45 | 68.04 | ACCEPTED (check), axioms [] |
| 48117, template baseline | — | — | — | Not reconstructed |
| 43022, smaller chunks / separate slice lemmas | — | — | — | Generated; not compiled |

The historical 48117 peak of about 7.1 GB in the brief is **UNVERIFIED**: its source,
generator and measurement log were unavailable. It is not a measurement from this
run. The recovered runtime also did not reproduce the expectation that unmodified
43022 fits. Comparing these runs with historical machine figures requires care.

The width64 run finished successfully and wrote complete GNU time statistics;
a vendor/environment interruption prevented the Python wrapper from writing its
final JSON. Its row above is recovered from the completed time log. The baseline's
process-tree sampler did not work in this environment; its zero sample fields are
unavailable data, not zero RSS. All table peaks come from GNU time.

## Where the memory went

Serial diagnostic prefixes, one Lean thread, gave:

| Prefix | Peak KiB | Wall seconds |
|---|---:|---:|
| Full Mathlib + Defs imports only | 7,221,628 | 11.91 |
| Defs imports only | 2,901,224 | 2.25 |
| Original 512-bit generic core, before s0 tables | 7,508,240 | 34.57 |
| Same generic core, minimal imports | 3,172,008 | 27.17 |

Thus import narrowing saved about 4.44 decimal GB before certificate tables were
present. Prefixes used profiling only for diagnosis. They do not isolate each of
`s0..s5`, `alls0..alls5`, `allgb`, `fullBound`, `fullRoots`, `fullWord` and `mono`;
that declaration-by-declaration attribution remains unfinished. `make_prefixes.py`
produces closed prefixes at those boundaries for further experiments.

The current real checker imports full Mathlib independently of the proof imports
in `lean/CheckLemma.lean` (base commit below). Its accepted `True` probe shows a
large verifier cost in this runtime. This is not a 48117 verdict or a proof that
all runner configurations must exceed the target. No optimized 43022 proof was
run through the real checker. `diagnostics/checker-accounting.txt` distinguishes
process RSS from the pipeline's cgroup accounting and records local probe limits.
Summing process-tree RSS double-counts shared pages and is not physical memory.
The completed probe used a higher local RSS allowance; it did not pass a 5 GB cap.

## Reusable transformation

`memfit_transform.py` takes a **fully generated, valid** 40411-family proof; it does
not create a certificate for another truth table. The best measured recipe only
replaces `import Mathlib` with:

```lean
import Mathlib.Data.BitVec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
```

It retains `import PEqualNP.Defs`. Everything after the import header, including
all certificate data and the posted theorem, remains unchanged for this option.
`L_meta_43022.lean` is the completed output. The script checks source structure,
name collisions and the 512 KiB size limit. Further selectable transformations
and their limitations are described in `transform-notes.md`.

From the repository root, with pinned Lean and cached Mathlib available:

```sh
mkdir -p /tmp/oec/pnp-memfit-48117/reproduce
python3 results/memfit48117/memfit_transform.py lean/PEqualNP/Outside/L_meta_43022.lean /tmp/oec/pnp-memfit-48117/reproduce/43022.lean --minimal-imports --metadata /tmp/oec/pnp-memfit-48117/reproduce/43022.json
cd lean
LEAN_NUM_THREADS=3 lake env lean /tmp/oec/pnp-memfit-48117/reproduce/43022.lean
```

For measurements use `measure.py --help`, passing a GNU time binary via `--time`,
explicit `--cwd`, a fresh `--prefix`, and the command after `--`. The saved environment
promised in the job was absent: Lean v4.36.0 and its Mathlib cache were recovered,
then project Defs/checklemma were built. `/usr/bin/time` was also absent; unmodified
GNU time 1.9 was built and checked against the official source tag. Details and
source hashes are in `environment.json` and `diagnostics/time-recovery.txt`.
No Mathlib mathematical source was built from source.

The 64-bit option removes the template's three unused generic coordinates, not
essential inputs of the function. Crucially it preserves the original table
hash by multiplying the shortened signature by 2396745 modulo 2^61 - 1 before
applying the unchanged hash polynomial. Omitting that adjustment invalidates
certificate lookups. This option passed the complete 43022 proof but used more RSS.
Smaller certificate blocks and separate fullBound slice lemmas were generated and
source-contract checked, but their full Lean runs remain outstanding. Ordinary
`decide` is experimental and unmeasured. Separate files cannot be used as the final
single-file submission; section experiments and opaque boundaries were not run.
Opaque/irreducible changes are not a viable submitted option under the source guard.

## 48117 partial reconstruction

The exact posted target, saved in `row48117.json` and `statement48117.txt`, is
`0xfee8eac8f8e88880`. Exhaustive Python checks over all 720 input permutations and
64 rows found six essential inputs and only the identity symmetry. Therefore
neither dead-input elimination nor input-permutation orbits reduce this target's
six slice proofs. See `diagnostics/symmetry-analysis.json`; both 48117 and 43022
were analyzed. These finite checks are not a proof of the posted theorem.

Old slice certificates were matched from merged units 16303, 15335, 40059, 39593,
36631 and 37161, yielding intended slice bounds [7, 6, 8, 8, 8, 8]. The last requires
a dual transformation. `reconstruction/` preserves matches, a permutation helper,
and the six concrete transfer implications that **did compile** (22.11 seconds,
3,166,376 KiB). Those implications take old lower bounds as hypotheses. A bundle
including the actual certificates failed on an old empty-pool structure mismatch;
the corrected bundle was not rerun. No main atlas or final proof was completed.
A separately found 14-gate monotone circuit was verified by scalar Boolean
Python evaluation on all 64 rows; its JSON and row checks are saved. This does not
establish optimality and its Lean fragment was not compiled.

Consequently the transformation is fully compile-tested on 43022 only, not on a
complete 48117 proof. The missing work is certificate regeneration, a full 48117
baseline, declaration attribution, the remaining variants, and a real-checker run
of the best completed target proof. The user requested early publication of this
coherent partial increment following vendor capacity interruptions.

## Provenance

Repository base: `4a4ee25fa9fd8d9810286572a0e7f1f96dab82bc`; toolchain:
`leanprover/lean4:v4.36.0`. Measurements are local observations backed by the raw
logs, not figures claimed by external pages. Absolute scratch paths in preserved
logs record original invocations; the corresponding delivered logs are beside
this report.

Read on 2026-11-28: the [Lean kernel-decide implementation](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/Tactic/Decide.lean)
explains that "once the proof is added to the environment, the kernel doesn't need
to check the proof again". That describes a tactic optimization, not an exemption
from this repository's independent re-checking. The [posted row](https://pequalnp.com/desk/row?gap=L-meta-48117)
was read without taking a lease. No desk mutation or upstream PR occurred.

See `validation.txt` for independent review and delivery status.
