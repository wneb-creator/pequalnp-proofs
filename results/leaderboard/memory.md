# Memory evidence and a concrete rewrite experiment

Read on 2026-11-28. The three proof sources below are in upstream commit
`b0c66cb04302da4e6d6a5ed8e9326203b879bf01`. All source-counted figures are
**UNVERIFIED as published measurements**; they are reproducible counts, not RSS
estimates. No source in this analysis establishes a proof structure that stays
below 5 GB.

| Proof | UTF-8 bytes | Lines | Slice atlas rows | Combined atlas rows | Kernel blocks | Largest block |
|---|---:|---:|---:|---:|---:|---:|
| L-meta-40411 | 289,663 | 3,499 | 820 | 9,317 | 128 | 96 rows |
| L-meta-43022 | 264,747 | 3,596 | 2,739 | 5,176 | 107 | 96 rows |
| L-meta-36963, Leg0shii | 513,572 | 4,798 | 2,932 | 13,640 | 538 | 32 rows |

The [40411](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/L_meta_40411.lean),
[43022](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/L_meta_43022.lean)
and [36963](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/L_meta_36963.lean)
pages confirm line counts and rounded file sizes. Full source and row counts were
read through git and the structured GitHub contents API. The atlas counts agree
with the archived `results/memfit/tables.tsv` at fork commit
`6660a70bf7d4642fa699fb650a58ca0e3ef6d1c8`.

All three already have a reusable correctness core, separate per-input atlases,
separate row-block lemmas, and an aggregate proof assembled with `concat`.
40411 is **not** one monolithic `decide` invocation. Their copied model retains
`BitVec 512`, `Fin 512`, and nine-input helper infrastructure even though the final
statements have six inputs. Specializing to 64 rows is a plausible further
experiment, but it requires regenerating constants and checking the reduction;
changing the number alone is not a valid rewrite.

The larger 36963 demonstrates a more finely split construction, not a demonstrated
memory bound. Its [merged PR](https://github.com/open-goat/pequalnp-proofs/pull/47815)
also records that an initial check “ran past the time limit of 20 minutes.” Its
author describes a store of previously solved statements. Counting only eventual
merges hides those unsuccessful checker runs.

Keep `decide +kernel` for closed certificate checks: the
[Lean reference](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/)
says it “reduces the `Decidable` instance only once instead of twice.” Switching
to ordinary `decide` is not a justified memory remedy. Native evaluation is not
allowed by this repository's axiom policy. Sharing additional proof lemmas should
stay within the file or use only modules explicitly allowed for the gap.

**Concrete experiment prepared, not Lean-tested:** `split_kernel_blocks.py`
replaces each oversized block with consecutive blocks and reassembles the
original named theorem using the existing `concat` lemma. Applied to 43022 at
32 rows, it changes 88 declarations, grows 107 leaves to 270, preserves coverage
of all 7,915 rows and the final theorem text, and grows the file to 300,828 bytes.
The generated proof is scratch output, not a submitted proof. An independent
integer-interval check found no missing, duplicated, or shifted rows. Reduced
temporary kernel work per declaration is the hypothesis; increased declaration
overhead and concurrent checking can offset it. **RSS improvement: UNVERIFIED.**

Example reproduction from the repository root:

```sh
python3 results/leaderboard/split_kernel_blocks.py \
  lean/PEqualNP/Outside/L_meta_43022.lean \
  /tmp/oec/pnp-leaderboard-diagnosis/memory/new-split32.lean --max-rows 32
```

The requested local baseline and failing-unit rewrite benchmark could not run:
`lake`, `lean`, and `elan` are unavailable on PATH; the project has no `.lake`
cache; `/usr/bin/time` is absent. The documented home toolchain location was
inaccessible; no permission bypass was attempted. No Mathlib source build was
attempted. The failed generated 48117 and 47443 files are absent from upstream;
their reported 7.10 GB and >16 GiB peaks remain **UNVERIFIED: owner reports, no
corresponding local logs**. No baseline RSS or wall time was invented.

There is one useful historical timing: [43022's PR](https://github.com/open-goat/pequalnp-proofs/pull/51489)
says “ACCEPTED (checker exit 0)”; its [authoritative run](https://github.com/open-goat/pequalnp-proofs/actions/runs/46113566873)
shows a successful check job of **14m 8s**. The jobs API isolates the BASE checker
step at 05:49:04–06:00:03 UTC, **659 s** (**UNVERIFIED on the rendered page;
derived from public API timestamps**). This includes compilation and verification,
not setup, and is not a local CPU-time or RSS measurement.

Finally, the [current authoritative workflow](https://github.com/open-goat/pequalnp-proofs/blob/main/.github/workflows/authoritative.yml)
does **not** impose a universal 6.5 GB cap. Its formula in KiB is
`max(min(MemTotal - 1572864, 6815744), MemTotal - 3145728)` and it permits swap.
The source describes approximately 6.5 GB on an 8 GB runner and 12.7 GB on a
16 GB runner. It gives a proof 20 minutes plus four minutes for each listed
outside dependency, capped at 45 minutes. Therefore historical acceptance does
not demonstrate that the Mac's guard or a 5 GB target will pass the same file.

For newer cheap witnesses, PRs 62460 (58807) and 56942 (53052) expose no issue
comments. PR 62460 also exposes no check runs or commit statuses; its public
Checks tab is empty. Their merge timestamps cannot be used as checker durations.
