# L-meta-47066 measured probe

Job: `pnp-probe-47066-1129`.
Message acknowledged: `msg-2f4cfaa881774096d43d238f`.
Branch: `pnp/probe-47066`.

## Disposition

The requested gap was already checked before this job started. No lease was
granted, no other gap was requested, and no duplicate proof will be submitted.
There is no lease to heartbeat or release. Submission result: `none`. The desk
disposition is `already-checked`; no `too-big` release is possible without a
lease. The separate local resource probe below exceeds the submission margin;
it does not establish that no other proof or configuration can fit.

Evidence read on 2026-11-29:

- The [desk status](https://pequalnp.com/desk/step?gap=L-meta-47066) returned
  `state: not_open`, `reason: checked`, and “This step is proved and checked”.
- The current upstream `tools/pnp.sh`, run from a scratch copy with
  `next --unit L-meta-47066`, exited 4: “not leased: L-meta-47066 is not free to
  you now (not open)”. No alternative lease was taken.
- [PR #64170](https://github.com/open-goat/pequalnp-proofs/pull/64170), by
  HalfMoonCake, merged at 2026-11-28 23:46:05 UTC. Its
  [checker comment](https://github.com/open-goat/pequalnp-proofs/pull/64170#issuecomment-7247621040)
  records **ACCEPTED (checker exit 0)**. That verdict belongs to the existing
  upstream proof, not to a submission from this job.
- The proof was added by commit
  `7f5724dcb2bfed5d9a18c52551d14fd56e6108bd`; its Git blob is
  `36ae236231ef4efde0243acd66298f7412709032` and its original size is 394,556 bytes.

## Local resource measurement

Measurement is of the existing checked proof. Proof-source changes are limited
to narrowed imports; compiler scheduling is varied below. The theorem statement
and complete proof body are byte-for-byte unchanged.
The temporary imports are:

```lean
import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib.Tactic.IntervalCases
```

The baseline is upstream main commit
`a293a8817f3675eac0d74ab38e5c045f98a58a17`. The pinned toolchain is Lean 4.36.0;
Mathlib is pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The local Linux x86-64 host reports five logical CPUs and 18,882,662,400 bytes
of physical memory.
The advertised prepared toolchain and cache were absent. The Lean release binary
was recovered from GitHub and its published SHA256 verified. Mathlib is obtained
through `lake exe cache get`, without compiling Mathlib from source.

The narrowed file is 394,614 bytes. Its longest decimal numeral has 10 digits;
the static scan found no `sorry`, `axiom`, `native_decide`, or `#eval`.
Its SHA256 is
`34084f493981fb1988f8241d85b2096a3a712a4e6cde9b09a88abd24445057db`.
The original file SHA256 is
`406df0c259fdcb2e4bb217802e72ffd130d0d98fa4979f4e3c48e55b35454c47`.

Dependencies were built separately with
`lake build PEqualNP.Outside.L_meta_47066:deps` (exit 0, 14.771 seconds).
Each proof measurement then ran
`lake build PEqualNP.Outside.L_meta_47066` with cached dependencies.

| Compiler scheduling | Wall time | Peak memory | Result |
|---|---:|---:|---|
| Default | 224.011 s | 8,811,688 KiB process RSS (8.403 GiB) | Manually stopped after observing a peak above the limit |
| `-j1` | 133.378 s | At least 5,938,308 KiB Lean RSS (5.663 GiB); sampled total 6,824,004 KiB (6.508 GiB) | Stopped at the total RSS limit |
| `-j1 -DElab.async=false`, 6.5 GiB stop | 137.270 s | 5,939,728 KiB process RSS; sampled total 6,821,624 KiB | Stopped at the total RSS limit |
| `-j1 -DElab.async=false`, 12 GiB diagnostic allowance | 875.215 s (14m 35.215s) | 8,414,520 KiB process RSS (8.025 GiB); sampled total 9,298,892 KiB (8.868 GiB) | Build passed, exit 0; above the submission margin |

The last two configurations use temporary root-level `weakLeanArgs` in
`lean/lakefile.toml`. This is a scheduling diagnostic, not the unchanged checker
configuration. `-j1` does not bound total OS threads: Lean can spawn replacement
workers while tasks block on other tasks. The synchronous option disables
asynchronous theorem elaboration and compilation. Neither of the first two
runs establishes a memory fit within the requested 5.5 GB submission margin.

The default-run process peak comes from Linux `wait4.ru_maxrss`. The `-j1`
process figure is an observed `VmHWM` lower bound: terminating the whole process
group prevented Lake from collecting its child's final resource usage. Aggregate
RSS is an approximate 0.2-second sum of process `VmRSS`; it can double-count
shared pages and miss brief peaks. The monitor's initial child-discovery method
did not work on this host, so its default-run aggregate samples are discarded.
The corrected method follows `/proc` parent, process-group, and session IDs and
also observes `VmHWM`. An intermediate 23.311-second run interrupted to repair
the monitor is excluded. Subsequent stops terminate children before the parent
so Lake can collect their usage. These local stop limits are not the
authoritative checker containment mechanism.

The named-file build passed under the final diagnostic configuration, satisfying
the brief's build-pass condition for concluding before 90 minutes. Its peak
still exceeds the requested submission margin. No new local checker verdict or
default-configuration memory-fit claim is made.
`tools/pnp.sh check` and `submit` cannot apply to this job: the exact-unit request
granted no lease, and the named proof file is already on upstream main.

Full stdout, stderr, JSON metrics, and measurement inputs remain under
`/tmp/oec/pnp-probe-47066-1129/`, with prefixes `deps`, `proof-narrow`,
`proof-single`, `proof-sync`, and `proof-sync-complete`. The original proof and
lakefile have been restored byte-for-byte to upstream HEAD. The committed result
contains only this report. No duplicate PR was opened.

## Review and timing

Sub-agents: protocol_review (protocol, import analysis, independent review); toolchain (Lean recovery, Mathlib cache, scheduling analysis).

TIMING total=35 subagents=2
