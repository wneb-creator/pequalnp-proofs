# Why our score stopped

**Our selection and proof engine stopped matching the available work.** The leaders use several reusable engines and recently shifted to compact circuit witnesses. More swarms behind the same probe will repeat the bottleneck.

Read **2026-11-28**; census ends **22:20Z**. Aggregates below are **UNVERIFIED as rendered-page figures**: calculated from reconciled git/GitHub records or public desk JSON. Swarm counts and memory failures are owner reports; the awarded-point ledger was unavailable.

The last 14 days contain **32,557 confirmed merged proof modules**: **8,287 (25.45%)** difficult six-input monotone comparisons and **74.55%** other families. During the final six hours, only **46/2,694 (1.71%)** were that difficult family; **1,559 (57.87%)** were one/two-hot witnesses and **561 (20.82%)** bipartite upper bounds. Odinfree/Zigler/foudress merged **152/150/496**, versus our **0**, with none of their recent proofs in our difficult family. Earlier, they solved many such comparisons using different engines. [Census](census.md).

Since November 27, we have **7 merged / 13 submitted PRs (53.85%)**; reported **7/~25 swarms ≈28%** includes failures before submission. Leaders' swarm denominators are unknown. **40411 and 40441 are Leg0shii's templates**, not our credited merges. Points per accepted proof are **NA**: lifetime 275 points divided by seven recent merges mixes periods. [Public attribution](https://github.com/open-goat/pequalnp-proofs/pull/48515).

Ranked changes:

1. **Broaden the generator and select by current availability and statement type.** Add SAT-synthesized one/two-hot and bipartite upper-bound witnesses. Their merged median sources are **1,280/1,471 bytes**, versus **223,806** for the comparison family; this is not a measured speedup. All **2,021** two-lit entries were unavailable at 22:23Z, **1,863** with PRs pending. At the 22:52Z refresh, only **L-meta-54168 (47 points)** among our twenty retained candidates was offerable. Watch fresh supply. [Conditional watchlist](candidates.tsv), [method and availability](candidates-method.md).
2. **Require measured resource fit before scaling.** The prior unbenchmarked memfit screen selected the subsequently reported failing 48117. Record search time, checker time, RSS and outcome per attempt; use the requested **5 GB** target as a measured admission margin. The recovered 43022 checker step took **659 s**, with no RSS available. This container lacks Lean, Mathlib cache and `/usr/bin/time`; baseline and rewrite benchmarks could not run. [Evidence](memory.md).
3. **Replace the lower-bound engine selectively.** Odinfree's 49311 uses packed DAG certificates, reusable subproblem lemmas and blocks of at most **32 nodes**; Zigler/foudress also use restriction-based search. Our atlas already has shared lemmas and separate tables. A prepared **96→32-row** rewrite preserves coverage but remains **unbuilt**, with no demonstrated memory saving. [Engine comparisons](techniques.md).

No generator accompanied any counted proof commit; private generators remain unknown. Physical points/GB-second rankings are **NA**; candidate scores are structural proxies. No PR, proof submission or desk lease was made.
