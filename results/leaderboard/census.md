# Merged-proof and contributor census

All aggregate figures in this note and its TSVs are **UNVERIFIED as public-page figures**: they are reproducible local-git/GitHub-API calculations, not numbers confirmed on a rendered public page. Public-page confirmations are identified separately. This label does not mean the complete git census was guessed.

Window: **2026-11-14 22:20:00 through 2026-11-28 22:20:00 UTC**. Git snapshot: `b0c66cb04302da4e6d6a5ed8e9326203b879bf01` (`upstream/main`, fetched 2026-11-28). GitHub redirects `brilliant-hq/pequalnp-proofs` to `open-goat/pequalnp-proofs`; the API and public PR pages confirmed that canonical destination. Old-owner GitHub search returned HTTP 422; canonical-owner reads worked.

## Population and completeness

The complete first-parent git history has **32,726 commits**, adding **32,563 surviving Outside proof modules** in this window. Exactly one file was added in each of those proof commits. Internal definitions/helpers and the subsequently deleted `L_lbp_lbp_r1_good.lean` fixture are excluded.

The canonical GitHub search was fully paginated in disjoint time partitions: **411 requests, 32,683 distinct PRs**, with page counts, JSON shapes, duplicate checks and interval coverage validated. Search omitted **28** PRs whose direct API records confirm `merged=true`; these were recovered by reconciling every git proof addition. This produces **32,711 known merged PRs**, including **32,557 Outside proof modules** and **154 internal/other PRs**. Search totals alone would undercount.

**All tables below use the 32,557 PR-confirmed Outside modules: 28,480 L modules, 3,723 R subunits, 354 V exact-size modules.** Six further proof files are present in main but excluded from these merge-confirmed tables: PRs **#15874, #15964, #58690** are closed with `merged=false`; direct reads of **#3483, #3381, #3315** return **HTTP 404**. These are the exact upstream PR records that could not be obtained. `census-reconciliation.tsv` preserves these distinctions. Merged modules remain a proxy for accepted work, not an independently audited leaderboard-credit ledger.

`merged-census.tsv` contains all known merged PRs, joined to exact proof modules, families, byte sizes and main commits. `contributor-daily.tsv` uses PR author handles and UTC `merged_at` dates, not guessed mappings from git display names. `census-query-audit.json` records every paginated search query; `census-summary.json` provides the final aggregates.

## Families

`L-meta` is a program prefix, not a proof-cost class. The difficult family used by `L_meta_40411` means the final theorem pattern `HasCircuitSize 6 ... → ... Monotone2 ...`; six-input one/two-hot existential circuit witnesses are a different family. Positive standalone `RepSizeAtMost` bounds are separated from negations, exact-size conjunctions and general relations. R/V modules remain separate rather than being silently counted as full L proofs. Remaining predicates are grouped conservatively; this is a theorem-shape taxonomy, not a claim to have recovered every desk family label.

| Family | Modules | Share of merge-confirmed Outside modules | Median source bytes |
|---|---:|---:|---:|
| Six-input unrestricted-to-monotone comparison | 8,287 | 25.45% | 223,806 |
| Edge-function one-NOT elimination/comparison | 6,589 | 20.24% | 251,710 |
| R subunits | 3,723 | 11.44% | 5,520 |
| Other meta statements | 3,535 | 10.86% | 36,475 |
| Bipartite `RepSizeAtMost` upper witnesses | 2,217 | 6.81% | 1,471 |
| Six-input one/two-hot upper witnesses | 2,667 | 8.19% | 1,280 |
| Remaining families | 5,539 | 17.01% | — |

The difficult six-input family is **25.45% of all merge-confirmed Outside modules**, or **29.10% of L-only modules**; other families are **74.55% / 70.90%**, respectively. Full counts and byte ranges are in `family-census.tsv`. Source bytes are not measured Lean RSS or CPU time.

## Contributors and throughput

| Contributor | Window proof modules | Six-input comparisons | Nov 27 UTC | Nov 28 UTC through 22:20 | Median bytes, all families |
|---|---:|---:|---:|---:|---:|
| foudress | 2,423 | 507 | 139 | 819 | 4,309.0 |
| odinfree | 2,017 | 960 | 453 | 1,156 | 211,396.0 |
| Leg0shii | 1,421 | 362 | 349 | 427 | 156,718.0 |
| Zigler | 1,282 | 763 | 31 | 1,065 | 243,065.0 |
| willakone | 1,172 | 559 | 71 | 602 | 244,983.0 |
| koolkao | 1,115 | 398 | 522 | 572 | 251,411.0 |
| MedicV2 | 633 | 215 | 200 | 327 | 223,231.0 |
| wneb-creator | 13 | 2 | 5 | 2 | 121,621.0 |

The leaders did not simply avoid large truth-table proofs. On Nov 28, odinfree merged 787 six-input comparisons, Zigler 760, and foudress 318. Their latest sampled PRs show tiny constructive witnesses, but those samples are not representative of their whole histories. See [techniques.md](techniques.md) for source-level comparisons.

The recent output mix did change. In the **last six hours (16:20–22:20Z on Nov 28)**, all contributors merged **2,694 proof modules**: **46 (1.71%)** in the difficult six-input comparison family, **1,559 (57.87%)** one/two-hot upper witnesses, and **561 (20.82%)** bipartite `RepSizeAtMost` upper witnesses.

| Contributor | Last-six-hour modules | One/two-hot witnesses | RepSizeAtMost witnesses | Difficult six-input comparisons |
|---|---:|---:|---:|---:|
| odinfree | 152 | 47 | 77 | 0 |
| Zigler | 150 | 148 | 1 | 0 |
| foudress | 496 | 471 | 12 | 0 |
| wneb-creator | 0 | 0 | 0 | 0 |

Since Nov 27 00:00Z, the same window gives **7** merged proofs for us versus **1,609 odinfree, 1,096 Zigler and 958 foudress**. These are throughput comparisons, not acceptance probabilities or compute-efficiency measurements.

**Generator scripts committed alongside proof modules: 0 / 32,557** (also zero alongside the six main-only modules). Every counted proof commit adds exactly one file. That matches CONTRIBUTING's one-file rule; it does not show that contributors lack private generators. Shared LRAT generator utilities exist upstream in separate internal commits.

## Points and acceptance

**Points per accepted proof, by family or contributor: NA.** Git and GitHub PR metadata do not contain the awarded-point ledger, and the live rendered contributor page did not expose usable totals. Do not divide stale search-cache leaderboard points by current merge counts. The reported 275 points may cover earlier proofs: our window contains 13 merged proof modules, including one on Nov 23 and five R subunits on Nov 25. Therefore 275 / 7 is not an established yield for the Nov 27–28 swarms.

The complete author-specific PR query for submissions created Nov 27–28 returned **13 PRs: 7 merged, 5 closed without merge, 1 open**, a **53.85% observed PR merge fraction**. This differs from the owner's **approximately 7 accepts / 25 swarms = 28%**: the swarm denominator is **UNVERIFIED, owner-reported**, and failed local swarms need not produce PRs. Public data does not reveal the leaders' swarm starts, retries or compute spend, so their acceptance probability cannot be inferred from their daily merge throughput. Our last merge in this period was L-meta-43022 at 2026-11-28 07:06:37Z; the owner's 07:40Z flat-score time may reflect later point publication, but that lag is unverified.

Public pages read 2026-11-28 confirm that [L-meta-40411, PR #48515](https://github.com/open-goat/pequalnp-proofs/pull/48515) and [L-meta-40441, PR #48427](https://github.com/open-goat/pequalnp-proofs/pull/48427) were authored by **Leg0shii**. They are source templates, not our merged credit. PR #48515 describes a “live-wire lower-bound search” and a matching circuit found by SAT. [Our L-meta-43022, PR #51489](https://github.com/open-goat/pequalnp-proofs/pull/51489) explicitly says **“ACCEPTED (checker exit 0)”**. Our two merged six-input-comparison modules in the window are 43022 and 43706.

Public pages also confirm the authors and merged status of [odinfree #61110](https://github.com/open-goat/pequalnp-proofs/pull/61110), [Zigler #61280](https://github.com/open-goat/pequalnp-proofs/pull/61280), and [foudress #61102](https://github.com/open-goat/pequalnp-proofs/pull/61102), all read 2026-11-28. The live [contributors page](https://pequalnp.com/contributors) opened as a shell without the numeric leaderboard; direct guessed contributor-profile routes were inaccessible. No leaderboard totals from search snippets are treated as live measurements.
