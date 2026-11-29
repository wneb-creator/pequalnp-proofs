# Compact witness pattern research

Read 2026-11-28. Sources were inspected in the local git tree `origin/pnp/leaderboard-diagnosis` and as public GitHub pages pinned to `63656844dfd087268b52faf6233b45e794682a3d`. This is a targeted sample, not a contributor-wide minimum claim.

## Chosen pattern

Use odinfree's inline existential `Circuit` witness from [L_meta_53581.lean](https://github.com/open-goat/pequalnp-proofs/blob/63656844dfd087268b52faf6233b45e794682a3d/lean/PEqualNP/Outside/L_meta_53581.lean): a list of gates in topological order, integer wire indices, one output index, `simp [PEqualNP.MetaComplexity.Monotone2]` for shape, ordinary `decide` for size, and `decide +kernel` for the finite promise-input evaluation. It has no definitions, auxiliary datatypes, search tables, certificate atlas or generated truth table. The page says “6 lines (5 loc) · 511 Bytes”; [PR 59955](https://github.com/open-goat/pequalnp-proofs/pull/59955) says “Merged” from odinfree. Both pages read on 2026-11-28.

The next-best pattern is the same concrete gate list with a named `circ` definition and separate shape, size and evaluation lemmas. Split semantics further into one lemma per row only if the one finite kernel decision proves costly; this fallback is not benchmarked here. Zigler's general Boolean shape checker is useful if gate shapes become complex, but adds machinery unnecessary for a short known list.

## Named-leader comparison

| Author / source | Source size | Structure and tactics |
|---|---:|---|
| [odinfree 53581](https://github.com/open-goat/pequalnp-proofs/blob/63656844dfd087268b52faf6233b45e794682a3d/lean/PEqualNP/Outside/L_meta_53581.lean) | 511 bytes, 6 lines (page-confirmed) | Inline circuit; `simp` shape; `decide` size; `decide +kernel` semantics. |
| [Zigler 20638](https://github.com/open-goat/pequalnp-proofs/blob/63656844dfd087268b52faf6233b45e794682a3d/lean/PEqualNP/Outside/L_meta_20638.lean) | Page says 1.4 KB, 36 lines; exact 1,429 bytes UNVERIFIED as page-published, locally counted | Named circuit; `okOp`, `shapeB`, soundness lemma; separate fit/size/right lemmas; kernel semantics. |
| [foudress 22358](https://github.com/open-goat/pequalnp-proofs/blob/63656844dfd087268b52faf6233b45e794682a3d/lean/PEqualNP/Outside/L_meta_22358.lean) | 828 bytes, 12 lines (page-confirmed) | Inline circuit; hand split of membership via `rcases`, then `simp`; `decide` size; kernel semantics; declaration-local resource options. |

[Zigler PR 27662](https://github.com/open-goat/pequalnp-proofs/pull/27662) and [foudress PR 31481](https://github.com/open-goat/pequalnp-proofs/pull/31481) each say “Merged” and name the corresponding author. Pages read 2026-11-28. These are all bipartite representation upper bounds. Different gate counts mean file-size comparisons describe encoding overhead, not equal-task runtime comparisons.

Also inspected one/two-hot witnesses [odinfree 57367 / PR 61110](https://github.com/open-goat/pequalnp-proofs/pull/61110), [Zigler 57852 / PR 61280](https://github.com/open-goat/pequalnp-proofs/pull/61280), [foudress 57744 / PR 61102](https://github.com/open-goat/pequalnp-proofs/pull/61102); all pages say “Merged”. Their local source byte counts are 1,427 / 1,852 / 1,549 respectively, **UNVERIFIED as rendered-page exact figures**; these were recounted from pinned git blobs. They use the same explicit-gate pattern with separate helper lemmas. No RSS or timing was supplied by these pages, and none is inferred from bytes.

## Generator skeleton for a bipartite unit

```lean
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_ID : EXACT_POSTED_STATEMENT := by
  refine ⟨⟨GATE_LIST, OUTPUT⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]
```

Replace only the gap name, exact posted statement and independently synthesized witness data. Synthesis can exploit the promise domain: `Represents` requires exactly one lit left wire and one lit right wire, not arbitrary bit strings. The finite decision checks every such pair in Lean. External search must be followed by scalar evaluation and actual checker acceptance; its outputs are not trusted axioms.

Source SHA-256:

- 53581: `c6f6fd360ac85352b2837d7be6ffc007aab773484a5fab32bc3d3de425fbdac0`
- 20638: `c97eac9790da415e5f83264dc8ef3b7cc73a929dbbf06ba55fd9085a248851ec`
- 22358: `233d5cbec1064c68630f2203b32549c914afbac27a24c5aede8edd82df6cf165`

Hashes are locally computed, **UNVERIFIED as independently page-published figures**. No build was run by this research task.
