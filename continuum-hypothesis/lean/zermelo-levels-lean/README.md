# Zermelo levels inside `V_{ω+ω}` (Lean target 10, stage 1)

Written 2026-12-15. Lean target 10 of
[LEAN-COVERAGE.md](../LEAN-COVERAGE.md) §5 is Theorems 1
and 2 of [ZERMELO-UNIVERSE-NAMING.md](../../proofs/ZERMELO-UNIVERSE-NAMING.md). This is
stage 1: the part both theorems start from. It is complete for its scope and
has no unproved hypotheses.

The file is
[`rayo-lean-boolos/RayoBoolos/ZermeloLevels.lean`](../../../large-numbers/rayo-lean-boolos/RayoBoolos/ZermeloLevels.lean)
(421 lines, 24 theorems and lemmas). It uses the `SF` syntax and `Sat`
semantics of `PureSetNumerals.lean` and the `Good` universes and finiteness
formula `finF` of `CHStar.lean`. Those two files import only Mathlib, so this
directory builds all three with Mathlib alone, without the Foundation
dependency of the rest of `rayo-lean-boolos`.

## What is proved

Sizes are symbol counts as in `PureSetNumerals.lean` (`SF.size`, the count of
`ch-naming/ch_formula.py`). `lev k` is Mathlib's `V_ (ω + k)`.

| Lean | Statement |
|---|---|
| `mem_vOmega_iff` | `x ∈ V_ω` iff `x` is finite and `x ⊆ V_ω`. |
| `sat_vOmegaF`, `size_vOmegaF` | The 387-symbol formula `∀x (x ∈ W ↔ Fin(x) ∧ x ⊆ W)` holds of `W` exactly when `W = V_ω`. |
| `sat_powF`, `size_powF` | The 79-symbol formula `∀x (x ∈ P ↔ x ⊆ Q)` says `P = 𝒫(Q)`. |
| `sat_levF`, `size_levF` | `levF k w` holds exactly when `x_w = V_{ω+k}`. Its size is `387 + 88k`. |
| `sat_rel`, `size_rel_le` | Bounding every quantifier of `φ` by `x_w` makes `φ` speak about the set `x_w`, at no more than 5 times the size. |
| `names_nameUp`, `size_nameUp_le` | If `φ` names `m` over `V_{ω+k}`, then `∃w (x_w = V_{ω+k} ∧ x₀ ∈ w ∧ φ relativised to w)` names `m` over the larger universe. Its size is at most `5·size φ + 88k + 404`. |
| `zermelo_levels` | **`Z(5n + 88k + 404) ≥ N₁^{V_{ω+k}}(n)`**: every number with a name of size `n` over `V_{ω+k}` has one of size at most `5n + 88k + 404` over `V_{ω+ω}`. |
| `zermelo_levels_univ` | The same over the whole universe of sets. |
| `names_zero`, `example` | Non-vacuity: `∀y ¬ y ∈ x₀` names 0, and lifts. |

All results hold in any `Good` family (transitive, closed under power set,
containing `ω`) that contains every `V_{ω+j}`. `V_{ω+ω}` (`good_Vωω`,
`lev_mem_Vωω`) and the whole universe are the two instances used.

"Names" means: for every `a` in the family, `φ` holds with `x₀ = a` (and every
other variable `∅`) exactly when `a` is the von Neumann natural `m`.

## How this relates to the note

- **§2 Fact 1** (`V_ω` and each `V_{ω+k}` are definable in `V_{ω+ω}`, the
  last by a formula of size `O(k)`) is now in Lean, with the constant: `387 + 88k`.
  The definition of `V_ω` is simpler than the note's. It does not use transitive
  closures: `V_ω` is the unique set whose members are exactly its finite
  subsets, and uniqueness is by `∈`-induction.
- **Theorem 1** says `Z(c + D·log₂(n+2)) > U(n)`, which is strict and covers
  all finite orders at once. Lean now has the non-strict comparison for each
  fixed level: `Z` is at least `N₁^{V_{ω+k}}` up to a linear change of
  argument. The note identifies `N₁^{V_{ω+k-1}}` with `k`-th order naming
  `A_k` only up to a linear change of `n` and calls that **[expected]**. That
  identification is not formalised here.

## What is not formalised

- **The Berry step** of Theorems 1 and 2. To beat a level strictly, `V_{ω+ω}`
  must say "the largest number named over `V_{ω+k}` by a formula of size
  `≤ n`" in one formula. That needs the satisfaction relation of
  `(V_{ω+k}, ∈)` as an element of `V_{ω+k+c}` (§2 Facts 2 and 3), with formulas
  coded as sets. Neither the coding nor the satisfaction relation exists in
  the repository yet. This is stage 2.
- **Finite type theory `L_ω`** and the function `U(n)` of Theorem 1.
- **Theorem 2** (iterated truth along a definable well-order).

## Build receipt and axiom audit

- Lean 4.32.2, Mathlib `905b95818eb32af7874a58b427f50c1711a5e96c`, the same
  pin as `rayo-lean-boolos`.
- `lake build` in this directory: 991 jobs, no errors, no warnings
  ([build.txt](build.txt)).
- [AuditZermeloLevels.out.txt](AuditZermeloLevels.out.txt): `#print axioms`
  for the main theorems, and a scan of all 62 constants in the namespace
  `RayoBoolos.ZermeloLevels`. Every one uses only `propext`,
  `Classical.choice` and `Quot.sound`; 0 non-standard. No `sorry`.

To rebuild: `lake build` here (never `lake update`), then
`lake env lean AuditZermeloLevels.lean`.
