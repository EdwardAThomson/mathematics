# Laver interleaving in Lean (Lean target 8)

`LaverInterleave.lean`: 614 lines, 38 theorems, Lean 4.32.2 + Mathlib
905b958 (same pin as `konig-lean`). Formalises Lemma 1 of
[LAVER-COMPLEMENTATION.md](../../proofs/LAVER-COMPLEMENTATION.md). **No unproved
hypotheses.** Done 2026-12-15.

## Statements

| Note | Lean name | Content |
|---|---|---|
| coding | `b`, `F` | `b_n(x) = n + max(x(0..n))`, `F(x) = ⋃_j [b_{2j}(x), b_{2j+1}(x))` |
| almost-disjoint pattern | `inter_finite_of_pattern` | `a_{2j} < a_{2j+1} < c_{2j} < c_{2j+1} < a_{2j+2}` from an even K ⇒ `F(x) ∩ F(y)` finite |
| almost-covering pattern | `union_cofinite_of_pattern` | `c_{2j} < a_{2j+1}`, `a_{2j+2} < c_{2j+1}` ⇒ `F(x) ∪ F(y)` cofinite |
| **Lemma 1** | `exists_inter_finite`, `exists_union_cofinite` | every Laver tree has branches `x, y` with `F(x) ∩ F(y)` finite, and branches `x′, y′` with `F(x′) ∪ F(y′)` cofinite |
| **consequence** | `not_measured` | for a nonprincipal ultrafilter `U`, no Laver tree has all branches in `A_U = {x : F(x) ∈ U}`, nor all outside it |
| non-vacuity | `fullTree`, final `example` | applies to the full tree and Mathlib's `hyperfilter` |

A Laver tree (`LaverTree`) is a set of finite sequences closed under
initial segments, with a stem, in which every node extending the stem has
infinitely many immediate successors. A branch is an `x : ℕ → ℕ` all of
whose initial segments are in the tree. Rigidity is allowed and not used:
the two branches never need to share a value.

The construction follows the note. It chooses coordinates in the order
`x(2j), x(2j+1), y(2j), y(2j+1)` (or, for covering, `x(K), y(K)` and then
`x(2j+1), x(2j+2), y(2j+1), y(2j+2)`). Each value is taken from the
current node's successor set, more than one above everything chosen so
far, so `b_n = n + x(n)` from the even index K on (`b_X`, `stage`).

## Not formalised

Everything after Lemma 1 in the note: the `Δ¹₂(a)` definability of `A_U`,
Laver measurability, Laver forcing and Theorem 2.

## Receipt

`lake build` in this directory: 828 jobs (Mathlib from source, about 15
minutes on 4 cores; never `lake update`). `AuditLaver.out.txt`: the main
theorems use only `propext`, `Classical.choice`, `Quot.sound`;
whole-namespace audit, 101 constants, 0 non-standard.
