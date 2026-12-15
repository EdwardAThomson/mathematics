# The chain-name counterexample to Conjecture 5.2 in Lean

Lean target 9 of [LEAN-COVERAGE.md](../LEAN-COVERAGE.md) §5,
done 2026-12-15. File:
[reviews/lean/RigidChainName.lean](../core-lean/RigidChainName.lean)
(377 lines, 15 theorems, core Lean 4.32.2, no Mathlib), a third library in
the `reviews/lean` Lake project. Source note:
[RIGID-GLOBAL-NAMES.md](../../proofs/RIGID-GLOBAL-NAMES.md) §2.1.

## Setting

Blocks are indexed by ℕ. Block j takes values in any type `X j` with two bits
α_j, β_j and a null value where both are 0 (`Blocks`). The chain sum
`chain ζ lo n` is the xor of α(ζ_j)β(ζ_{j+1}) over lo ≤ j < lo + n, so the
note's Q_k(ζ) is `chain ζ σ (k−1−σ)` (`Blocks.Q`).

## What is proved

| Note | Lean name | Content |
|---|---|---|
| Prop 2.1(a), global | `chain_flip` | switching block j from null to a (1,0) value, with β(ζ_{j+1}) = 1, flips every chain sum whose range contains j |
| Prop 2.1(b), structured | `second_difference`, `not_constant` | splitting the blocks at a, the second difference of the chain sum is (α z_a ⊕ α z′_a)(β u_{a+1} ⊕ β u′_{a+1}); with full projection the name is not constant on two consecutive groups |
| Prop 2.1(c), stage-rigid | `chain_split`, `tail_equiv_iff` | Q_k(c⌢h) = Q_{K′}(c) ⊕ α(c_{K′−1})β(h_{K′}) ⊕ R(h); two heads agree for every tail iff they agree on Q_{K′} and on α at block K′−1 |
| Prop 2.2, cost 0 | `chain_const_on_tree`, `chain_stable` | on the tree "after a null stem block, a non-null block is followed by a null one", every chain sum is fixed by the stem and stops changing past it |
| Prop 2.2, full projection | `tree_full_projection` | above any node of length L, every block j ≥ L + 1 takes every value on some branch |
| non-vacuity | `fourBlocks`, `fourBlocks_beta_one` | X_j = Fin 4 with (α, β) = (0,0), (1,0), (0,1), (1,1), as in §0 |

## What is not formalised

The weights w, the summable ideal, positive sets, names as continuous
functions coded in L, the key lemma KL, and Theorems A, B, D of
KEY-LEMMA-ALL-NAMES.md. The Lean file proves the finite combinatorics that
Props 2.1 and 2.2 rest on. The step from those facts to "KL holds with cost
0" and "none of the defences A, B, D applies" (Corollary 2.3) is still the
paper's. Here R_k ⊆ {ℓ = k} and f(ζ) = ⋃{R_k : Q_k(ζ) = 1}, so a name that
is constant on [q] makes A₀ ∖ f(y) or A₀ ∩ f(y) the same set for every
branch.

## Receipt

[2026-12-15-rigid-chain/](../receipts/2026-12-15-rigid-chain/):
clean `lake build` of `reviews/lean` (7 jobs, three libraries, exit 0);
`#print axioms` for the eight main theorems; whole-namespace audit of 57
constants, only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no
new axioms. This complements `rigid-global-names/rigid_names_check.py`.
