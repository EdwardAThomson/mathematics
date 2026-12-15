# Gödel's constructible universe in Lean: `V = L ⇒ CH`

Written and built 2026-12-12 by Claude (an AI model). Report and scoping:
[CONSTRUCTIBLE-LEAN.md](../reports/CONSTRUCTIBLE-LEAN.md).

Lean 4.32.2 + Mathlib `905b958` (the commit the other Lean projects here use), no other
dependency. 9 modules, 1,657 lines, 127 theorems and lemmas, no `sorry`. The last two
(`Order.lean`, `Reals.lean`, 2026-12-14) add Gödel's well-order `<_L` and its restriction to
the reals; `freiling-lean` uses them (as a path dependency) to get Freiling's Proposition 2
from `V = L` plus Addison's definability, the one named hypothesis left.

## Main theorems

| Theorem | Statement |
|---|---|
| `mem_Def` | `x ∈ Def X ↔ ∃ φ ps, ps ⊆ X ∧ x = {y ∈ X ∣ X ⊨ φ[y, ps]}` |
| `card_Def_le` | `card (Def X) ≤ max ℵ₀ (card X)` |
| `L_zero`, `L_add_one`, `L_of_isSuccPrelimit` | `L 0 = ∅`, `L (o+1) = Def (L o)`, `L λ = ⋃_{a<λ} L a` |
| `isTransitive_L`, `L_subset_L`, `L_subset_vonNeumann` | each `L o` is transitive, the levels increase, `L o ⊆ V_o` |
| `ordinal_mem_L_iff` | the ordinals in `L o` are exactly the ordinals `< o` |
| `card_L_of_omega0_le` | `card (L o) = o.card` for `ω ≤ o` |
| `card_L_omega1` | `card (L ω₁) = ℵ₁` |
| `continuum_eq_aleph1_of_powerset_subset` | `𝒫(ω) ⊆ L ω₁ ⇒ 2^ℵ₀ = ℵ₁` |
| `collapse_injOn`, `collapse_mem_collapse_iff`, `isOrdinal_collapse` | Mostowski collapse of an extensional `M` is an `∈`-isomorphism onto a transitive set, sending ordinals to ordinals |
| `sat_iff_of_iso`, `sat_sep_iff`, `sat_congr` | satisfaction is preserved by `∈`-isomorphisms; Tarski–Vaught; only free variables matter |
| `collapse_L` | for a good hull `M` and `β ∈ M`: `collapse M (L β) = L β̄` (condensation) |
| `isHull_hull`, `countable_hull` | every countable seed inside some `L Θ` has a countable good hull |
| **`constructibleRealsCountableLevel`** | every constructible `x ⊆ ω` is in `L ω₁` |
| **`continuum_eq_aleph1_of_VEqL`** | `VEqL.{u} → (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁` |
| **`mk_real_eq_aleph1_of_VEqL`** | `VEqL.{0} → #ℝ = ℵ₁` |
| `lev`, `mem_L_iff_lev_lt` | `lev x` = least `a` with `x ∈ L (a+1)`; `x ∈ L a ↔ x constructible ∧ lev x < a` |
| `ltAt`, `LtL` | Gödel's `<_L`: earlier level first, then least defining code (formula number, then parameters in shortlex `<_L`) |
| `wellFounded_ltAt`, `trichotomous_ltAt`, `ltAt_iff_LtL` | `ltAt a` well-orders `L a` and is `<_L` restricted to `L a` |
| **`wellFounded_LtL`**, **`LtL_trichotomous`**, `LtL_trans`, `LtL_irrefl` | `<_L` is a strict well-order of the constructible sets |
| `mem_L_of_LtL` | `x <_L y ⇒ x ∈ L (lev y + 1)` |
| `realSet`, `realSet_injective`, `RealLt` | a real `ℕ → Bool` as a subset of `ω`; `<_L` on reals |
| **`countable_realLt`** | for a constructible real `x`, `{y ∣ y <_L x}` is countable (via condensation: `lev x < ω₁`) |
| **`realLt_wellOrder_of_VEqL`** | `VEqL → <_L` is a well-founded, irreflexive, transitive, total order of `ℕ → Bool` with all proper initial segments countable |

`VEqL.{u} : Prop := ∀ x : ZFSet.{u}, ∃ o, x ∈ L o`. Lean neither proves nor refutes it; it
enters only as a hypothesis (see the report).

## Build receipt

```
cd large-numbers/constructible-lean
<lean-4.32.2>/bin/lake build        # plain build, no `lake update`, no cache
# Build completed successfully (1706 jobs).   (2026-12-14: rebuilt with Order + Reals; 1703 before)   (Mathlib import closure from source, about 40 min on 4 cores)
<lean-4.32.2>/bin/lake env <lean-4.32.2>/bin/lean AuditConstructible.lean
```

The toolchain came from the `lean-4.32.2-linux.tar.zst` release asset on
github.com/leanprover/lean4 (release.lean-lang.org and the Mathlib cache host were blocked).

Axiom audit ([AuditConstructible.lean](AuditConstructible.lean), output
[AuditConstructible.out.txt](AuditConstructible.out.txt)): `#print axioms` for the 15 main
theorems (24 since 2026-12-14), and a whole-library pass over every public constant of the 9
modules (272 constants, 210 before `Order`/`Reals`, including generated ones such as `Formula.rec`). Every one uses at most
`propext`, `Classical.choice`, `Quot.sound`; 0 non-standard axioms. The two Tarski–Vaught /
isomorphism lemmas use no choice.
