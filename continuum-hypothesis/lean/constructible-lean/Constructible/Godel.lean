/-
# Gödel's CH in `L`: the counting half, and the condensation gap

Gödel's proof that `V = L` implies CH has two halves:

1. **Counting.** `|L_{ω₁}| = ℵ₁`, so if every real is in `L_{ω₁}` then `2^ℵ₀ ≤ ℵ₁`.
2. **Condensation.** Every constructible subset of `ω` is already in `L_{ω₁}` (Löwenheim–Skolem
   hull of some `L_θ`, Mostowski collapse, and "the collapse of `L_θ` is some `L_β`").

This file proves half 1 and the implication from half 2 to CH, in Mathlib's `ZFSet.{u}`, and in
universe 0 for `ℝ` itself. Half 2 is the proposition `ConstructibleRealsCountableLevel`, proved in
`Hull.lean` (`constructibleRealsCountableLevel`), which also states the unconditional forms.

* `card_L_omega1` : `card (L ω₁) = ℵ₁`.
* `continuum_eq_aleph1_of_powerset_subset` : `𝒫 ω ⊆ L_{ω₁}` ⇒ `2^ℵ₀ = ℵ₁`.
* `continuum_eq_aleph1_of_condensation` : `V = L` and condensation-for-reals ⇒ `2^ℵ₀ = ℵ₁`.
* `mk_real_eq_aleph1_of_condensation` : the same for `#ℝ` (universe 0).
-/
import Constructible.Card
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Analysis.Real.Cardinality

universe u

open Cardinal

namespace Constructible

open ZFSet

/-- `ω₁` as an ordinal. -/
noncomputable abbrev omega1 : Ordinal.{u} := (aleph 1).ord

/-- `ω` as a `ZFSet`. -/
noncomputable abbrev omegaSet : ZFSet.{u} := Ordinal.omega0.toZFSet

theorem card_L_omega1 : card (L omega1.{u}) = ℵ₁ := by
  rw [card_L_of_omega0_le, card_ord]
  rw [← Ordinal.aleph0_le_card, card_ord]
  exact aleph0_le_aleph 1

theorem card_omegaSet : card omegaSet.{u} = ℵ₀ := by
  rw [Ordinal.card_toZFSet, Ordinal.card_omega0]

theorem card_powerset_omegaSet : card (powerset omegaSet.{u}) = 2 ^ ℵ₀ := by
  rw [card_powerset, card_omegaSet]

/-- Counting half of Gödel's argument: if every subset of `ω` lies in `L_{ω₁}`, then CH. -/
theorem continuum_eq_aleph1_of_powerset_subset
    (h : ∀ x ⊆ omegaSet.{u}, x ∈ L omega1.{u}) : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁ := by
  refine le_antisymm ?_ (by rw [← continuum]; exact aleph_one_le_continuum)
  rw [← card_powerset_omegaSet, ← card_L_omega1]
  exact card_mono fun x hx => h x (mem_powerset.1 hx)

/-- **Condensation for reals** (Gödel): every constructible subset of `ω` is in `L_{ω₁}`.
A theorem of ZF, proved in `Hull.lean` as `constructibleRealsCountableLevel`. -/
def ConstructibleRealsCountableLevel : Prop :=
  ∀ x ⊆ omegaSet.{u}, IsConstructible x → x ∈ L omega1.{u}

/-- `V = L` plus condensation for reals gives CH. -/
theorem continuum_eq_aleph1_of_condensation (hV : VEqL.{u})
    (hC : ConstructibleRealsCountableLevel.{u}) : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁ :=
  continuum_eq_aleph1_of_powerset_subset fun x hx => hC x hx (hV x)

/-- The same for the reals of Mathlib: `#ℝ = ℵ₁`. -/
theorem mk_real_eq_aleph1_of_condensation (hV : VEqL.{0})
    (hC : ConstructibleRealsCountableLevel.{0}) : #ℝ = ℵ₁ := by
  rw [mk_real, continuum, continuum_eq_aleph1_of_condensation hV hC]

end Constructible
