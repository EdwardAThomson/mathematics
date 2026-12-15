/-
König's theorem and the continuum: 𝔠 ≠ ℵ_ω.

Lean-coverage target 3 of `large-numbers/LEAN-COVERAGE-CHECKLIST.md`.
The project notes use, several times, that "c = ℵ_ω is impossible (König)"
(e.g. FINITE-ALEPH-QUOTIENT-INDUCTION, the ℵ_ω and ℵ_{ω+1} route notes).
This file proves it in Lean 4 + Mathlib, in ZFC-strength type theory with
only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

What is used from Mathlib:
* `Cardinal.lt_power_cof_ord` — König's theorem in the form κ < κ ^ cf(κ)
  for infinite κ (Mathlib proves it from `Cardinal.sum_lt_prod`);
* the cofinality and aleph API (`ord_aleph`, `cof_omega`, `cof_omega0`);
* `Cardinal.mk_real : #ℝ = 𝔠`.

The corollary cf(2^κ) > κ is reproved here from König (Mathlib also has it
as `Cardinal.lt_cof_ord_power`; we check ours against it below).
-/
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Analysis.Real.Cardinality

universe u

open Cardinal Ordinal Order

namespace KonigContinuum

/-- **König's theorem** (Mathlib): an infinite cardinal is strictly smaller
than itself raised to the power of its cofinality. -/
theorem konig {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) : c < c ^ c.ord.cof :=
  lt_power_cof_ord hc

/-- **König's corollary**: for infinite κ, the cofinality of 2^κ exceeds κ.
Proof: if cf(2^κ) ≤ κ then (2^κ)^cf(2^κ) ≤ (2^κ)^κ = 2^(κ·κ) = 2^κ,
contradicting `konig`. -/
theorem lt_cof_two_power {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    κ < ((2 : Cardinal.{u}) ^ κ).ord.cof := by
  by_contra h
  rw [not_lt] at h
  have hc : ℵ₀ ≤ (2 : Cardinal.{u}) ^ κ := hκ.trans (cantor κ).le
  have h1 := konig hc
  have h2 : ((2 : Cardinal.{u}) ^ κ) ^ ((2 : Cardinal.{u}) ^ κ).ord.cof
      ≤ ((2 : Cardinal.{u}) ^ κ) ^ κ :=
    power_le_power_left (power_ne_zero κ two_ne_zero) h
  have h3 : ((2 : Cardinal.{u}) ^ κ) ^ κ = (2 : Cardinal.{u}) ^ κ := by
    rw [← power_mul, mul_eq_self hκ]
  exact lt_irrefl _ (h1.trans_le (h2.trans h3.le))

/-- Our corollary agrees with Mathlib's own `lt_cof_ord_power`. -/
example {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : κ < ((2 : Cardinal.{u}) ^ κ).ord.cof :=
  lt_cof_ord_power hκ one_lt_two

/-- More generally, 2^κ is never a cardinal of cofinality ≤ κ. -/
theorem two_power_ne_of_cof_le {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hμ : μ.ord.cof ≤ κ) : (2 : Cardinal.{u}) ^ κ ≠ μ := by
  rintro rfl
  exact (lt_cof_two_power hκ).not_ge hμ

/-- **The continuum has uncountable cofinality**: ℵ₀ < cf(𝔠). -/
theorem aleph0_lt_cof_continuum : ℵ₀ < (𝔠 : Cardinal.{u}).ord.cof := by
  rw [← two_power_aleph0]
  exact lt_cof_two_power le_rfl

/-- The continuum is not any cardinal of countable cofinality. -/
theorem continuum_ne_of_cof_eq_aleph0 {μ : Cardinal.{u}} (hμ : μ.ord.cof = ℵ₀) :
    𝔠 ≠ μ := by
  rw [← two_power_aleph0]
  exact two_power_ne_of_cof_le le_rfl hμ.le

/-- cf(ℵ_ω) = ℵ₀. -/
theorem cof_aleph_omega : (ℵ_ ω : Cardinal.{u}).ord.cof = ℵ₀ := by
  rw [ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0]

/-- **Main theorem: 𝔠 ≠ ℵ_ω.** -/
theorem continuum_ne_aleph_omega : (𝔠 : Cardinal.{u}) ≠ ℵ_ ω :=
  continuum_ne_of_cof_eq_aleph0 cof_aleph_omega

/-- The same statement for the real line itself: |ℝ| ≠ ℵ_ω. -/
theorem mk_real_ne_aleph_omega : #ℝ ≠ ℵ_ ω := by
  rw [mk_real]
  exact continuum_ne_aleph_omega

/-- The general form: 𝔠 ≠ ℵ_o for every limit ordinal o of countable
cofinality (ℵ_ω, ℵ_{ω·2}, ℵ_{ω²}, ℵ_{ω_ω}, ...). -/
theorem continuum_ne_aleph_of_cof {o : Ordinal.{u}} (ho : IsSuccLimit o)
    (hcof : o.cof = ℵ₀) : (𝔠 : Cardinal.{u}) ≠ ℵ_ o := by
  apply continuum_ne_of_cof_eq_aleph0
  rw [ord_aleph, cof_omega ho, hcof]

/-- The fact used in the ℵ_ω / ℵ_{ω+1} route notes: ℵ_ω < ℵ_ω ^ ℵ₀, so
ℵ_ω ^ ℵ₀ ≥ ℵ_{ω+1}. -/
theorem aleph_omega_lt_power_aleph0 : (ℵ_ ω : Cardinal.{u}) < ℵ_ ω ^ ℵ₀ := by
  have h := konig (aleph0_le_aleph (ω : Ordinal.{u}))
  rwa [cof_aleph_omega] at h

theorem aleph_omega_succ_le_power_aleph0 :
    (ℵ_ (ω + 1) : Cardinal.{u}) ≤ ℵ_ ω ^ ℵ₀ := by
  rw [← succ_aleph]
  exact Order.succ_le_of_lt aleph_omega_lt_power_aleph0

end KonigContinuum
