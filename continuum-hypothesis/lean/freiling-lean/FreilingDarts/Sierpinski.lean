/-
Freiling's axiom of symmetry and Sierpiński's theorem (ZFC, no measure theory).

FREILING-DARTS-AS-NAMING.md §1: "AX (Freiling 1986). For every `f : ℝ → [ℝ]^{≤ℵ₀}`
there are `x, y` with `y ∉ f(x)` and `x ∉ f(y)`. ZFC ⊢ AX ↔ ¬CH."

Here, for any type `α`:

* `freilingAX α`: for every `f : α → Set α` with countable values there are `x, y`
  with `y ∉ f x` and `x ∉ f y`.
* `freilingAX_iff`:   `freilingAX α ↔ ℵ₁ < #α`.
* `sierpinski_iff`:   `#α ≤ ℵ₁ ↔` the square `α × α` splits into a set with countable
  vertical sections and a set with countable horizontal sections (Sierpiński 1919).
* `freilingAX_real_iff_not_CH`: `freilingAX ℝ ↔ 𝔠 ≠ ℵ₁`, i.e. AX ↔ ¬CH.
* `sierpinski_real_iff_CH`: CH ↔ Sierpiński's decomposition of the plane.
-/
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Analysis.Real.Cardinality

open Cardinal Set

universe u

namespace FreilingDarts

/-- Freiling's axiom of symmetry `AX` on a type `α`: every assignment of a countable
set `f x` to each point `x` admits a pair `x, y` with `y ∉ f x` and `x ∉ f y`. -/
def freilingAX (α : Type u) : Prop :=
  ∀ f : α → Set α, (∀ x, (f x).Countable) → ∃ x y, y ∉ f x ∧ x ∉ f y

/-- Sierpiński's decomposition: a set `A ⊆ α × α` whose vertical sections are countable
and whose complement has countable horizontal sections. -/
def SierpinskiSet {α : Type u} (A : Set (α × α)) : Prop :=
  (∀ x, {y | (x, y) ∈ A}.Countable) ∧ (∀ y, {x | (x, y) ∉ A}.Countable)

/-- In `ω₁` every initial segment `Iic i` is countable. -/
theorem countable_Iic_omega1 (i : (ℵ₁ : Cardinal.{u}).ord.ToType) : (Iic i).Countable := by
  rw [← Iio_union_right]
  refine Countable.union ?_ (countable_singleton i)
  rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
  have h := mk_Iio_lt i (by simp)
  rwa [mk_ord_toType] at h

/-- **CH ⇒ ¬AX** (generalised): if `#α ≤ ℵ₁`, well-order `α` in type `≤ ω₁` and let
`f x` be the set of predecessors of `x` (and `x` itself). -/
theorem not_freilingAX_of_le_aleph_one {α : Type u} (h : #α ≤ ℵ₁) : ¬ freilingAX α := by
  intro hAX
  have h' : #α ≤ #((ℵ₁ : Cardinal.{u}).ord.ToType) := by rwa [mk_ord_toType]
  obtain ⟨g⟩ := (le_def _ _).1 h'
  obtain ⟨x, y, hy, hx⟩ := hAX (fun x => g ⁻¹' Iic (g x)) fun x =>
    (countable_Iic_omega1 (g x)).preimage g.injective
  rcases le_total (g x) (g y) with hxy | hxy
  · exact hx hxy
  · exact hy hxy

/-- **¬CH ⇒ AX** (generalised): if `ℵ₁ < #α`, pick `ℵ₁` points `S`; the union of their
`f`-sets has size `≤ ℵ₁`, so some `y` avoids it; `f y` is countable and `S` is not, so
some `x ∈ S` is not in `f y`. -/
theorem freilingAX_of_aleph_one_lt {α : Type u} (h : ℵ₁ < #α) : freilingAX α := by
  intro f hf
  obtain ⟨S, hS⟩ := le_mk_iff_exists_set.1 h.le
  have hU : #(⋃ x ∈ S, f x) ≤ ℵ₁ := by
    refine (mk_biUnion_le f S).trans ?_
    have hsup : (⨆ x : S, #(f x.1)) ≤ ℵ₀ :=
      ciSup_le' fun x => (le_aleph0_iff_set_countable).2 (hf x.1)
    calc #S * ⨆ x : S, #(f x.1) ≤ ℵ₁ * ℵ₀ := by
          rw [hS]; gcongr
      _ = ℵ₁ := by
          rw [mul_eq_max aleph0_lt_aleph_one.le le_rfl]
          exact max_eq_left aleph0_lt_aleph_one.le
  have hne : (⋃ x ∈ S, f x) ≠ Set.univ := by
    intro he
    rw [he, Cardinal.mk_univ] at hU
    exact absurd h (not_lt.2 hU)
  obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).1 hne
  have hSu : ¬ S.Countable := by
    rw [← le_aleph0_iff_set_countable, hS]; exact not_le.2 aleph0_lt_aleph_one
  have : ¬ S ⊆ f y := fun hsub => hSu ((hf y).mono hsub)
  obtain ⟨x, hxS, hxy⟩ := not_subset.1 this
  refine ⟨x, y, fun hyx => hy (mem_biUnion hxS hyx), hxy⟩

/-- **Freiling–Sierpiński**: `AX` holds on `α` iff `ℵ₁ < #α`. -/
theorem freilingAX_iff {α : Type u} : freilingAX α ↔ ℵ₁ < #α := by
  refine ⟨fun hAX => ?_, freilingAX_of_aleph_one_lt⟩
  by_contra hlt
  exact not_freilingAX_of_le_aleph_one (not_lt.1 hlt) hAX

/-- `¬AX` is the same as the existence of a Sierpiński set. -/
theorem not_freilingAX_iff_exists_sierpinskiSet {α : Type u} :
    ¬ freilingAX α ↔ ∃ A : Set (α × α), SierpinskiSet A := by
  constructor
  · intro hAX
    simp only [freilingAX, not_forall, not_exists, not_and, not_not, exists_prop] at hAX
    obtain ⟨f, hf, hxy⟩ := hAX
    refine ⟨{p | p.2 ∈ f p.1}, fun x => hf x, fun y => (hf y).mono fun x hx => ?_⟩
    simp only [mem_setOf_eq] at hx
    exact hxy x y hx
  · rintro ⟨A, hv, hh⟩ hAX
    obtain ⟨x, y, hy, hx⟩ := hAX (fun x => {y | (x, y) ∈ A} ∪ {y | (y, x) ∉ A})
      fun x => (hv x).union (hh x)
    simp only [mem_union, mem_setOf_eq, not_or, not_not] at hy hx
    exact hy.1 hx.2

/-- **Sierpiński (1919)**: `#α ≤ ℵ₁` iff `α × α` is the union of a set with countable
vertical sections and a set with countable horizontal sections. -/
theorem sierpinski_iff {α : Type u} :
    #α ≤ ℵ₁ ↔ ∃ A : Set (α × α), SierpinskiSet A := by
  rw [← not_freilingAX_iff_exists_sierpinskiSet, freilingAX_iff, not_lt]

/-- The continuum hypothesis, `𝔠 = ℵ₁`. -/
def CH : Prop := (𝔠 : Cardinal.{0}) = ℵ₁

theorem CH_iff_mk_real_le : CH ↔ #ℝ ≤ ℵ₁ := by
  rw [CH, mk_real]
  exact ⟨fun h => h.le, fun h => le_antisymm h aleph_one_le_continuum⟩

/-- **Freiling (1986), Sierpiński (1919)**: ZFC ⊢ AX ↔ ¬CH. -/
theorem freilingAX_real_iff_not_CH : freilingAX ℝ ↔ ¬ CH := by
  rw [freilingAX_iff, CH_iff_mk_real_le, not_le]

/-- **Sierpiński (1919)**: CH iff the plane splits into a set with countable vertical
sections and a set with countable horizontal sections. -/
theorem CH_iff_exists_sierpinskiSet : CH ↔ ∃ A : Set (ℝ × ℝ), SierpinskiSet A := by
  rw [CH_iff_mk_real_le, sierpinski_iff]

end FreilingDarts
