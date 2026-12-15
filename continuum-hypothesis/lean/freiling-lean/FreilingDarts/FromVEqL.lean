/-
# Proposition 2 from `V = L`: the Freiling well-order is Gödel's `<_L`

`GoodWellOrder.lean` proves Proposition 2 of the Freiling darts note from the hypothesis that
the reals carry a good `Σ¹₂` well-order (`GoodSigma12WellOrder`). This file supplies that
well-order from `V = L`, using Gödel's `L` built in `constructible-lean`:

* the order is the canonical `<_L` of the reals (`Constructible.RealLt`), defined explicitly
  from the levels of `L` and least defining codes (no well-order picked by choice);
* from `VEqL.{0}` alone it is a strict, total well-order of `Dart = ℕ → Bool` whose proper
  initial segments are all countable (`Constructible.realLt_wellOrder_of_VEqL`, which uses
  Gödel's condensation for reals);
* so, from `V = L` alone, the relation `y <_L x` is a Sierpiński set and fair-coin darts thrown
  at it have iterated integrals `0` and `1` (`sierpinskiSet_realLt`, `realLt_integrals`).

**What is not proved here** is Addison's definability theorem: that this specific order is
`Σ¹₂` and *good* (the predecessors of `x` are, uniformly, the columns of one `Σ¹₂(x)` real).
It enters as the explicit named hypothesis `AddisonDefinability`, a statement about
`Constructible.RealLt` and nothing else; `goodSigma12WellOrder_of_VEqL` then assembles the
`GoodSigma12WellOrder` that Proposition 2 consumes, with the order, well-foundedness, totality
and irreflexivity/transitivity all coming from `V = L`.
-/
import FreilingDarts.GoodWellOrder
import Constructible.Reals

open Set MeasureTheory Cardinal

namespace FreilingDarts

open LO LO.FirstOrder Sigma12 Constructible

/-! ### What `V = L` gives with no definability -/

/-- From `V = L`: the relation `{(x, y) ∣ y <_L x}` is a Sierpiński set (countable vertical
sections, co-countable horizontal sections). -/
theorem sierpinskiSet_realLt (hV : VEqL.{0}) :
    SierpinskiSet {p : Dart × Dart | RealLt.{0} p.2 p.1} := by
  refine ⟨fun x => countable_realLt (isConstructible_realSet hV x), fun y => ?_⟩
  -- `¬ (y <_L x)` means `x ≤_L y`
  refine ((countable_realLt (isConstructible_realSet hV y)).insert y).mono fun x hx => ?_
  simp only [mem_setOf_eq] at hx
  by_cases hxy : x = y
  · exact Or.inl hxy
  · rcases realLt_total hV hxy with h | h
    · exact Or.inr h
    · exact (hx h).elim

/-- From `V = L`: darts at `<_L` itself. For any atomless probability measure on Cantor space,
`∫_x μ{y ∣ y <_L x} = 0` while `∫_y μ{x ∣ y <_L x} = 1`. -/
theorem realLt_integrals (hV : VEqL.{0}) (μ : Measure Dart) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    (∫⁻ x, μ {y | RealLt.{0} y x} ∂μ) = 0 ∧ (∫⁻ y, μ {x | RealLt.{0} y x} ∂μ) = 1 :=
  iterated_integrals_of_sierpinskiSet μ (sierpinskiSet_realLt hV)

/-- From `V = L`: `<_L` refutes Freiling's axiom on Cantor space directly, with
`f x = {y ∣ y ≤_L x}` (countable, and every pair is comparable). -/
theorem not_freilingAX_of_VEqL (hV : VEqL.{0}) : ¬ freilingAX Dart := fun hAX => by
  obtain ⟨x, y, h1, h2⟩ := hAX (fun x => insert x {y | RealLt.{0} y x})
    (fun x => (countable_realLt (isConstructible_realSet hV x)).insert x)
  simp only [mem_insert_iff, mem_setOf_eq, not_or] at h1 h2
  rcases realLt_total hV (Ne.symm h1.1) with h | h
  · exact h2.2 h
  · exact h1.2 h

/-! ### Addison's definability, as a named hypothesis -/

/-- **Addison's theorem for `<_L`** (Addison 1959; Moschovakis 5A.1), stated for this
formalisation's `<_L` and *not proved here*:

* `good`: one `Σ¹₂` formula `ψ(n, k, X)` such that every real `<_L`-below `x` is a column
  `{n ∣ ψ(n, k, x)}` for some `k`;
* `graph`: one `Σ¹₂` formula `θ(X, Y)` defining `x <_L y`.

Both are about `Constructible.RealLt` only; under `V = L` they are theorems of ZF, but their
proof needs coded syntax and absoluteness of the `L`-hierarchy for countable transitive models,
which `constructible-lean` does not yet have. -/
structure AddisonDefinability : Prop where
  good : ∃ ψ : SecondOrder.Semiformula ℒₒᵣ Empty Empty 1 2, IsSigma12 ψ ∧
    ∀ x y : Dart, RealLt.{0} y x → ∃ k : ℕ, ∀ n : ℕ, (y n = true ↔
      SecondOrder.Semiformula.EvalAux (Set.univ : Set (Set ℕ)) (Empty.elim : Empty → Set ℕ)
        Empty.elim ![{j | x j = true}] ![n, k] ψ)
  graph : ∃ θ : SecondOrder.Semiformula ℒₒᵣ Empty Empty 2 0, IsSigma12 θ ∧
    ∀ x y : Dart, RealLt.{0} x y ↔
      SecondOrder.Semiformula.EvalAux (Set.univ : Set (Set ℕ)) (Empty.elim : Empty → Set ℕ)
        Empty.elim ![{j | x j = true}, {j | y j = true}] ![] θ

/-- **The good `Σ¹₂` well-order from `V = L` and Addison.** The order is `<_L`; totality,
irreflexivity, transitivity and well-foundedness come from `V = L`; only the two definability
fields come from `AddisonDefinability`. -/
noncomputable def goodSigma12WellOrder_of_VEqL (hV : VEqL.{0}) (hA : AddisonDefinability) :
    GoodSigma12WellOrder (Empty.elim : Empty → Set ℕ) where
  lt := RealLt.{0}
  total := fun _ _ hxy => realLt_total hV hxy
  ψ := hA.good.choose
  isSigma12 := hA.good.choose_spec.1
  good := hA.good.choose_spec.2
  irrefl := realLt_irrefl
  trans := fun _ _ _ => realLt_trans
  wf := wellFounded_realLt
  θ := hA.graph.choose
  θ_isSigma12 := hA.graph.choose_spec.1
  defines := hA.graph.choose_spec.2

/-- **Proposition 2 from `V = L`** (plus Addison's definability of `<_L`): any two reals are
comparable under level-2 naming, `DA₂` fails, the naming relation has iterated integrals `0`
and `1` for fair coins, and CH holds. -/
theorem prop2_of_VEqL (hV : VEqL.{0}) (hA : AddisonDefinability) :
    (∀ x y, F2 Empty.elim y x ∨ F2 Empty.elim x y) ∧
    ¬ (∃ x y, ¬ F2 Empty.elim x y ∧ ¬ F2 Empty.elim y x) ∧
    ((∫⁻ x, coin {y | F2 Empty.elim x y} ∂coin) = 0 ∧ (∀ y, coin {x | F2 Empty.elim x y} = 1)) ∧
    FreilingDarts.CH :=
  prop2_lightface (goodSigma12WellOrder_of_VEqL hV hA)

/-- With `V = L` and Addison, the countability of initial segments that `GoodWellOrder` derives
from goodness agrees with the one proved directly from condensation. -/
theorem countable_lt_of_VEqL (hV : VEqL.{0}) (x : Dart) : {y | RealLt.{0} y x}.Countable :=
  countable_realLt (isConstructible_realSet hV x)

end FreilingDarts
