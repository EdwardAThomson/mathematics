/-
# Proposition 2 of the Freiling darts note, from a good `Σ¹₂` well-order

Paper source: `FREILING-DARTS-AS-NAMING.md` §3, Proposition 2 (`V = L`):

  For all `x ≠ y`, `x ∈ f₂(y)` or `y ∈ f₂(x)`. Hence `DA₂` fails. Moreover
  `∫_x ∫_y 1[y ∈ f₂(x)] = 0`, while `μ{x : y ∈ f₂(x)} = 1` for every `y`.

Neither Mathlib nor Foundation has `L`, so `V = L` cannot be assumed directly. The paper proof
uses exactly one consequence of `V = L` (Addison; Moschovakis 5A): **the reals carry a good
`Σ¹₂` well-order**, i.e. a well-order `<` whose graph is `Σ¹₂` and such that the reals below
`x` are, uniformly in `x`, the columns of a real that is `Σ¹₂`-definable from `x`. Here that
consequence is a hypothesis (`GoodSigma12WellOrder`), and Proposition 2 is a theorem about it.
Relativised to a real parameter `a` (`V = L[a]`, a good `Σ¹₂(a)` well-order), the same proofs
give the boldface version: the parameter type `Ξ` and its interpretation `F` are arbitrary.

What Proposition 2 actually uses is less: totality and goodness (`GoodSigma12Order`). The
well-foundedness and the `Σ¹₂` graph are recorded in `GoodSigma12WellOrder` for fidelity to
the classical notion, and are not used.

## Level-2 names

`Σ¹₂` is taken in negation normal form, as Foundation's formulas are: `IsPi11` = no existential
set quantifier, `IsSigma12` = universal set quantifiers only in front of `Π¹₁` subformulas.
This class contains the normal form `∃X ψ`, `ψ ∈ Π¹₁` (`isSigma12_exs₂`), and in the standard
model with full set quantifiers every formula in it is equivalent to that normal form (by
countable choice, `∀n ∃X ↦ ∃X ∀n`); that equivalence is classical and not formalised, and
nothing here needs it.

A level-2 name is such a formula `φ(n, c₁, …, c_m, X)` together with the numbers `c₁, …, c_m`
("number constants allowed, so the name is a finite string", note §1). There are countably
many names, so each real names only countably many reals.
-/
import FreilingDarts.SigmaOneOne

open Set MeasureTheory Cardinal

namespace FreilingDarts

open LO LO.FirstOrder

namespace Sigma12

variable {L : Language} {Ξ ξ : Type*}

/-- `Π¹₁` in negation normal form: no existential set quantifier. -/
def IsPi11 : {N n : ℕ} → SecondOrder.Semiformula L Ξ ξ N n → Prop
  | _, _, .rel _ _ => True
  | _, _, .nrel _ _ => True
  | _, _, .bvar _ _ => True
  | _, _, .nbvar _ _ => True
  | _, _, .fvar _ _ => True
  | _, _, .nfvar _ _ => True
  | _, _, .verum => True
  | _, _, .falsum => True
  | _, _, .and φ ψ => IsPi11 φ ∧ IsPi11 ψ
  | _, _, .or φ ψ => IsPi11 φ ∧ IsPi11 ψ
  | _, _, .all₁ φ => IsPi11 φ
  | _, _, .exs₁ φ => IsPi11 φ
  | _, _, .all₂ φ => IsPi11 φ
  | _, _, .exs₂ _ => False

/-- `Σ¹₂` in negation normal form: built from atoms by `∧, ∨, ∀n, ∃n, ∃X`, and `∀X ψ` with
`ψ` in `Π¹₁`. -/
def IsSigma12 : {N n : ℕ} → SecondOrder.Semiformula L Ξ ξ N n → Prop
  | _, _, .rel _ _ => True
  | _, _, .nrel _ _ => True
  | _, _, .bvar _ _ => True
  | _, _, .nbvar _ _ => True
  | _, _, .fvar _ _ => True
  | _, _, .nfvar _ _ => True
  | _, _, .verum => True
  | _, _, .falsum => True
  | _, _, .and φ ψ => IsSigma12 φ ∧ IsSigma12 ψ
  | _, _, .or φ ψ => IsSigma12 φ ∧ IsSigma12 ψ
  | _, _, .all₁ φ => IsSigma12 φ
  | _, _, .exs₁ φ => IsSigma12 φ
  | _, _, .all₂ φ => IsPi11 φ
  | _, _, .exs₂ φ => IsSigma12 φ

/-- Every `Π¹₁` formula is `Σ¹₂`. -/
theorem IsPi11.isSigma12 {N n : ℕ} {φ : SecondOrder.Semiformula L Ξ ξ N n} (h : IsPi11 φ) :
    IsSigma12 φ := by
  induction φ with
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | or φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | all₁ φ ih => exact ih h
  | exs₁ φ ih => exact ih h
  | all₂ φ _ => exact h
  | exs₂ φ _ => exact h.elim
  | _ => trivial

/-- Every `Σ¹₁` formula is `Σ¹₂`. -/
theorem _root_.FreilingDarts.Sigma11.IsSigma11.isSigma12 {N n : ℕ}
    {φ : SecondOrder.Semiformula L Ξ ξ N n} (h : Sigma11.IsSigma11 φ) : IsSigma12 φ := by
  induction φ with
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | or φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | all₁ φ ih => exact ih h
  | exs₁ φ ih => exact ih h
  | all₂ φ _ => exact h.elim
  | exs₂ φ ih => exact ih h
  | _ => trivial

/-- The normal form `∃X ψ`, `ψ` in `Π¹₁`, is `Σ¹₂`. -/
theorem isSigma12_exs₂ {N n : ℕ} {ψ : SecondOrder.Semiformula L Ξ ξ (N + 1) n}
    (h : IsPi11 ψ) : IsSigma12 (SecondOrder.Semiformula.exs₂ ψ) :=
  h.isSigma12

/-- The negation of a `Σ¹₁` formula is `Π¹₁`. -/
theorem _root_.FreilingDarts.Sigma11.IsSigma11.neg_isPi11 {N n : ℕ}
    {φ : SecondOrder.Semiformula L Ξ ξ N n} (h : Sigma11.IsSigma11 φ) : IsPi11 (∼φ) := by
  induction φ with
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | or φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | all₁ φ ih => exact ih h
  | exs₁ φ ih => exact ih h
  | all₂ φ _ => exact h.elim
  | exs₂ φ ih => exact ih h
  | _ => trivial

end Sigma12

open Sigma12

/-! ### Level-2 names -/

section Names

variable {Ξ : Type*}

/-- A **level-2 name** over parameter variables `Ξ`: a `Σ¹₂` formula `φ(n, c₁, …, c_m, X)` of
second-order arithmetic (bound number variables: `n`, then the `m` constants; one bound set
variable `X`, the real named from), together with the numbers `c₁, …, c_m`. -/
abbrev Level2Name (Ξ : Type*) :=
  Σ m : ℕ, {φ : SecondOrder.Semiformula ℒₒᵣ Ξ Empty 1 (m + 1) // IsSigma12 φ} × (Fin m → ℕ)

instance [Countable Ξ] : Countable (Level2Name Ξ) := inferInstance

open scoped Classical in
/-- `{x | φ(n, c, x)}` for a level-2 name `⟨m, φ, c⟩`, in the standard model of arithmetic
with full second-order semantics, the parameter variables read by `F`. -/
def level2Set (F : Ξ → Set ℕ) (η : Level2Name Ξ) (n : ℕ) : Set Dart :=
  {x | SecondOrder.Semiformula.EvalAux (Set.univ : Set (Set ℕ)) F Empty.elim
    ![{k | x k = true}] (Matrix.vecCons n η.2.2) η.2.1.1}

/-- `y ∈ f₂(x)`: the real `y` is level-2 nameable from `x` (with parameters `F`). -/
def F2 (F : Ξ → Set ℕ) (x y : Dart) : Prop := Named (level2Set F) x y

/-- `f₂(x)` is countable. -/
theorem countable_F2 [Countable Ξ] (F : Ξ → Set ℕ) (x : Dart) : {y | F2 F x y}.Countable :=
  countable_named _ x

/-- Every real is level-2 nameable from itself (the name `n ∈ X`), so `f₂` is not vacuous. -/
theorem F2_self (F : Ξ → Set ℕ) (x : Dart) : F2 F x x := by
  refine ⟨⟨0, ⟨.bvar 0 (Semiterm.bvar 0), trivial⟩, Fin.elim0⟩, fun n => ?_⟩
  simp [level2Set, SecondOrder.Semiformula.EvalAux]

end Names

/-! ### Good `Σ¹₂` orders -/

section Good

variable {Ξ : Type*}

/-- The data of Proposition 2: a strict order `lt` on the reals that is **total** and
**good**: there is one `Σ¹₂` formula `ψ(n, k, X)` such that every real below `x` is a column
`{n | ψ(n, k, x)}` of the real coded by `ψ(·, ·, x)`. (Classically "good" asks for `Δ¹₂`;
only the `Σ¹₂` half is needed, so the hypothesis is weaker.) -/
structure GoodSigma12Order (F : Ξ → Set ℕ) where
  /-- `lt y x`: `y` comes before `x`. -/
  lt : Dart → Dart → Prop
  total : ∀ x y, x ≠ y → lt x y ∨ lt y x
  /-- The uniform name of the predecessors. -/
  ψ : SecondOrder.Semiformula ℒₒᵣ Ξ Empty 1 2
  isSigma12 : IsSigma12 ψ
  good : ∀ x y, lt y x → ∃ k : ℕ, ∀ n : ℕ, (y n = true ↔
    SecondOrder.Semiformula.EvalAux (Set.univ : Set (Set ℕ)) F Empty.elim
      ![{j | x j = true}] ![n, k] ψ)

/-- A **good `Σ¹₂` well-order of the reals** (the consequence of `V = L`, or of `V = L[a]` with
`F` reading the parameter `a`, used by the note): a good `Σ¹₂` order that is moreover a strict
well-order whose graph is defined by a `Σ¹₂` formula `θ(X, Y)`. The extra fields are not
used by Proposition 2. -/
structure GoodSigma12WellOrder (F : Ξ → Set ℕ) extends GoodSigma12Order F where
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ x y z, lt x y → lt y z → lt x z
  wf : WellFounded lt
  θ : SecondOrder.Semiformula ℒₒᵣ Ξ Empty 2 0
  θ_isSigma12 : IsSigma12 θ
  defines : ∀ x y, lt x y ↔ SecondOrder.Semiformula.EvalAux (Set.univ : Set (Set ℕ)) F
    Empty.elim ![{j | x j = true}, {j | y j = true}] ![] θ

namespace GoodSigma12Order

variable {F : Ξ → Set ℕ} (W : GoodSigma12Order F)
include W

/-- **Goodness gives names**: `y < x ⇒ y ∈ f₂(x)`, by the name "the `k`-th predecessor of
`x`", i.e. `ψ` with the one number constant `k`. -/
theorem F2_of_lt {x y : Dart} (h : W.lt y x) : F2 F x y := by
  obtain ⟨k, hk⟩ := W.good x y h
  exact ⟨⟨1, ⟨W.ψ, W.isSigma12⟩, ![k]⟩, fun n => by
    rw [hk n]; rfl⟩

/-- Initial segments are countable (so a good well-order has type at most `ω₁`). -/
theorem countable_lt [Countable Ξ] (x : Dart) : {y | W.lt y x}.Countable :=
  (countable_F2 F x).mono fun _ hy => W.F2_of_lt hy

/-- **Proposition 2, first clause.** For all `x ≠ y`: `x ∈ f₂(y)` or `y ∈ f₂(x)`. (For
`x = y` both hold, `F2_self`.) -/
theorem prop2 (x y : Dart) : F2 F y x ∨ F2 F x y := by
  by_cases hxy : x = y
  · subst hxy; exact Or.inl (F2_self F x)
  · rcases W.total x y hxy with h | h
    · exact Or.inl (W.F2_of_lt h)
    · exact Or.inr (W.F2_of_lt h)

/-- **`DA₂` fails**: no pair of reals has each one level-2 unnameable from the other. -/
theorem not_DA2 : ¬ ∃ x y, ¬ F2 F x y ∧ ¬ F2 F y x := by
  rintro ⟨x, y, h1, h2⟩
  rcases W.prop2 x y with h | h
  · exact h2 h
  · exact h1 h

/-- The non-namers of `y` come before `y`: `y ∉ f₂(x) ⇒ x < y`. -/
theorem lt_of_not_F2 {x y : Dart} (h : ¬ F2 F x y) : W.lt x y := by
  have hxy : x ≠ y := by rintro rfl; exact h (F2_self F x)
  rcases W.total x y hxy with h' | h'
  · exact h'
  · exact (h (W.F2_of_lt h')).elim

/-- **Every real is level-2 nameable from all but countably many reals.** -/
theorem countable_not_F2 [Countable Ξ] (y : Dart) : {x | ¬ F2 F x y}.Countable :=
  (W.countable_lt y).mono fun _ hx => W.lt_of_not_F2 hx

/-- The naming relation `R₂ = {(x, y) | y ∈ f₂(x)}` is a Sierpiński set: countable vertical
sections, co-countable horizontal sections. -/
theorem sierpinskiSet_F2 [Countable Ξ] : SierpinskiSet {p : Dart × Dart | F2 F p.1 p.2} :=
  ⟨countable_F2 F, W.countable_not_F2⟩

/-- **Proposition 2, measure clause**, for any atomless probability measure `μ` on Cantor
space (e.g. fair coins, `coin`): `∫_x ∫_y 1[y ∈ f₂(x)] = 0`, while
`μ{x : y ∈ f₂(x)} = 1` for every `y`, so the other iterated integral is `1`. -/
theorem prop2_integrals [Countable Ξ] (μ : Measure Dart) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    (∫⁻ x, μ {y | F2 F x y} ∂μ) = 0 ∧ (∀ y, μ {x | F2 F x y} = 1) ∧
      (∫⁻ y, μ {x | F2 F x y} ∂μ) = 1 := by
  obtain ⟨h0, h1⟩ := iterated_integrals_of_sierpinskiSet (A := {p : Dart × Dart | F2 F p.1 p.2}) μ
    W.sierpinskiSet_F2
  refine ⟨h0, fun y => ?_, h1⟩
  have hn : μ {x | F2 F x y}ᶜ = 0 := by
    simpa [compl_setOf] using (W.countable_not_F2 y).measure_zero μ
  rw [← measure_univ (μ := μ)]
  exact measure_congr (ae_eq_univ.2 hn)

/-- `f₂` is a counterexample to Freiling's axiom on Cantor space. -/
theorem not_freilingAX [Countable Ξ] : ¬ freilingAX Dart := fun hAX => by
  obtain ⟨x, y, h1, h2⟩ := hAX (fun x => {y | F2 F x y}) (countable_F2 F)
  exact W.not_DA2 ⟨x, y, h1, h2⟩

/-- **A good `Σ¹₂` order implies CH** (via Sierpiński: `¬AX ⇒ 𝔠 ≤ ℵ₁`). -/
theorem continuumHypothesis [Countable Ξ] : FreilingDarts.CH := by
  have hle : #Dart ≤ ℵ₁ := by
    by_contra h
    exact W.not_freilingAX (freilingAX_iff.2 (not_le.1 h))
  have hD : #Dart = 𝔠 := by simp [Dart, Cardinal.mk_pi]
  unfold FreilingDarts.CH
  rw [← hD]
  exact le_antisymm hle (hD ▸ aleph_one_le_continuum)

end GoodSigma12Order

/-! ### The two readings -/

/-- **Proposition 2 (lightface, `V = L` form).** If the reals carry a good `Σ¹₂` well-order,
then any two reals are comparable under level-2 naming, `DA₂` fails, the naming relation has
iterated integrals `0` and `1` for fair coins, and CH holds. -/
theorem prop2_lightface (W : GoodSigma12WellOrder (Empty.elim : Empty → Set ℕ)) :
    (∀ x y, F2 Empty.elim y x ∨ F2 Empty.elim x y) ∧
    ¬ (∃ x y, ¬ F2 Empty.elim x y ∧ ¬ F2 Empty.elim y x) ∧
    ((∫⁻ x, coin {y | F2 Empty.elim x y} ∂coin) = 0 ∧ (∀ y, coin {x | F2 Empty.elim x y} = 1)) ∧
    FreilingDarts.CH :=
  ⟨W.prop2, W.not_DA2, ⟨(W.prop2_integrals coin).1, (W.prop2_integrals coin).2.1⟩, W.continuumHypothesis⟩

/-- **Proposition 2 relativised (`V = L[a]` form)**, the converse half of Theorem 8: from a
good `Σ¹₂(a)` well-order, level-2 naming in the parameter `a` defeats the darts. -/
theorem prop2_boldface (a : Dart) (W : GoodSigma12WellOrder (fun _ : Unit => {k | a k = true})) :
    (∀ x y, F2 (fun _ : Unit => {k | a k = true}) y x ∨ F2 (fun _ : Unit => {k | a k = true}) x y) ∧
    ¬ (∃ x y, ¬ F2 (fun _ : Unit => {k | a k = true}) x y ∧
      ¬ F2 (fun _ : Unit => {k | a k = true}) y x) ∧
    FreilingDarts.CH :=
  ⟨W.prop2, W.not_DA2, W.continuumHypothesis⟩

end Good

end FreilingDarts
