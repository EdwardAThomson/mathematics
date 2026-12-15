/-
# The darts win at level 2 when `Σ¹₂` sets are measurable (`MDA₂`)

Paper source: `FREILING-DARTS-AS-NAMING.md` §4, Corollary after Theorem 3: "The measure form
`MDA₂` follows from `Σ¹₂` Lebesgue measurability by the argument of Proposition 1."

This is the other side of `GoodWellOrder.lean`. There, a good `Σ¹₂` well-order of the reals
(true in `L`) makes the darts lose at level 2. Here, the hypothesis that every `Σ¹₂` set of
reals is measurable (true, for instance, under large cardinals) makes them win: almost every
pair of reals is mutually level-2 unnameable. The two hypotheses are proved incompatible
(`not_sigma12Measurable_of_good`): a good `Σ¹₂` order yields a `Σ¹₂` set of reals that is not
measurable for fair coins.

The proof is Proposition 1's. `mda1` used analyticity of the name sets only to get their
null-measurability (Lusin); `mda_of_nullMeasurable` takes null-measurability as the
assumption instead, and the `Σ¹₂` hypothesis supplies it.
-/
import FreilingDarts.GoodWellOrder

open Set MeasureTheory

namespace FreilingDarts

open LO LO.FirstOrder Sigma12

section General

variable {ι : Type*}

/-- The naming relation is `μ ⊗ ν`-null-measurable when every name set is `μ`-null-measurable
(finite `μ, ν`). This is `nullMeasurableSet_named` with Lusin's theorem replaced by its
conclusion. -/
theorem nullMeasurableSet_named_of_nullMeasurable [Countable ι] {φ : ι → ℕ → Set Dart}
    (μ ν : Measure Dart) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hφ : ∀ e n, NullMeasurableSet (φ e n) μ) :
    NullMeasurableSet {p : Dart × Dart | Named φ p.1 p.2} (μ.prod ν) := by
  have hA : ∀ e n, NullMeasurableSet (Prod.fst ⁻¹' φ e n) (μ.prod ν) := fun e n =>
    (hφ e n).preimage Measure.quasiMeasurePreserving_fst
  have hB : ∀ n, MeasurableSet {p : Dart × Dart | p.2 n = true} := fun n => by
    have hm : Measurable fun p : Dart × Dart => p.2 n :=
      (measurable_pi_apply n).comp measurable_snd
    exact hm (measurableSet_singleton true)
  have hiff : ∀ e n, NullMeasurableSet {p : Dart × Dart | (p.2 n = true ↔ p.1 ∈ φ e n)}
      (μ.prod ν) := by
    intro e n
    have : {p : Dart × Dart | (p.2 n = true ↔ p.1 ∈ φ e n)} =
        ({p : Dart × Dart | p.2 n = true} ∩ Prod.fst ⁻¹' φ e n) ∪
          ({p : Dart × Dart | p.2 n = true}ᶜ ∩ (Prod.fst ⁻¹' φ e n)ᶜ) := by
      ext p
      simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff, mem_preimage]
      tauto
    rw [this]
    exact ((hB n).nullMeasurableSet.inter (hA e n)).union
      ((hB n).nullMeasurableSet.compl.inter (hA e n).compl)
  have : {p : Dart × Dart | Named φ p.1 p.2} =
      ⋃ e, ⋂ n, {p : Dart × Dart | (p.2 n = true ↔ p.1 ∈ φ e n)} := by
    ext p; simp [Named]
  rw [this]
  exact NullMeasurableSet.iUnion fun e => NullMeasurableSet.iInter fun n => hiff e n

/-- **Proposition 1's argument for measurable names.** For any countable naming family whose
sets are null-measurable for both finite atomless measures `μ, ν`, `μ ⊗ ν`-almost every pair
of darts has neither named from the other. -/
theorem mda_of_nullMeasurable [Countable ι] {φ : ι → ℕ → Set Dart}
    (μ ν : Measure Dart) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ]
    [NullSingletonClass ν] (hμ : ∀ e n, NullMeasurableSet (φ e n) μ)
    (hν : ∀ e n, NullMeasurableSet (φ e n) ν) :
    ∀ᵐ p ∂(μ.prod ν), ¬ Named φ p.1 p.2 ∧ ¬ Named φ p.2 p.1 := by
  have h1 : μ.prod ν {p | Named φ p.1 p.2} = 0 :=
    prod_null_of_countable_sections μ ν (nullMeasurableSet_named_of_nullMeasurable μ ν hμ)
      fun x => countable_named φ x
  have hswap : NullMeasurableSet {p : Dart × Dart | Named φ p.2 p.1} (μ.prod ν) :=
    (nullMeasurableSet_named_of_nullMeasurable ν μ hν).preimage
      (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving
  have h2 : μ.prod ν {p | Named φ p.2 p.1} = 0 :=
    prod_null_of_countable_hsections μ ν hswap fun y => countable_named φ y
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) (measure_union_null h1 h2)
  simp only [mem_setOf_eq, not_and_or, not_not, mem_union] at hp ⊢
  exact hp

end General

section Level2

variable {Ξ : Type*}

open scoped Classical in
/-- **`Σ¹₂` measurability** for `μ` (with parameters read by `F`): every set of reals
`{x | φ(e, x)}` defined by a `Σ¹₂` formula, for any values `e` of its number variables, is
`μ`-null-measurable. -/
def Sigma12Measurable (μ : Measure Dart) (F : Ξ → Set ℕ) : Prop :=
  ∀ (m : ℕ) (φ : SecondOrder.Semiformula ℒₒᵣ Ξ Empty 1 m), IsSigma12 φ → ∀ e : Fin m → ℕ,
    NullMeasurableSet {x : Dart | SecondOrder.Semiformula.EvalAux (Set.univ : Set (Set ℕ)) F
      Empty.elim ![{k | x k = true}] e φ} μ

/-- Under `Σ¹₂` measurability every level-2 name set is measurable. -/
theorem Sigma12Measurable.level2Set {μ : Measure Dart} {F : Ξ → Set ℕ}
    (h : Sigma12Measurable μ F) (η : Level2Name Ξ) (n : ℕ) :
    NullMeasurableSet (level2Set F η n) μ :=
  h _ η.2.1.1 η.2.1.2 _

/-- **`MDA₂` from `Σ¹₂` measurability.** If every `Σ¹₂` set of reals is measurable for both
finite atomless `μ, ν`, then `μ ⊗ ν`-almost every pair of reals has neither level-2 nameable
from the other. -/
theorem mda2 [Countable Ξ] (F : Ξ → Set ℕ) (μ ν : Measure Dart) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ : Sigma12Measurable μ F) (hν : Sigma12Measurable ν F) :
    ∀ᵐ p ∂(μ.prod ν), ¬ F2 F p.1 p.2 ∧ ¬ F2 F p.2 p.1 :=
  mda_of_nullMeasurable μ ν hμ.level2Set hν.level2Set

/-- **`MDA₂` for fair coins** (Lebesgue measure on Cantor space). -/
theorem mda2_coin [Countable Ξ] (F : Ξ → Set ℕ) (h : Sigma12Measurable coin F) :
    ∀ᵐ p ∂(coin.prod coin), ¬ F2 F p.1 p.2 ∧ ¬ F2 F p.2 p.1 :=
  mda2 F coin coin h h

/-- **`DA₂` from `Σ¹₂` measurability**: some pair of reals is mutually level-2 unnameable. -/
theorem da2 [Countable Ξ] (F : Ξ → Set ℕ) (h : Sigma12Measurable coin F) :
    ∃ x y, ¬ F2 F x y ∧ ¬ F2 F y x := by
  haveI : (ae (coin.prod coin)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  obtain ⟨p, hp⟩ := (mda2_coin F h).exists
  exact ⟨p.1, p.2, hp⟩

/-- **The two level-2 hypotheses are incompatible.** A good `Σ¹₂` order (true in `L`) gives a
`Σ¹₂` set of reals that is not measurable for fair coins: otherwise `DA₂` would both hold
(`da2`) and fail (`GoodSigma12Order.not_DA2`). -/
theorem not_sigma12Measurable_of_good [Countable Ξ] {F : Ξ → Set ℕ}
    (W : GoodSigma12Order F) : ¬ Sigma12Measurable coin F := fun h =>
  W.not_DA2 (da2 F h)

/-- **Level 2, both sides, lightface.** Lightface `Σ¹₂` measurability gives `MDA₂` for fair
coins; a good lightface `Σ¹₂` well-order (the `V = L` case) refutes it. -/
theorem level2_dichotomy_lightface :
    (Sigma12Measurable coin (Empty.elim : Empty → Set ℕ) →
      ∀ᵐ p ∂(coin.prod coin), ¬ F2 Empty.elim p.1 p.2 ∧ ¬ F2 Empty.elim p.2 p.1) ∧
    (GoodSigma12WellOrder (Empty.elim : Empty → Set ℕ) →
      ¬ Sigma12Measurable coin (Empty.elim : Empty → Set ℕ)) :=
  ⟨mda2_coin _, fun W => not_sigma12Measurable_of_good W.toGoodSigma12Order⟩

/-- **Level 2, both sides, boldface** (parameter `a`, the `V = L[a]` case for the second
half). -/
theorem level2_dichotomy_boldface (a : Dart) :
    (Sigma12Measurable coin (fun _ : Unit => {k | a k = true}) →
      ∀ᵐ p ∂(coin.prod coin), ¬ F2 (fun _ : Unit => {k | a k = true}) p.1 p.2 ∧
        ¬ F2 (fun _ : Unit => {k | a k = true}) p.2 p.1) ∧
    (GoodSigma12WellOrder (fun _ : Unit => {k | a k = true}) →
      ¬ Sigma12Measurable coin (fun _ : Unit => {k | a k = true})) :=
  ⟨mda2_coin _, fun W => not_sigma12Measurable_of_good W.toGoodSigma12Order⟩

end Level2

end FreilingDarts
