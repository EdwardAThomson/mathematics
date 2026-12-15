/-
Proposition 1 of FREILING-DARTS-AS-NAMING.md (ZFC): `MDA_1`, the level-1 dart game,
and the measure side of Sierpiński's counterexample.

* `prod_null_of_countable_sections`, `prod_null_of_countable_hsections`: the Fubini
  step of the dart argument. A null-measurable subset of the plane with countable
  vertical (resp. horizontal) sections is null for any atomless second (resp. first)
  factor.
* `not_nullMeasurableSet_of_sierpinskiSet`: a Sierpiński set (countable vertical sections,
  co-countable horizontal sections) is not measurable for `μ ⊗ μ`, for any nonzero
  atomless s-finite `μ`: its two iterated integrals are `0` and `μ(univ)²`.
  With `CH_iff_exists_sierpinskiSet`: under CH there is a subset of the plane that is
  not Lebesgue measurable, of exactly the kind on which Freiling's dart argument
  applies Fubini illegitimately (`exists_not_nullMeasurableSet_of_CH`).
* `mda1`: Proposition 1. Darts are points of Cantor space `ℕ → Bool` (subsets of `ω`).
  A *naming family* is any countable family `φ e n` of analytic subsets of Cantor space;
  `y` is *named from* `x` by `e` if `y = {n | x ∈ φ e n}`. For every finite atomless
  `μ, ν`, `μ ⊗ ν`-almost every pair `(x, y)` has neither point named from the other.
  Level-1 (`Σ¹₁`) names are the case `φ e n = {x | φ_e(n, x)}` with `φ_e` ranging over
  `Σ¹₁` formulas (each such set is `Σ¹₁`, hence analytic); boldface names (a fixed real
  parameter `a`) are the case `φ e n = {x | φ_e(n, x ⊕ a)}`. The bridge "`Σ¹₁`-definable
  ⇒ analytic" is the classical Suslin–Lusin fact and is not formalised: no syntax of
  second-order arithmetic is defined here. The theorem covers every countable family of
  analytic sets at once, so it holds for both readings.
* `da1`: the dart game `DA_1`: such a pair exists (for any atomless probability measure,
  e.g. the fair-coin measure `coin`, which is atomless by `coin_noAtoms`).
-/
import FreilingDarts.Sierpinski
import FreilingDarts.Lusin
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecificLimits.Basic

open Set MeasureTheory

namespace FreilingDarts

section Fubini

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Fubini for a null-measurable set with countable vertical sections. -/
theorem prod_null_of_countable_sections (μ : Measure α) (ν : Measure β) [SFinite ν]
    [NullSingletonClass ν] {S : Set (α × β)} (hS : NullMeasurableSet S (μ.prod ν))
    (hsec : ∀ x, {y | (x, y) ∈ S}.Countable) : μ.prod ν S = 0 := by
  obtain ⟨T, hTS, hTm, hTeq⟩ := hS.exists_measurable_subset_ae_eq
  rw [← measure_congr hTeq, Measure.prod_apply hTm]
  refine (lintegral_congr fun x => ?_).trans lintegral_zero
  exact measure_mono_null (fun y hy => hTS hy) ((hsec x).measure_zero ν)

/-- Fubini for a null-measurable set with countable horizontal sections. -/
theorem prod_null_of_countable_hsections (μ : Measure α) (ν : Measure β) [SFinite μ]
    [SFinite ν] [NullSingletonClass μ] {S : Set (α × β)} (hS : NullMeasurableSet S (μ.prod ν))
    (hsec : ∀ y, {x | (x, y) ∈ S}.Countable) : μ.prod ν S = 0 := by
  obtain ⟨T, hTS, hTm, hTeq⟩ := hS.exists_measurable_subset_ae_eq
  rw [← measure_congr hTeq, Measure.prod_apply_symm hTm]
  refine (lintegral_congr fun y => ?_).trans lintegral_zero
  exact measure_mono_null (fun x hx => hTS hx) ((hsec y).measure_zero μ)

/-- **Sierpiński's set is not measurable.** For any nonzero atomless s-finite `μ`, a set
with countable vertical sections and co-countable horizontal sections is not
`μ ⊗ μ`-measurable: Fubini would make it null, and its complement null too. -/
theorem not_nullMeasurableSet_of_sierpinskiSet (μ : Measure α) [SFinite μ] [NullSingletonClass μ]
    (hμ : μ ≠ 0) {A : Set (α × α)} (hA : SierpinskiSet A) :
    ¬ NullMeasurableSet A (μ.prod μ) := by
  intro hm
  have h1 : μ.prod μ A = 0 := prod_null_of_countable_sections μ μ hm hA.1
  have h2 : μ.prod μ Aᶜ = 0 := prod_null_of_countable_hsections μ μ hm.compl hA.2
  have hu : μ.prod μ univ = 0 :=
    measure_mono_null (by rw [union_compl_self]) (measure_union_null h1 h2)
  rw [← univ_prod_univ, Measure.prod_prod] at hu
  exact mul_ne_zero (Measure.measure_univ_ne_zero.2 hμ) (Measure.measure_univ_ne_zero.2 hμ) hu

/-- **The two iterated integrals of a Sierpiński set are `0` and `1`** (for any atomless
probability measure). Integrating the vertical sections first gives `0`; integrating the
horizontal sections first gives `1`. No measurability of `A` is used: each section is
countable or co-countable. This is the note's "its two iterated integrals are 0 and 1". -/
theorem iterated_integrals_of_sierpinskiSet (μ : Measure α) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {A : Set (α × α)} (hA : SierpinskiSet A) :
    (∫⁻ x, μ {y | (x, y) ∈ A} ∂μ) = 0 ∧ (∫⁻ y, μ {x | (x, y) ∈ A} ∂μ) = 1 := by
  constructor
  · exact (lintegral_congr fun x => (hA.1 x).measure_zero μ).trans lintegral_zero
  · have h : ∀ y, μ {x | (x, y) ∈ A} = 1 := fun y => by
      have hn : μ {x | (x, y) ∈ A}ᶜ = 0 := by
        simpa [compl_setOf] using (hA.2 y).measure_zero μ
      rw [← measure_univ (μ := μ)]
      exact measure_congr (ae_eq_univ.2 hn)
    rw [lintegral_congr h, lintegral_const, measure_univ, one_mul]

end Fubini

/-- **CH gives a non-measurable plane set** of exactly the type used against the darts:
countable vertical sections, co-countable horizontal sections. -/
theorem exists_not_nullMeasurableSet_of_CH (h : CH) :
    ∃ A : Set (ℝ × ℝ), SierpinskiSet A ∧ ¬ NullMeasurableSet A (volume.prod volume) := by
  obtain ⟨A, hA⟩ := CH_iff_exists_sierpinskiSet.1 h
  exact ⟨A, hA, not_nullMeasurableSet_of_sierpinskiSet volume (NeZero.ne volume) hA⟩

section Darts

/-- Darts: points of Cantor space, i.e. subsets of `ω`. -/
abbrev Dart := ℕ → Bool

variable {ι : Type*}

/-- `y` is named from `x` by the family `φ`: for some index `e`, `y = {n | x ∈ φ e n}`. -/
def Named (φ : ι → ℕ → Set Dart) (x y : Dart) : Prop :=
  ∃ e, ∀ n, (y n = true ↔ x ∈ φ e n)

/-- Each name names at most one dart, so each dart names only countably many. -/
theorem countable_named [Countable ι] (φ : ι → ℕ → Set Dart) (x : Dart) :
    {y | Named φ x y}.Countable := by
  classical
  refine (countable_range fun e (n : ℕ) => decide (x ∈ φ e n)).mono ?_
  rintro y ⟨e, he⟩
  refine ⟨e, funext fun n => ?_⟩
  by_cases h : x ∈ φ e n
  · simp only [h, decide_true]; exact ((he n).2 h).symm
  · simp only [h, decide_false]
    exact (Bool.eq_false_iff.2 fun h' => h ((he n).1 h')).symm

/-- The naming relation `{(x, y) | y named from x}` is `μ ⊗ ν`-null-measurable when every
`φ e n` is analytic (Lusin), for finite `μ, ν`. -/
theorem nullMeasurableSet_named [Countable ι] {φ : ι → ℕ → Set Dart}
    (hφ : ∀ e n, AnalyticSet (φ e n)) (μ ν : Measure Dart) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : NullMeasurableSet {p : Dart × Dart | Named φ p.1 p.2} (μ.prod ν) := by
  have hA : ∀ e n, NullMeasurableSet (Prod.fst ⁻¹' φ e n) (μ.prod ν) := fun e n =>
    ((hφ e n).nullMeasurableSet' μ).preimage Measure.quasiMeasurePreserving_fst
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

/-- **Proposition 1 (`MDA_1`).** For any countable naming family of analytic sets and any
finite atomless measures `μ, ν` on Cantor space, for `μ ⊗ ν`-almost every pair of darts
`(x, y)`, neither is named from the other. -/
theorem mda1 [Countable ι] {φ : ι → ℕ → Set Dart} (hφ : ∀ e n, AnalyticSet (φ e n))
    (μ ν : Measure Dart) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] :
    ∀ᵐ p ∂(μ.prod ν), ¬ Named φ p.1 p.2 ∧ ¬ Named φ p.2 p.1 := by
  have h1 : μ.prod ν {p | Named φ p.1 p.2} = 0 :=
    prod_null_of_countable_sections μ ν (nullMeasurableSet_named hφ μ ν)
      fun x => countable_named φ x
  have hswap : NullMeasurableSet {p : Dart × Dart | Named φ p.2 p.1} (μ.prod ν) :=
    (nullMeasurableSet_named hφ ν μ).preimage
      (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving
  have h2 : μ.prod ν {p | Named φ p.2 p.1} = 0 :=
    prod_null_of_countable_hsections μ ν hswap fun y => countable_named φ y
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) (measure_union_null h1 h2)
  simp only [mem_setOf_eq, not_and_or, not_not, mem_union] at hp ⊢
  exact hp

/-- **`DA_1`.** For an atomless probability measure there is a pair of darts, neither
named from the other (indeed almost every pair, by `mda1`). -/
theorem da1 [Countable ι] {φ : ι → ℕ → Set Dart} (hφ : ∀ e n, AnalyticSet (φ e n))
    (μ : Measure Dart) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ x y, ¬ Named φ x y ∧ ¬ Named φ y x := by
  haveI : (ae (μ.prod μ)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  obtain ⟨p, hp⟩ := (mda1 hφ μ μ).exists
  exact ⟨p.1, p.2, hp⟩

/-- The fair coin on `Bool`. -/
noncomputable def coinFlip : Measure Bool := (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coinFlip := by
  constructor
  simp only [coinFlip, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem coinFlip_singleton (b : Bool) : coinFlip {b} = 2⁻¹ := by
  cases b <;> simp [coinFlip, Measure.dirac_apply']

/-- The fair-coin (Lebesgue) measure on Cantor space: throwing a dart. -/
noncomputable def coin : Measure Dart := Measure.infinitePi fun _ : ℕ => coinFlip

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

/-- The coin measure is atomless: a single dart has probability `≤ 2⁻ⁿ` for every `n`. -/
instance coin_noAtoms : NullSingletonClass coin := by
  constructor
  intro f
  rw [coin, Measure.infinitePi_singleton]
  simp only [coinFlip_singleton]
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)) fun n => ?_) bot_le
  rw [ENNReal.tprod_eq_iInf_prod fun _ => ENNReal.inv_le_one.2 ENNReal.one_lt_two.le]
  refine (iInf_le _ (Finset.range n)).trans ?_
  rw [Finset.prod_const, Finset.card_range]

/-- `DA_1` with fair coins. -/
theorem da1_coin [Countable ι] {φ : ι → ℕ → Set Dart} (hφ : ∀ e n, AnalyticSet (φ e n)) :
    ∃ x y, ¬ Named φ x y ∧ ¬ Named φ y x :=
  da1 hφ coin

end Darts

end FreilingDarts
