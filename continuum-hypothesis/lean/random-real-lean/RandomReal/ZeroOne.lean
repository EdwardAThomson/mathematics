/-
# Lemma 0: the 0–1 law for flip-invariant sets

`RANDOM-REAL-AND-ULTRAFILTERS.md` §0, Lemma 0. If `C ⊆ 2^ω` is measurable and
`μ(C Δ f_F⁻¹C) = 0` for every finite `F`, then `μ(C) ∈ {0, 1}`.

The proof is the paper's. For two strings `a, b` on the same finite set of positions, the
finite flip `f_F` with `F = {i : a i ≠ b i}` carries the cylinder `[a]` onto `[b]`, preserves
the measure, and fixes `C` up to a null set, so `μ(C ∩ [a]) = μ(C ∩ [b])`. Summing over the
strings gives `μ(C ∩ Z) = μ(C) · μ(Z)` for every measurable cylinder `Z`. The cylinders are a
π-system generating the σ-algebra, so `μ.restrict C = μ(C) • μ`, and evaluating at `C`
gives `μ(C) = μ(C)²`.

The argument uses only that the measure is a probability measure preserved by every finite
flip, so it is stated for any such `μ` and then specialised to the fair-coin measure `coin`.
We also prove the second half of Theorem 2(b): no set can be flip-invariant and swapped
with its complement by `σ`.
-/
import RandomReal.Flips

open MeasureTheory Set
open scoped symmDiff

namespace RandomReal

variable {μ : Measure (ℕ → Bool)}

/-- The hypothesis of Lemma 0: `μ(C Δ f_F⁻¹C) = 0` for every finite `F`. -/
def FlipInvariant (μ : Measure (ℕ → Bool)) (C : Set (ℕ → Bool)) : Prop :=
  ∀ F : Finset ℕ, μ (C ∆ (flipFin F ⁻¹' C)) = 0

theorem flipInvariant_univ : FlipInvariant μ univ := by
  intro F; simp

theorem measurableSet_cyl (s : Finset ℕ) (a : s → Bool) :
    MeasurableSet (cyl s a) :=
  MeasurableSet.cylinder s (measurableSet_singleton a)

/-- The step `μ(C ∩ [t]) = μ(C ∩ [t'])` of the proof of Lemma 0. -/
theorem measure_inter_cylinder_eq (hflip : ∀ F, MeasurePreserving (flipFin F) μ μ)
    {C : Set (ℕ → Bool)} (hC : MeasurableSet C) (hinv : FlipInvariant μ C)
    (s : Finset ℕ) (a b : s → Bool) :
    μ (C ∩ cyl s a) = μ (C ∩ cyl s b) := by
  set F := diffSet s a b
  have hae : C =ᵐ[μ] flipFin F ⁻¹' C := measure_symmDiff_eq_zero_iff.1 (hinv F)
  calc μ (C ∩ cyl s a) = μ (flipFin F ⁻¹' C ∩ cyl s a) :=
        measure_congr (hae.inter (ae_eq_refl _))
    _ = μ (flipFin F ⁻¹' (C ∩ cyl s b)) := by
        rw [preimage_inter, flipFin_preimage_cylinder]
    _ = μ (C ∩ cyl s b) :=
        (hflip F).measure_preimage (hC.inter (measurableSet_cyl s b)).nullMeasurableSet

/-- A cylinder is the disjoint union of the cylinders of its strings. -/
theorem measure_inter_cylinder_eq_sum {D : Set (ℕ → Bool)} (hD : MeasurableSet D)
    (s : Finset ℕ) (S : Set (s → Bool)) [Fintype S] :
    μ (D ∩ cylinder s S) = ∑ a ∈ S.toFinset, μ (D ∩ cyl s a) := by
  have hU : D ∩ cylinder s S = ⋃ a ∈ S.toFinset, D ∩ cyl s a := by
    ext x; simp [cyl, MeasureTheory.mem_cylinder]
  rw [hU, measure_biUnion_finset]
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun x hxa hxb => hab ?_
    simp only [cyl, mem_inter_iff, MeasureTheory.mem_cylinder, mem_singleton_iff] at hxa hxb
    exact hxa.2.symm.trans hxb.2
  · intro a _
    exact hD.inter (measurableSet_cyl s a)

/-- With all strings equally likely inside `D`, `μ(D ∩ [S]) = |S| · μ(D ∩ [a₀])`. -/
theorem measure_inter_cylinder_eq_card (hflip : ∀ F, MeasurePreserving (flipFin F) μ μ)
    {D : Set (ℕ → Bool)} (hD : MeasurableSet D) (hinv : FlipInvariant μ D)
    (s : Finset ℕ) (S : Set (s → Bool)) [Fintype S] (a₀ : s → Bool) :
    μ (D ∩ cylinder s S) = S.toFinset.card * μ (D ∩ cyl s a₀) := by
  rw [measure_inter_cylinder_eq_sum hD, Finset.sum_congr rfl
    (fun a _ => measure_inter_cylinder_eq hflip hD hinv s a a₀), Finset.sum_const, nsmul_eq_mul]

/-- `C` is independent of every measurable cylinder. -/
theorem measure_inter_cylinder_eq_mul [IsProbabilityMeasure μ]
    (hflip : ∀ F, MeasurePreserving (flipFin F) μ μ)
    {C : Set (ℕ → Bool)} (hC : MeasurableSet C) (hinv : FlipInvariant μ C)
    (s : Finset ℕ) (S : Set (s → Bool)) :
    μ (C ∩ cylinder s S) = μ C * μ (cylinder s S) := by
  classical
  let a₀ : s → Bool := fun _ => false
  have hS := measure_inter_cylinder_eq_card hflip hC hinv s S a₀
  have hSU := measure_inter_cylinder_eq_card hflip MeasurableSet.univ flipInvariant_univ s S a₀
  have hC1 := measure_inter_cylinder_eq_card hflip hC hinv s univ a₀
  have hU1 := measure_inter_cylinder_eq_card hflip MeasurableSet.univ flipInvariant_univ s univ a₀
  rw [cylinder_univ, inter_univ] at hC1 hU1
  simp only [univ_inter] at hSU hU1
  rw [measure_univ] at hU1
  rw [hS, hSU, hC1]
  calc (S.toFinset.card : ENNReal) * μ (C ∩ cyl s a₀)
      = (S.toFinset.card * μ (C ∩ cyl s a₀)) * 1 := (mul_one _).symm
    _ = _ := by rw [hU1]; ring

/-- **Lemma 0** (0–1 law for flip-invariant sets), for any probability measure on Cantor
space preserved by the finite flips. -/
theorem zero_or_one_of_flipInvariant [IsProbabilityMeasure μ]
    (hflip : ∀ F, MeasurePreserving (flipFin F) μ μ)
    {C : Set (ℕ → Bool)} (hC : MeasurableSet C) (hinv : FlipInvariant μ C) :
    μ C = 0 ∨ μ C = 1 := by
  have hext : μ.restrict C = μ C • μ := by
    refine ext_of_generate_finite (measurableCylinders fun _ : ℕ => Bool)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun t ht => ?_) ?_
    · obtain ⟨s, S, hSm, rfl⟩ := (mem_measurableCylinders t).1 ht
      rw [Measure.restrict_apply (MeasurableSet.cylinder s hSm), inter_comm,
        measure_inter_cylinder_eq_mul hflip hC hinv s S, Measure.smul_apply, smul_eq_mul]
    · rw [Measure.restrict_apply_univ, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have hsq : μ C = μ C * μ C := by
    have := congrArg (fun ν : Measure (ℕ → Bool) => ν C) hext
    simpa [Measure.restrict_apply hC] using this
  by_cases h0 : μ C = 0
  · exact Or.inl h0
  · right
    have h1 : μ C * 1 = μ C * μ C := by rw [mul_one]; exact hsq
    exact ((ENNReal.mul_right_inj h0 (measure_ne_top μ C)).1 h1).symm

/-- Lemma 0 for null-measurable sets (replace `C` by a measurable set a.e. equal to it). -/
theorem zero_or_one_of_flipInvariant₀ [IsProbabilityMeasure μ]
    (hflip : ∀ F, MeasurePreserving (flipFin F) μ μ)
    {C : Set (ℕ → Bool)} (hC : NullMeasurableSet C μ) (hinv : FlipInvariant μ C) :
    μ C = 0 ∨ μ C = 1 := by
  obtain ⟨t, -, htm, htC⟩ := hC.exists_measurable_superset_ae_eq
  have hCt : C =ᵐ[μ] t := htC.symm
  have hinvt : FlipInvariant μ t := by
    intro F
    refine measure_symmDiff_eq_zero_iff.2 ?_
    have h1 : C =ᵐ[μ] flipFin F ⁻¹' C := measure_symmDiff_eq_zero_iff.1 (hinv F)
    have h2 : flipFin F ⁻¹' t =ᵐ[μ] flipFin F ⁻¹' C :=
      (hflip F).quasiMeasurePreserving.preimage_ae_eq htC
    exact htC.trans (h1.trans h2.symm)
  rw [measure_congr hCt]
  exact zero_or_one_of_flipInvariant hflip htm hinvt

theorem coin_flipFin (F : Finset ℕ) : MeasurePreserving (flipFin F) coin coin :=
  measurePreserving_flipBy _

/-- **Lemma 0** for fair coins: a flip-invariant measurable subset of `2^ω` has measure
`0` or `1`. -/
theorem coin_zero_or_one {C : Set (ℕ → Bool)} (hC : NullMeasurableSet C coin)
    (hinv : FlipInvariant coin C) : coin C = 0 ∨ coin C = 1 :=
  zero_or_one_of_flipInvariant₀ coin_flipFin hC hinv

/-- **Theorem 2(b), measure part.** No set is both flip-invariant and swapped with its
complement by `σ` up to null sets: Lemma 0 would give it measure `0` or `1`, while `σ`
preserves measure and so would give it measure `1 − μ(B)`, i.e. `½`. -/
theorem not_flipInvariant_of_complement_swap [IsProbabilityMeasure μ]
    (hflip : ∀ F, MeasurePreserving (flipFin F) μ μ) (hσ : MeasurePreserving flipAll μ μ)
    {B : Set (ℕ → Bool)} (hB : MeasurableSet B) (hinv : FlipInvariant μ B)
    (hswap : μ ((flipAll ⁻¹' B) ∆ Bᶜ) = 0) : False := by
  have h1 : μ (flipAll ⁻¹' B) = μ B := hσ.measure_preimage hB.nullMeasurableSet
  have h2 : μ (flipAll ⁻¹' B) = 1 - μ B := by
    rw [measure_congr (measure_symmDiff_eq_zero_iff.1 hswap), prob_compl_eq_one_sub hB]
  rcases zero_or_one_of_flipInvariant hflip hB hinv with h | h
  · rw [h1, h] at h2; simp at h2
  · rw [h1, h] at h2; simp at h2

theorem coin_not_flipInvariant_of_complement_swap {B : Set (ℕ → Bool)} (hB : MeasurableSet B)
    (hinv : FlipInvariant coin B) (hswap : coin ((flipAll ⁻¹' B) ∆ Bᶜ) = 0) : False :=
  not_flipInvariant_of_complement_swap coin_flipFin (measurePreserving_flipBy _) hB hinv hswap

end RandomReal
