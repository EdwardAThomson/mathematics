/-
# The null tests of Proposition 3

`RANDOM-REAL-AND-ULTRAFILTERS.md` §2, Proposition 3. For an infinite `X ⊆ ω` the sets
`{x : X ∩ x finite}` and `{x : X ∖ x finite}` are null for fair coins: each is a countable
union of sets `{x : X ∖ n ⊆ ω ∖ x}` (resp. `⊆ x`), and each of those asks infinitely many
fair coins to land the same way. Since a random real avoids every null set coded in the
ground model, this is what makes a random real split every infinite ground set.

The measure-theoretic content is proved here; "random over `M`" is not formalised (no
forcing). The last theorem is the form the paper uses for ultrafilters: for any countable
family of infinite sets (for instance the members of a countable ground model's
ultrafilter), almost every `x` splits all of them, so no member is almost contained in `x`
or in `ω ∖ x`.
-/
import RandomReal.Flips

open MeasureTheory Set Filter Topology

namespace RandomReal

/-- `infinitePi` on a box: `μ{x : x i = b for i ∈ s} = 2^{-|s|}`. -/
theorem coin_pi_const (s : Finset ℕ) (b : Bool) :
    coin ((s : Set ℕ).pi fun _ => {b}) = (2⁻¹ : ENNReal) ^ s.card := by
  rw [coin, Measure.infinitePi_pi (μ := fun _ : ℕ => coinFlip) (s := s) (t := fun _ => {b})
    (fun _ _ => measurableSet_singleton _)]
  simp [coinFlip_singleton]

/-- Infinitely many coins at positions in `X` above `n` never show `b`: probability `0`. -/
theorem coin_avoid_eq_zero {X : Set ℕ} (hX : X.Infinite) (b : Bool) (n : ℕ) :
    coin {x | ∀ i ∈ X, n ≤ i → x i ≠ b} = 0 := by
  refine le_antisymm ?_ (by simp)
  have hk : ∀ k : ℕ, coin {x | ∀ i ∈ X, n ≤ i → x i ≠ b} ≤ (2⁻¹ : ENNReal) ^ k := by
    intro k
    obtain ⟨t, ht, hcard⟩ := (hX.sdiff (finite_Iio n)).exists_subset_card_eq k
    calc coin {x | ∀ i ∈ X, n ≤ i → x i ≠ b}
        ≤ coin ((t : Set ℕ).pi fun _ => {!b}) := by
          refine measure_mono fun x hx i hi => ?_
          have hit := ht hi
          simp only [Set.mem_sdiff, mem_Iio, not_lt] at hit
          have := hx i hit.1 hit.2
          simp only [mem_singleton_iff]
          cases b <;> simpa using this
      _ = (2⁻¹ : ENNReal) ^ k := by rw [coin_pi_const, hcard]
  exact ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) hk

/-- For infinite `X`, almost surely the coin shows `b` infinitely often on `X`. -/
theorem coin_finite_eq_zero {X : Set ℕ} (hX : X.Infinite) (b : Bool) :
    coin {x | {i | i ∈ X ∧ x i = b}.Finite} = 0 := by
  refine measure_mono_null (t := ⋃ n : ℕ, {x | ∀ i ∈ X, n ≤ i → x i ≠ b}) ?_
    (measure_iUnion_null fun n => coin_avoid_eq_zero hX b n)
  intro x hx
  obtain ⟨m, hm⟩ := (hx : {i | i ∈ X ∧ x i = b}.Finite).bddAbove
  refine mem_iUnion.2 ⟨m + 1, fun i hi hni hxi => ?_⟩
  have := hm ⟨hi, hxi⟩
  omega

/-- **Proposition 3, first null test**: `{x : X ∩ x finite}` is null. -/
theorem coin_inter_finite_eq_zero {X : Set ℕ} (hX : X.Infinite) :
    coin {x | (X ∩ {i | x i = true}).Finite} = 0 :=
  coin_finite_eq_zero hX true

/-- **Proposition 3, second null test**: `{x : X ∖ x finite}` is null. -/
theorem coin_diff_finite_eq_zero {X : Set ℕ} (hX : X.Infinite) :
    coin {x | (X \ {i | x i = true}).Finite} = 0 := by
  have h : ∀ x : ℕ → Bool, X \ {i | x i = true} = {i | i ∈ X ∧ x i = false} := by
    intro x; ext i; simp
  simp_rw [h]
  exact coin_finite_eq_zero hX false

/-- **Proposition 3, measure form.** For any countable family of infinite sets, almost every
`x` splits every one of them: `X ∩ x` and `X ∖ x` are both infinite. So no member of the
family is almost contained in `x` or in `ω ∖ x`. -/
theorem coin_ae_splits {ι : Type*} [Countable ι] (X : ι → Set ℕ) (hX : ∀ j, (X j).Infinite) :
    ∀ᵐ x ∂coin, ∀ j, (X j ∩ {i | x i = true}).Infinite ∧ (X j \ {i | x i = true}).Infinite := by
  refine ae_all_iff.2 fun j => ?_
  refine Eventually.and ?_ ?_
  · exact ae_iff.2 (by simpa [Set.not_infinite] using coin_inter_finite_eq_zero (hX j))
  · exact ae_iff.2 (by simpa [Set.not_infinite] using coin_diff_finite_eq_zero (hX j))

end RandomReal
