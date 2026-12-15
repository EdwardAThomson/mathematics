/-
# Theorem 1, Step 3: flipping the tail

`RANDOM-REAL-AND-ULTRAFILTERS.md` §1, Theorem 1, Step 3. Write `[s]` for the cylinder of a
string `s` of length `k`. The tail flip `h_k` maps `[s]` onto itself and preserves measure,
so if `μ(C ∩ [s]) > ½ μ([s])` then `C ∩ h_k⁻¹C ∩ [s]` has positive measure and so has a
member `y`. Both `y` and `h_k(y)` lie in `C`, while `y ∩ h_k(y) ⊆ k` and
`ω ∖ (y ∪ h_k(y)) ⊆ k`. In the paper `C` is a Borel subset of a `Σ¹₂(a)` ultrafilter (or of
its dual ideal), which this contradicts: two members of a nonprincipal filter have finite
intersection.

The density step that produces `s` and the descriptive set theory of Steps 1–2 are not
formalised here; this file proves the measure and combinatorics of Step 3, and the final
contradiction for any family of sets closed under finite intersections that contains no
finite set.
-/
import RandomReal.Flips

open MeasureTheory Set

namespace RandomReal

/-- The cylinder `[t]` of a string `t` of length `k`. -/
def prefixCyl (k : ℕ) (t : Finset.range k → Bool) : Set (ℕ → Bool) :=
  cylinder (Finset.range k) {t}

theorem measurableSet_prefixCyl (k : ℕ) (t : Finset.range k → Bool) :
    MeasurableSet (prefixCyl k t) :=
  MeasurableSet.cylinder _ (measurableSet_singleton t)

theorem tailFlip_apply_of_lt {k i : ℕ} (h : i < k) (x : ℕ → Bool) : tailFlip k x i = x i := by
  simp [tailFlip, Nat.not_le.2 h]

theorem tailFlip_apply_of_le {k i : ℕ} (h : k ≤ i) (x : ℕ → Bool) : tailFlip k x i = !x i := by
  simp [tailFlip, h]

/-- `h_k` maps `[t]` onto itself. -/
theorem tailFlip_preimage_prefixCyl (k : ℕ) (t : Finset.range k → Bool) :
    tailFlip k ⁻¹' prefixCyl k t = prefixCyl k t := by
  ext x
  simp only [prefixCyl, mem_preimage, MeasureTheory.mem_cylinder, mem_singleton_iff,
    funext_iff, Finset.restrict]
  refine forall_congr' fun i => ?_
  rw [tailFlip_apply_of_lt (Finset.mem_range.1 i.2)]

/-- `y ∩ h_k(y) ⊆ k`. -/
theorem lt_of_tailFlip_true {k i : ℕ} {y : ℕ → Bool} (h1 : y i = true)
    (h2 : tailFlip k y i = true) : i < k := by
  by_contra h
  rw [tailFlip_apply_of_le (Nat.not_lt.1 h), h1] at h2
  exact absurd h2 (by decide)

/-- `ω ∖ (y ∪ h_k(y)) ⊆ k`. -/
theorem lt_of_tailFlip_false {k i : ℕ} {y : ℕ → Bool} (h1 : y i = false)
    (h2 : tailFlip k y i = false) : i < k := by
  by_contra h
  rw [tailFlip_apply_of_le (Nat.not_lt.1 h), h1] at h2
  exact absurd h2 (by decide)

/-- **Step 3, measure part.** If `C` fills more than half of `[t]`, then
`C ∩ h_k⁻¹C ∩ [t]` has positive measure. -/
theorem coin_tailFlip_inter_pos {C : Set (ℕ → Bool)} (hC : MeasurableSet C) (k : ℕ)
    (t : Finset.range k → Bool) (h : coin (prefixCyl k t) < 2 * coin (C ∩ prefixCyl k t)) :
    0 < coin (C ∩ tailFlip k ⁻¹' C ∩ prefixCyl k t) := by
  set Z := prefixCyl k t
  have hZ : MeasurableSet Z := measurableSet_prefixCyl k t
  set A := C ∩ Z
  set B := tailFlip k ⁻¹' C ∩ Z
  have hB : B = tailFlip k ⁻¹' A := by
    simp only [B, A, preimage_inter, Z, tailFlip_preimage_prefixCyl]
  have hBm : MeasurableSet B := hB ▸ (measurePreserving_flipBy _).measurable (hC.inter hZ)
  have hBA : coin B = coin A := by
    rw [hB]; exact (measurePreserving_flipBy _).measure_preimage (hC.inter hZ).nullMeasurableSet
  have hAB : C ∩ tailFlip k ⁻¹' C ∩ Z = A ∩ B := by
    ext x; simp only [A, B, mem_inter_iff, mem_preimage]; tauto
  rw [hAB, pos_iff_ne_zero]
  intro h0
  have hu := measure_union_add_inter A hBm (μ := coin)
  rw [h0, add_zero, hBA, ← two_mul] at hu
  have hsub : A ∪ B ⊆ Z := union_subset inter_subset_right inter_subset_right
  have := measure_mono (μ := coin) hsub
  rw [hu] at this
  exact absurd h (not_lt.2 this)

/-- **Step 3, witness.** There is `y ∈ [t]` with `y ∈ C` and `h_k(y) ∈ C`. -/
theorem exists_tailFlip_pair {C : Set (ℕ → Bool)} (hC : MeasurableSet C) (k : ℕ)
    (t : Finset.range k → Bool) (h : coin (prefixCyl k t) < 2 * coin (C ∩ prefixCyl k t)) :
    ∃ y ∈ prefixCyl k t, y ∈ C ∧ tailFlip k y ∈ C := by
  obtain ⟨y, ⟨⟨hyC, hyh⟩, hyZ⟩⟩ :=
    nonempty_of_measure_ne_zero (coin_tailFlip_inter_pos hC k t h).ne'
  exact ⟨y, hyZ, hyC, hyh⟩

/-- **Theorem 1, the contradiction of Step 3.** Let `U` be a family of subsets of `ω`, closed
under binary intersections and with no finite member (e.g. a nonprincipal filter). If a
measurable `C` lies inside `{x : {i | x i} ∈ U}` and fills more than half of some `[t]`,
contradiction. The dual case `C ⊆ {x : ω ∖ x ∈ U}` is `not_complement_of_tailFlip`. -/
theorem not_of_tailFlip (U : Set (Set ℕ)) (hU : ∀ X ∈ U, ∀ Y ∈ U, X ∩ Y ∈ U)
    (hfin : ∀ X ∈ U, X.Infinite) {C : Set (ℕ → Bool)} (hC : MeasurableSet C)
    (hCU : ∀ x ∈ C, {i | x i = true} ∈ U) (k : ℕ) (t : Finset.range k → Bool)
    (h : coin (prefixCyl k t) < 2 * coin (C ∩ prefixCyl k t)) : False := by
  obtain ⟨y, -, hy, hhy⟩ := exists_tailFlip_pair hC k t h
  refine hfin _ (hU _ (hCU y hy) _ (hCU _ hhy)) ((finite_Iio k).subset ?_)
  intro i ⟨h1, h2⟩
  exact lt_of_tailFlip_true h1 h2

theorem not_complement_of_tailFlip (U : Set (Set ℕ)) (hU : ∀ X ∈ U, ∀ Y ∈ U, X ∩ Y ∈ U)
    (hfin : ∀ X ∈ U, X.Infinite) {C : Set (ℕ → Bool)} (hC : MeasurableSet C)
    (hCU : ∀ x ∈ C, {i | x i = false} ∈ U) (k : ℕ) (t : Finset.range k → Bool)
    (h : coin (prefixCyl k t) < 2 * coin (C ∩ prefixCyl k t)) : False := by
  obtain ⟨y, -, hy, hhy⟩ := exists_tailFlip_pair hC k t h
  refine hfin _ (hU _ (hCU y hy) _ (hCU _ hhy)) ((finite_Iio k).subset ?_)
  intro i ⟨h1, h2⟩
  exact lt_of_tailFlip_false h1 h2

end RandomReal
