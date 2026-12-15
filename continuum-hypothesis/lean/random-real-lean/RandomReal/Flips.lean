/-
Copyright (c) 2026. Released under the same terms as the rest of this repository.

# Fair coins on Cantor space and bit flips

The setting of `RANDOM-REAL-AND-ULTRAFILTERS.md` §0. Cantor space is `ℕ → Bool`, a point
`x` read as the set `{i | x i = true}`. The measure `coin` is the product of fair coins
(the same definition as `freiling-lean`'s `FreilingDarts.coin`, repeated here so that this
project needs only Mathlib).

For `p : ℕ → Bool`, `flipBy p` flips bit `i` exactly when `p i = true`. The paper's maps are
* `f_F = flipFin F`, flipping the bits in a finite set `F`,
* `h_k = tailFlip k`, flipping every bit at a position `≥ k`,
* `σ = flipAll`, flipping all bits (complementation).

Main facts: every `flipBy p` is an involution and preserves `coin`; `flipFin F` maps the
cylinder of `a` onto the cylinder of `b` when `F` is the set where `a` and `b` differ.
-/
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Set

namespace RandomReal

/-- The fair coin on `Bool`. -/
noncomputable def coinFlip : Measure Bool :=
  (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coinFlip := by
  constructor
  simp only [coinFlip, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem coinFlip_singleton (b : Bool) : coinFlip {b} = 2⁻¹ := by
  cases b <;> simp [coinFlip, Measure.dirac_apply']

/-- The fair-coin (Lebesgue) measure on Cantor space `2^ω`. -/
noncomputable def coin : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => coinFlip

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

/-- Flip the bits at the positions where `p` is `true`. -/
def flipBy (p : ℕ → Bool) (x : ℕ → Bool) : ℕ → Bool := fun i => xor (p i) (x i)

/-- `f_F`: flip the bits in the finite set `F`. -/
def flipFin (F : Finset ℕ) : (ℕ → Bool) → (ℕ → Bool) := flipBy fun i => decide (i ∈ F)

/-- `h_k`: flip every bit at a position `≥ k`. -/
def tailFlip (k : ℕ) : (ℕ → Bool) → (ℕ → Bool) := flipBy fun i => decide (k ≤ i)

/-- `σ = h_0`: flip all bits, i.e. complementation. -/
def flipAll : (ℕ → Bool) → (ℕ → Bool) := flipBy fun _ => true

@[simp] theorem flipBy_apply (p x : ℕ → Bool) (i : ℕ) : flipBy p x i = xor (p i) (x i) := rfl

theorem flipBy_flipBy (p x : ℕ → Bool) : flipBy p (flipBy p x) = x := by
  funext i; simp

theorem flipAll_apply (x : ℕ → Bool) (i : ℕ) : flipAll x i = !x i := by
  simp [flipAll]

theorem flipAll_eq_tailFlip_zero : flipAll = tailFlip 0 := by
  funext x i; simp [flipAll, tailFlip]

/-- `σ` is complementation: `σ(x)` is the set `ω ∖ x`. -/
theorem flipAll_set (x : ℕ → Bool) : {i | flipAll x i = true} = {i | x i = true}ᶜ := by
  ext i; simp [flipAll_apply]

theorem measurable_flipBy (p : ℕ → Bool) : Measurable (flipBy p) :=
  measurable_pi_lambda _ fun i =>
    (measurable_of_countable (fun b : Bool => xor (p i) b)).comp (measurable_pi_apply i)

/-- The fair coin is invariant under `b ↦ xor c b`. -/
theorem coinFlip_map_xor (c : Bool) : coinFlip.map (fun b => xor c b) = coinFlip := by
  cases c
  · simp only [Bool.false_xor]; exact Measure.map_id
  · ext s hs
    rw [Measure.map_apply (measurable_of_countable _) hs]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
      simp [coinFlip, Measure.dirac_apply', ht, hf]

/-- Every bit flip preserves the fair-coin measure. -/
theorem measurePreserving_flipBy (p : ℕ → Bool) : MeasurePreserving (flipBy p) coin coin := by
  refine ⟨measurable_flipBy p, ?_⟩
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => coinFlip)
    (f := fun i (b : Bool) => xor (p i) b) (fun _ => measurable_of_countable _)
  change Measure.map (fun x i => xor (p i) (x i)) coin = coin
  rw [coin, h]
  simp only [coinFlip_map_xor]

/-- Flipping where `a` and `b` disagree carries the cylinder of `b` back to that of `a`. -/
def diffSet (s : Finset ℕ) (a b : s → Bool) : Finset ℕ :=
  (s.attach.filter fun i => a i ≠ b i).map (Function.Embedding.subtype _)

theorem mem_diffSet (s : Finset ℕ) (a b : s → Bool) (i : s) :
    (i : ℕ) ∈ diffSet s a b ↔ a i ≠ b i := by
  simp [diffSet]

/-- The cylinder `[a]` of a string `a` on the positions `s`. -/
def cyl (s : Finset ℕ) (a : s → Bool) : Set (ℕ → Bool) :=
  MeasureTheory.cylinder s ({a} : Set (s → Bool))

theorem mem_cyl (s : Finset ℕ) (a : s → Bool) (x : ℕ → Bool) :
    x ∈ cyl s a ↔ ∀ i : s, x i = a i := by
  simp [cyl, MeasureTheory.mem_cylinder, funext_iff, Finset.restrict]

theorem flipFin_preimage_cylinder (s : Finset ℕ) (a b : s → Bool) :
    flipFin (diffSet s a b) ⁻¹' cyl s b = cyl s a := by
  ext x
  simp only [mem_preimage, mem_cyl, flipFin, flipBy_apply]
  refine forall_congr' fun i => ?_
  have := mem_diffSet s a b i
  by_cases h : a i = b i
  · have h' : (i : ℕ) ∉ diffSet s a b := by simpa [this] using h
    simp [h', h]
  · have h' : (i : ℕ) ∈ diffSet s a b := this.2 h
    simp only [h', decide_true, Bool.true_xor]
    cases ha : a i <;> cases hb : b i <;> cases x i <;> simp_all

end RandomReal
