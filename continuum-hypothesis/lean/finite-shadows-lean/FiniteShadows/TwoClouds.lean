import FiniteShadows.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Finite shadows of CH: Proposition 2 (two clouds on the integer grid)

`FINITE-SHADOWS-OF-CH.md` §4, Proposition 2. Two clouds with centres `c₁ = (−1, −1)` and
`c₂ = (N, −1)`, just outside the grid `{0, …, N}²`. If every `d ≤ 2t` divides `N + 1`
(equivalently `lcm(1, …, 2t) ∣ N + 1`), then `t²` grid points sit on `t` lines through
`c₁` and `t` lines through `c₂`, so every split has load `k ≥ t/2`.

* `pencilLine c p`: the line through a point `c` and `p ≠ c`, as `none` (the horizontal
  line) or `some (Δx / Δy)`; `pencilLine_eq_iff` checks it names the line.
* `finiteClouds c`: clouds around finitely many points `c i` of `K²`.
* `prop2_two_clouds`: Proposition 2.
* `two_clouds_grid_unbounded`: the load of two clouds on integer grids is unbounded
  (take `N + 1 = (2t)!`).

Not formalised: the rate `k₂ ≥ (1/4 − o(1)) ln N` along `N + 1 = lcm(1, …, 2t)`, which
needs the prime number theorem bound `ln lcm(1, …, n) ∼ n`.
-/

open Finset

open scoped Classical

noncomputable section

namespace FiniteShadows

variable {K : Type*} [Field K]

/-- The line through `c` and `p` (for `p ≠ c`): `none` for the horizontal line through `c`,
otherwise `some (Δx / Δy)`. -/
def pencilLine (c p : K × K) : Option K :=
  if p.2 = c.2 then none else some ((p.1 - c.1) / (p.2 - c.2))

lemma pencilLine_eq_line3 (c p : K × K) :
    pencilLine c p = line3 K 2 (p.2 - c.2, p.1 - c.1) := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [pencilLine, line3, h20, h21, if_false, sub_eq_zero]

/-- `pencilLine` names lines: two points other than `c` get the same value iff they lie on
one line through `c`. -/
lemma pencilLine_eq_iff {c p q : K × K} (hp : p ≠ c) (hq : q ≠ c) :
    pencilLine c p = pencilLine c q ↔ ∃ s : K, s ≠ 0 ∧ q - c = s • (p - c) := by
  have hp' : (p.2 - c.2, p.1 - c.1) ≠ 0 := by
    intro h
    simp only [Prod.mk_eq_zero, sub_eq_zero] at h
    exact hp (Prod.ext h.2 h.1)
  have hq' : (q.2 - c.2, q.1 - c.1) ≠ 0 := by
    intro h
    simp only [Prod.mk_eq_zero, sub_eq_zero] at h
    exact hq (Prod.ext h.2 h.1)
  rw [pencilLine_eq_line3, pencilLine_eq_line3, line2_eq_iff hp' hq']
  constructor
  · rintro ⟨s, hs, h⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
    exact ⟨s, hs, Prod.ext (by simpa using h.2) (by simpa using h.1)⟩
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    exact ⟨h2, h1⟩

/-- Clouds around the points `c i`: a point may go to `c i` unless it is `c i`. -/
def finiteClouds {m : ℕ} (c : Fin m → K × K) : Pencils (K × K) (Fin m) (Option K) where
  ok i p := p ≠ c i
  line i p := pencilLine (c i) p

/-- The two centres of Proposition 2: `(−1, −1)` and `(N, −1)`. -/
def twoCentres (N : ℕ) : Fin 2 → K × K := ![(-1, -1), ((N : K), -1)]

/-- The grid point `(i M/(i+j) − 1, M/(i+j) − 1)` with `M = N + 1`. -/
def gridPt (N i j : ℕ) : K × K :=
  (((i * ((N + 1) / (i + j)) - 1 : ℕ) : K), (((N + 1) / (i + j) - 1 : ℕ) : K))

variable [CharZero K]

/-- The `t²` points of Proposition 2. -/
def prop2Set (N t : ℕ) : Finset (K × K) :=
  (Icc 1 t ×ˢ Icc 1 t).image fun ij => gridPt N ij.1 ij.2

section Coords

variable {N i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hd : (i + j) ∣ N + 1)
include hi hj hd

lemma q_pos : 1 ≤ (N + 1) / (i + j) :=
  Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos N) hd) (by omega)

omit [CharZero K] in
lemma gridPt_snd : (gridPt (K := K) N i j).2 = (((N + 1) / (i + j) : ℕ) : K) - 1 := by
  simp only [gridPt]
  rw [Nat.cast_sub (q_pos hi hj hd), Nat.cast_one]

omit [CharZero K] in
lemma gridPt_fst : (gridPt (K := K) N i j).1 = (i : K) * (((N + 1) / (i + j) : ℕ) : K) - 1 := by
  have h1 : 1 ≤ i * ((N + 1) / (i + j)) := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by omega) (by have := q_pos hi hj hd; omega))
  simp only [gridPt]
  rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one]

lemma gridPt_line0 : pencilLine (twoCentres (K := K) N 0) (gridPt N i j) = some (i : K) := by
  have hq : (((N + 1) / (i + j) : ℕ) : K) ≠ 0 := by
    have := q_pos hi hj hd; exact_mod_cast (by omega : (N + 1) / (i + j) ≠ 0)
  simp only [pencilLine, twoCentres, Matrix.cons_val_zero, gridPt_snd hi hj hd,
    gridPt_fst hi hj hd, sub_neg_eq_add, sub_add_cancel]
  have : ((((N + 1) / (i + j) : ℕ) : K) - 1 = -1) ↔ False := by
    constructor
    · intro h; exact hq (by linear_combination h)
    · exact False.elim
  rw [if_neg (by rw [this]; exact id)]
  congr 1
  field_simp

lemma gridPt_line1 : pencilLine (twoCentres (K := K) N 1) (gridPt N i j) = some (-(j : K)) := by
  have hq : (((N + 1) / (i + j) : ℕ) : K) ≠ 0 := by
    have := q_pos hi hj hd; exact_mod_cast (by omega : (N + 1) / (i + j) ≠ 0)
  have hM : ((N : K) + 1) = ((i : K) + j) * (((N + 1) / (i + j) : ℕ) : K) := by
    have := Nat.mul_div_cancel' hd
    exact_mod_cast this.symm
  simp only [pencilLine, twoCentres, Matrix.cons_val_one, Matrix.cons_val_zero,
    gridPt_snd hi hj hd, gridPt_fst hi hj hd]
  rw [if_neg (by intro h; exact hq (by linear_combination h))]
  congr 1
  rw [div_eq_iff (by intro h; exact hq (by linear_combination h))]
  linear_combination -hM

end Coords

/-- **Proposition 2.** If every `d` with `1 ≤ d ≤ 2t` divides `N + 1` (that is,
`lcm(1, …, 2t) ∣ N + 1`), then there are `t²` points of the grid `{0, …, N}²` such that
every split between the clouds around `(−1, −1)` and `(N, −1)` has load `k ≥ t/2`. -/
theorem prop2_two_clouds (N t : ℕ) (hdiv : ∀ d, 1 ≤ d → d ≤ 2 * t → d ∣ N + 1) :
    #(prop2Set (K := K) N t) = t ^ 2 ∧
    (∀ p ∈ prop2Set (K := K) N t, ∃ a b : ℕ, a ≤ N ∧ b ≤ N ∧ p = ((a : K), (b : K))) ∧
    ∀ k, Splits (finiteClouds (twoCentres (K := K) N)) (prop2Set N t) k → t ≤ 2 * k := by
  have hd : ∀ ij ∈ Icc 1 t ×ˢ Icc 1 t, (ij.1 + ij.2) ∣ N + 1 := by
    intro ij h
    simp only [mem_product, mem_Icc] at h
    exact hdiv _ (by omega) (by omega)
  have hmem : ∀ ij ∈ Icc 1 t ×ˢ Icc 1 t, 1 ≤ ij.1 ∧ 1 ≤ ij.2 := by
    intro ij h; simp only [mem_product, mem_Icc] at h; omega
  -- the two slots of each point
  have hl0 : ∀ ij ∈ Icc 1 t ×ˢ Icc 1 t,
      pencilLine (twoCentres (K := K) N 0) (gridPt N ij.1 ij.2) = some (ij.1 : K) :=
    fun ij h => gridPt_line0 (hmem ij h).1 (hmem ij h).2 (hd ij h)
  have hl1 : ∀ ij ∈ Icc 1 t ×ˢ Icc 1 t,
      pencilLine (twoCentres (K := K) N 1) (gridPt N ij.1 ij.2) = some (-(ij.2 : K)) :=
    fun ij h => gridPt_line1 (hmem ij h).1 (hmem ij h).2 (hd ij h)
  have hcard : #(prop2Set (K := K) N t) = t ^ 2 := by
    rw [prop2Set, card_image_of_injOn, card_product, Nat.card_Icc, sq]
    · simp
    intro ij hij ij' hij' h
    have h0 := hl0 ij hij
    have h1 := hl1 ij hij
    simp only at h
    rw [h, hl0 ij' hij'] at h0
    rw [h, hl1 ij' hij'] at h1
    simp only [Option.some.injEq, neg_inj, Nat.cast_inj] at h0 h1
    exact Prod.ext h0.symm h1.symm
  refine ⟨hcard, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.1 hp
    obtain ⟨hi, hj⟩ := hmem _ hij
    have hdij := hd _ hij
    simp only at hi hj hdij
    have hM := Nat.mul_div_cancel' hdij
    have hq := q_pos hi hj hdij
    refine ⟨i * ((N + 1) / (i + j)) - 1, (N + 1) / (i + j) - 1, ?_, ?_, rfl⟩
    · have : i * ((N + 1) / (i + j)) ≤ (i + j) * ((N + 1) / (i + j)) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have : (N + 1) / (i + j) ≤ (i + j) * ((N + 1) / (i + j)) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
  · intro k hk
    set T : Finset (Fin 2 × Option K) :=
      ((Icc 1 t).image fun i : ℕ => ((0 : Fin 2), some (i : K))) ∪
      ((Icc 1 t).image fun j : ℕ => ((1 : Fin 2), some (-(j : K))))
    have htr : trapped (finiteClouds (twoCentres (K := K) N)) (prop2Set N t) T =
        prop2Set N t := by
      ext p
      simp only [trapped, mem_filter, and_iff_left_iff_imp]
      intro hp s hs
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.1 hp
      obtain ⟨_, hl⟩ := (mem_slots _).1 hs
      rcases s with ⟨c, ℓ⟩
      simp only [finiteClouds] at hl
      subst hl
      have hij' := mem_product.1 hij
      fin_cases c
      · refine mem_union_left _ (mem_image.2 ⟨i, hij'.1, ?_⟩)
        simp only [Fin.zero_eta, Fin.isValue]
        rw [hl0 _ hij]
      · refine mem_union_right _ (mem_image.2 ⟨j, hij'.2, ?_⟩)
        simp only [Fin.mk_one, Fin.isValue]
        rw [hl1 _ hij]
    have hT : #T ≤ 2 * t := by
      calc #T ≤ _ + _ := card_union_le _ _
        _ ≤ t + t := by
          gcongr
          · exact card_image_le.trans (by simp)
          · exact card_image_le.trans (by simp)
        _ = 2 * t := by ring
    have h := density_le_of_splits _ _ hk T
    rw [htr, hcard] at h
    have h2 : t * t ≤ k * (2 * t) := by rw [← sq]; exact h.trans (Nat.mul_le_mul_left _ hT)
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    have : t ≤ k * 2 := Nat.le_of_mul_le_mul_right (by linarith) ht
    omega

/-- The two-cloud load is unbounded on integer grids: for every `k` there are `N` and a
set of points of `{0, …, N}²` that no split between `(−1, −1)` and `(N, −1)` handles
with load `k`. (Take `t = 2k + 1` and `N + 1 = (2t)!`.) -/
theorem two_clouds_grid_unbounded (k : ℕ) :
    ∃ N : ℕ, ∃ F : Finset (K × K),
      (∀ p ∈ F, ∃ a b : ℕ, a ≤ N ∧ b ≤ N ∧ p = ((a : K), (b : K))) ∧
      ¬ Splits (finiteClouds (twoCentres (K := K) N)) F k := by
  set t := 2 * k + 1
  refine ⟨(2 * t).factorial - 1, prop2Set ((2 * t).factorial - 1) t, ?_⟩
  have hpos := Nat.factorial_pos (2 * t)
  have hdiv : ∀ d, 1 ≤ d → d ≤ 2 * t → d ∣ ((2 * t).factorial - 1) + 1 := by
    intro d h1 h2
    rw [Nat.sub_add_cancel hpos]
    exact Nat.dvd_factorial h1 h2
  obtain ⟨_, hgrid, hload⟩ := prop2_two_clouds (K := K) _ t hdiv
  refine ⟨hgrid, fun h => ?_⟩
  have := hload k h
  omega

end FiniteShadows
