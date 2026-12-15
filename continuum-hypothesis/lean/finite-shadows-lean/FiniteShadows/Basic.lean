import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Finite shadows of CH: Lemma 1 (Hall) and Theorem 4 (three clouds)

Lean-coverage target 5 (`LEAN-COVERAGE-CHECKLIST.md` §5). The paper statements are in
`FINITE-SHADOWS-OF-CH.md` §2 (Lemma 1) and §7 (Theorem 4).

## The finite model

A *cloud system* has centres indexed by `ι`. For each centre `i` and point `p`,
`line i p` is the line through `c_i` and `p`, and `ok i p` says that `p` may be given to
centre `i` (in the plane: `p ≠ c_i`). A pair `(i, ℓ)` is a *slot*. An assignment `a`
gives every point of a finite set `F` an allowed centre; its load is the largest number
of points of `F` that sit in one slot `(i, ℓ)` and are given to `i`. `Splits S F k` says
some assignment has load at most `k`, so the least load `k_m(F)` of the note is the least
`k` with `Splits S F k`.

## Results

* `splits_iff_density` (**Lemma 1**, Hall): `Splits S F k` iff every set of slots `T`
  satisfies `#{p ∈ F | every slot of p is in T} ≤ k * #T`. So the least load is the
  ceiling of the largest Hall density.
* `splits_of_two_pencils`: the upper bound of §7. If two of the centres separate the
  points of `F` (no two points share both lines; in the plane: `F` avoids the line
  `c₁c₂`), then `#F ≤ 4 k²` gives load `≤ k`, i.e. load `≤ ⌈√n / 2⌉`.
* `threeClouds K`: the plane `K × K` over a field with the three centres `∞_x` (vertical
  lines), `∞_y` (horizontal lines) and the origin `O` (lines through `O`). The lemmas
  `line0_eq_iff`, `line1_eq_iff`, `line2_eq_iff` check that the slots are the lines.
* `grid_splits_le` (**Theorem 4, lower bound**): the multiplicative grid
  `{(2^i, 2^j) : i, j < t}` has `t²` points, and every assignment to the three clouds
  has load `k` with `t² ≤ k (4t − 1)`.
* `three_clouds_theta_sqrt` (**Theorem 4**): over any field of characteristic zero
  (so over `ℝ`, `real_three_clouds_theta_sqrt`), every `n`-point set splits with load
  `k` whenever `n ≤ 4 k²`, and for `n ≥ 1` some `n`-point set needs `16 k² > n`.
  So `f₃(n) = Θ(√n)`, with `√n/4 < f₃(n) ≤ ⌈√n/2⌉`.

Not formalised here: the projective-invariance step that moves Theorem 4 from the frame
`(∞_x, ∞_y, O)` to every non-collinear triple of centres, and the script observation that
the grid load equals `⌈t²/(4t−1)⌉` exactly.
-/

open Finset

open scoped Classical

noncomputable section

namespace FiniteShadows

/-- A cloud system: `ok i p` says the point `p` may be given to centre `i`, and `line i p`
is the line through centre `i` and `p`. -/
structure Pencils (P ι L : Type*) where
  ok : ι → P → Prop
  line : ι → P → L

variable {P ι L : Type*}

/-- The slots of a point: the pairs `(i, line through c_i and p)` over the allowed `i`. -/
def slots [Fintype ι] (S : Pencils P ι L) (p : P) : Finset (ι × L) :=
  (univ.filter fun i => S.ok i p).image fun i => (i, S.line i p)

/-- The assignment `a` gives every point of `F` an allowed centre and puts at most `k`
points into each slot. -/
def LoadLE (S : Pencils P ι L) (F : Finset P) (a : P → ι) (k : ℕ) : Prop :=
  (∀ p ∈ F, S.ok (a p) p) ∧ ∀ i ℓ, #(F.filter fun p => a p = i ∧ S.line i p = ℓ) ≤ k

/-- `F` can be split among the clouds with load at most `k`. -/
def Splits (S : Pencils P ι L) (F : Finset P) (k : ℕ) : Prop :=
  ∃ a : P → ι, LoadLE S F a k

/-- The points of `F` all of whose slots lie in `T`. -/
def trapped [Fintype ι] (S : Pencils P ι L) (F : Finset P) (T : Finset (ι × L)) :
    Finset P :=
  F.filter fun p => slots S p ⊆ T

lemma mem_slots [Fintype ι] (S : Pencils P ι L) {p : P} {s : ι × L} :
    s ∈ slots S p ↔ S.ok s.1 p ∧ S.line s.1 p = s.2 := by
  rcases s with ⟨i, ℓ⟩
  simp only [slots, mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨hj, rfl⟩
  · rintro ⟨hi, hl⟩; exact ⟨i, hi, rfl, hl⟩

lemma splits_mono (S : Pencils P ι L) {F G : Finset P} (hFG : F ⊆ G) {k : ℕ}
    (h : Splits S G k) : Splits S F k := by
  obtain ⟨a, hok, hload⟩ := h
  refine ⟨a, fun p hp => hok p (hFG hp), fun i ℓ => le_trans ?_ (hload i ℓ)⟩
  exact card_le_card (filter_subset_filter _ hFG)

/-- The easy half of Lemma 1: a split with load `k` forces density at most `k`. -/
lemma density_le_of_splits [Fintype ι] (S : Pencils P ι L) (F : Finset P) {k : ℕ}
    (h : Splits S F k) (T : Finset (ι × L)) : #(trapped S F T) ≤ k * #T := by
  obtain ⟨a, hok, hload⟩ := h
  have hsub : trapped S F T ⊆
      T.biUnion fun s => F.filter fun p => a p = s.1 ∧ S.line s.1 p = s.2 := by
    intro p hp
    simp only [trapped, mem_filter] at hp
    have hs : (a p, S.line (a p) p) ∈ slots S p := (mem_slots S).2 ⟨hok p hp.1, rfl⟩
    exact mem_biUnion.2 ⟨_, hp.2 hs, mem_filter.2 ⟨hp.1, rfl, rfl⟩⟩
  calc #(trapped S F T) ≤ #(T.biUnion _) := card_le_card hsub
    _ ≤ #T * k := card_biUnion_le_card_mul _ _ _ fun s _ => hload s.1 s.2
    _ = k * #T := Nat.mul_comm _ _

/-- The hard half of Lemma 1, by Hall's marriage theorem on `k` copies of each slot. -/
lemma splits_of_density [Fintype ι] [Nonempty ι] (S : Pencils P ι L) (F : Finset P) (k : ℕ)
    (h : ∀ T : Finset (ι × L), #(trapped S F T) ≤ k * #T) : Splits S F k := by
  -- Hall data: each point of `F` may use any copy of any of its slots.
  let t : F → Finset ((ι × L) × Fin k) := fun x => slots S x.1 ×ˢ univ
  have hall : ∀ s : Finset F, #s ≤ #(s.biUnion t) := by
    intro s
    set N : Finset (ι × L) := s.biUnion fun x => slots S x.1 with hN
    have hU : s.biUnion t = N ×ˢ (univ : Finset (Fin k)) := by
      ext ⟨σ, c⟩
      simp only [t, hN, mem_biUnion, mem_product, mem_univ, and_true]
    have hA : s.map (Function.Embedding.subtype _) ⊆ trapped S F N := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hp
      refine mem_filter.2 ⟨x.2, fun σ hσ => ?_⟩
      exact mem_biUnion.2 ⟨x, hx, hσ⟩
    calc #s = #(s.map (Function.Embedding.subtype _)) := (card_map _).symm
      _ ≤ #(trapped S F N) := card_le_card hA
      _ ≤ k * #N := h N
      _ = #(s.biUnion t) := by rw [hU, card_product, card_univ, Fintype.card_fin, Nat.mul_comm]
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hf' : ∀ x : F, S.ok (f x).1.1 x.1 ∧ S.line (f x).1.1 x.1 = (f x).1.2 := fun x =>
    (mem_slots S).1 (mem_product.1 (hf x)).1
  let a : P → ι := fun p => if hp : p ∈ F then (f ⟨p, hp⟩).1.1 else Classical.arbitrary ι
  have ha : ∀ p (hp : p ∈ F), a p = (f ⟨p, hp⟩).1.1 := fun p hp => by simp [a, hp]
  refine ⟨a, fun p hp => ?_, fun i ℓ => ?_⟩
  · rw [ha p hp]; exact (hf' ⟨p, hp⟩).1
  · set G := F.filter fun p => a p = i ∧ S.line i p = ℓ with hG
    rcases G.eq_empty_or_nonempty with hE | ⟨p₀, hp₀⟩
    · rw [hE, card_empty]; exact Nat.zero_le _
    have hp₀F : p₀ ∈ F := (mem_filter.1 hp₀).1
    let g : P → Fin k := fun p => if hp : p ∈ F then (f ⟨p, hp⟩).2 else (f ⟨p₀, hp₀F⟩).2
    have hg : ∀ p (hp : p ∈ F), g p = (f ⟨p, hp⟩).2 := fun p hp => by simp [g, hp]
    calc #G ≤ #(univ : Finset (Fin k)) := by
          refine card_le_card_of_injOn g (fun _ _ => mem_coe.2 (mem_univ _)) ?_
          intro p hp q hq hpq
          have hp' := mem_filter.1 (mem_coe.1 hp)
          have hq' := mem_filter.1 (mem_coe.1 hq)
          rw [hg p hp'.1, hg q hq'.1] at hpq
          have e1p : (f ⟨p, hp'.1⟩).1.1 = i := (ha p hp'.1).symm.trans hp'.2.1
          have e1q : (f ⟨q, hq'.1⟩).1.1 = i := (ha q hq'.1).symm.trans hq'.2.1
          have ep := (hf' ⟨p, hp'.1⟩).2
          have eq := (hf' ⟨q, hq'.1⟩).2
          rw [e1p] at ep
          rw [e1q] at eq
          have h1 : (f ⟨p, hp'.1⟩).1 = (f ⟨q, hq'.1⟩).1 :=
            Prod.ext (e1p.trans e1q.symm) (ep.symm.trans (hp'.2.2.trans (hq'.2.2.symm.trans eq)))
          have := hinj (Prod.ext h1 hpq)
          exact congrArg Subtype.val this
      _ = k := by rw [card_univ, Fintype.card_fin]

/-- **Lemma 1 (Hall).** `F` splits with load `k` iff every set of slots `T` traps at most
`k * #T` points. Hence the least load is `⌈max_T #(trapped T) / #T⌉`. -/
theorem splits_iff_density [Fintype ι] [Nonempty ι] (S : Pencils P ι L) (F : Finset P)
    (k : ℕ) : Splits S F k ↔ ∀ T : Finset (ι × L), #(trapped S F T) ≤ k * #T :=
  ⟨fun h T => density_le_of_splits S F h T, splits_of_density S F k⟩

/-- The arithmetic step of the `⌈√n/2⌉` bound: an `a × b` grid of slots with `v = a + b`
holds at most `min (a b) n` points, and that is at most `k v` once `n ≤ 4 k²`. -/
lemma two_pencil_arith {A a b n k v : ℕ} (hab : A ≤ a * b) (hn : A ≤ n) (hk : n ≤ 4 * k ^ 2)
    (hv : a + b ≤ v) : A ≤ k * v := by
  rcases le_or_gt (a + b) (4 * k) with h | h
  · have h1 : 4 * (a * b) ≤ (a + b) * (a + b) := by
      nlinarith [sq_nonneg ((a : ℤ) - b)]
    have h2 : (a + b) * (a + b) ≤ 4 * k * (a + b) := Nat.mul_le_mul_right _ h
    have h3 : a * b ≤ k * (a + b) := by nlinarith
    calc A ≤ a * b := hab
      _ ≤ k * (a + b) := h3
      _ ≤ k * v := Nat.mul_le_mul_left _ hv
  · calc A ≤ n := hn
      _ ≤ 4 * k ^ 2 := hk
      _ = k * (4 * k) := by ring
      _ ≤ k * v := Nat.mul_le_mul_left _ (by omega)

/-- **Upper bound of §7, for any number of centres.** If two centres `i₁ ≠ i₂` may take
every point of `F`, and no two points of `F` share both their `i₁`-line and their
`i₂`-line, then `#F ≤ 4 k²` gives a split with load `≤ k`. -/
theorem splits_of_two_pencils [Fintype ι] [Nonempty ι] (S : Pencils P ι L) (F : Finset P)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (hok₁ : ∀ p ∈ F, S.ok i₁ p) (hok₂ : ∀ p ∈ F, S.ok i₂ p)
    (hsep : Set.InjOn (fun p => (S.line i₁ p, S.line i₂ p)) F) {k : ℕ}
    (hk : #F ≤ 4 * k ^ 2) : Splits S F k := by
  refine splits_of_density S F k fun T => ?_
  set A := trapped S F T
  set T₁ := T.filter fun s => s.1 = i₁
  set T₂ := T.filter fun s => s.1 = i₂
  have hA : #A ≤ #T₁ * #T₂ := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun p => ((i₁, S.line i₁ p), (i₂, S.line i₂ p)))
      (fun p hp => ?_) ?_
    · have hp' := mem_filter.1 (mem_coe.1 hp)
      have h1 := hp'.2 ((mem_slots S (s := (i₁, S.line i₁ p))).2 ⟨hok₁ p hp'.1, rfl⟩)
      have h2 := hp'.2 ((mem_slots S (s := (i₂, S.line i₂ p))).2 ⟨hok₂ p hp'.1, rfl⟩)
      exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨h1, rfl⟩, mem_filter.2 ⟨h2, rfl⟩⟩)
    · intro p hp q hq hpq
      have hp' := (mem_filter.1 (mem_coe.1 hp)).1
      have hq' := (mem_filter.1 (mem_coe.1 hq)).1
      simp only [Prod.mk.injEq, true_and] at hpq
      exact hsep hp' hq' (Prod.ext hpq.1 hpq.2)
  have hT : #T₁ + #T₂ ≤ #T := by
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    · rw [disjoint_filter]; intro s _ h1 h2; exact hne (h1.symm.trans h2)
  exact two_pencil_arith hA (card_le_card (filter_subset _ _)) hk hT

/-! ## The plane with centres `∞_x`, `∞_y` and `O` -/

section Plane

variable (K : Type*) [Field K]

/-- The line through the centre `i` and the point `p`. Centre `0` is `∞_x`: its lines are
the vertical lines, named by `x`. Centre `1` is `∞_y`: horizontal lines, named by `y`.
Centre `2` is the origin: the line `x = 0` is `none`, and the line `y = r x` is `some r`. -/
def line3 (i : Fin 3) (p : K × K) : Option K :=
  if i = 0 then some p.1 else if i = 1 then some p.2 else
    if p.1 = 0 then none else some (p.2 / p.1)

/-- The three clouds `∞_x`, `∞_y`, `O`. A point may go to `O` only if it is not `O`. -/
def threeClouds : Pencils (K × K) (Fin 3) (Option K) where
  ok i p := i ≠ 2 ∨ p ≠ 0
  line := line3 K

variable {K}

lemma line0_eq_iff (p q : K × K) : line3 K 0 p = line3 K 0 q ↔ p.1 = q.1 := by
  simp [line3]

lemma line1_eq_iff (p q : K × K) : line3 K 1 p = line3 K 1 q ↔ p.2 = q.2 := by
  simp [line3]

/-- Faithfulness of the third pencil: two points other than `O` get the same slot of `O`
iff they lie on one line through `O`. -/
lemma line2_eq_iff {p q : K × K} (hp : p ≠ 0) (hq : q ≠ 0) :
    line3 K 2 p = line3 K 2 q ↔ ∃ c : K, c ≠ 0 ∧ q = c • p := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, w⟩
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [line3, h20, h21, if_false]
  constructor
  · intro h
    by_cases hx : x = 0
    · by_cases hu : u = 0
      · have hy : y ≠ 0 := fun hy => hp (by simp [hx, hy])
        have hw : w ≠ 0 := fun hw => hq (by simp [hu, hw])
        refine ⟨w / y, div_ne_zero hw hy, ?_⟩
        simp [hx, hu, Prod.smul_mk, hy]
      · simp [hx, hu] at h
    · by_cases hu : u = 0
      · simp [hx, hu] at h
      · simp only [hx, hu, if_false, Option.some.injEq] at h
        refine ⟨u / x, div_ne_zero hu hx, ?_⟩
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
        refine ⟨by field_simp, ?_⟩
        field_simp at h ⊢
        linear_combination -h
  · rintro ⟨c, hc, hcq⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hcq
    obtain ⟨rfl, rfl⟩ := hcq
    by_cases hx : x = 0
    · simp [hx]
    · have : c * x ≠ 0 := mul_ne_zero hc hx
      simp only [hx, this, if_false, Option.some.injEq]
      field_simp

/-- **Theorem 4, upper bound.** Every finite `F ⊆ K²` with `#F ≤ 4 k²` splits among the
three clouds with load `≤ k`. Only the two centres at infinity are used. -/
theorem three_clouds_upper (F : Finset (K × K)) {k : ℕ} (hk : #F ≤ 4 * k ^ 2) :
    Splits (threeClouds K) F k := by
  refine splits_of_two_pencils (threeClouds K) F (i₁ := 0) (i₂ := 1) (by decide)
    (fun p _ => Or.inl (by decide)) (fun p _ => Or.inl (by decide)) ?_ hk
  intro p _ q _ h
  simp only [threeClouds, Prod.mk.injEq, line0_eq_iff, line1_eq_iff] at h
  exact Prod.ext h.1 h.2

variable [CharZero K]

/-- The multiplicative grid `{(2^i, 2^j) : i, j < t}`. -/
def grid (t : ℕ) : Finset (K × K) :=
  (range t ×ˢ range t).image fun ij => ((2 : K) ^ ij.1, (2 : K) ^ ij.2)

lemma two_pow_injective : Function.Injective fun i : ℕ => (2 : K) ^ i := by
  intro i j h
  have h' : ((2 ^ i : ℕ) : K) = ((2 ^ j : ℕ) : K) := by push_cast; exact h
  exact Nat.pow_right_injective (le_refl 2) (Nat.cast_injective h')

lemma card_grid (t : ℕ) : #(grid (K := K) t) = t ^ 2 := by
  rw [grid, card_image_of_injective, card_product, card_range, sq]
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (two_pow_injective h.1) (two_pow_injective h.2)

/-- All slots used by the grid lie among `t` vertical, `t` horizontal and `2t − 1`
ratio lines. -/
lemma grid_slots_subset (t : ℕ) (p : K × K) (hp : p ∈ grid t) :
    slots (threeClouds K) p ⊆
      ((range t).image fun i => ((0 : Fin 3), some ((2 : K) ^ i))) ∪
      ((range t).image fun j => ((1 : Fin 3), some ((2 : K) ^ j))) ∪
      ((Icc (-((t : ℤ) - 1)) ((t : ℤ) - 1)).image fun d => ((2 : Fin 3), some ((2 : K) ^ d))) := by
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.1 hp
  obtain ⟨hi, hj⟩ := mem_product.1 hij
  rw [mem_range] at hi hj
  intro s hs
  obtain ⟨_, hl⟩ := (mem_slots _).1 hs
  rcases s with ⟨c, ℓ⟩
  simp only at hl
  subst hl
  fin_cases c
  · refine mem_union_left _ (mem_union_left _ (mem_image.2 ⟨i, mem_range.2 hi, ?_⟩))
    simp [threeClouds, line3]
  · refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨j, mem_range.2 hj, ?_⟩))
    simp [threeClouds, line3]
  · refine mem_union_right _ (mem_image.2 ⟨(j : ℤ) - i, mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩)
    have h2 : (2 : K) ^ i ≠ 0 := pow_ne_zero _ two_ne_zero
    simp only [threeClouds, line3, Fin.reduceFinMk, Fin.isValue, h2, if_false]
    simp only [show ((2 : Fin 3) = 0) = False from by decide,
      show ((2 : Fin 3) = 1) = False from by decide, if_false, Prod.mk.injEq, true_and,
      Option.some.injEq]
    rw [zpow_sub₀ (two_ne_zero), zpow_natCast, zpow_natCast]

/-- **Theorem 4, lower bound.** Any split of the `t × t` multiplicative grid among the three
clouds has load `k` with `t² ≤ k (4t − 1)`, so load `≥ ⌈t² / (4t − 1)⌉ > t/4`. -/
theorem grid_splits_le (t : ℕ) {k : ℕ} (h : Splits (threeClouds K) (grid t) k) :
    t ^ 2 ≤ k * (4 * t - 1) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  set T := ((range t).image fun i => ((0 : Fin 3), some ((2 : K) ^ i))) ∪
      ((range t).image fun j => ((1 : Fin 3), some ((2 : K) ^ j))) ∪
      ((Icc (-((t : ℤ) - 1)) ((t : ℤ) - 1)).image fun d => ((2 : Fin 3), some ((2 : K) ^ d)))
  have htr : trapped (threeClouds K) (grid t) T = grid t := by
    ext p
    simp only [trapped, mem_filter]
    exact ⟨fun h => h.1, fun hp => ⟨hp, grid_slots_subset t p hp⟩⟩
  have hT : #T ≤ 4 * t - 1 := by
    have hI : #(Icc (-((t : ℤ) - 1)) ((t : ℤ) - 1)) = 2 * t - 1 := by
      rw [Int.card_Icc]; omega
    calc #T ≤ #((range t).image fun i => ((0 : Fin 3), some ((2 : K) ^ i))) +
          #((range t).image fun j => ((1 : Fin 3), some ((2 : K) ^ j))) +
          #((Icc (-((t : ℤ) - 1)) ((t : ℤ) - 1)).image
            fun d => ((2 : Fin 3), some ((2 : K) ^ d))) :=
          (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ ≤ t + t + (2 * t - 1) := by
          gcongr
          · exact card_image_le.trans (card_range t).le
          · exact card_image_le.trans (card_range t).le
          · exact card_image_le.trans hI.le
      _ = 4 * t - 1 := by omega
  have := density_le_of_splits (threeClouds K) (grid t) h T
  rw [htr, card_grid] at this
  exact this.trans (Nat.mul_le_mul_left _ hT)

/-- **Theorem 4 (three clouds), `f₃(n) = Θ(√n)`.** Over any field of characteristic zero:
(a) every `n`-point set splits among `∞_x, ∞_y, O` with load `k` as soon as `n ≤ 4 k²`;
(b) for `n ≥ 1` there is an `n`-point set (a multiplicative grid plus extra points) for
which every split has load `k` with `n < 16 k²`. So `√n / 4 < f₃(n) ≤ ⌈√n / 2⌉`. -/
theorem three_clouds_theta_sqrt (n : ℕ) :
    (∀ F : Finset (K × K), #F = n → ∀ k : ℕ, n ≤ 4 * k ^ 2 → Splits (threeClouds K) F k) ∧
    (0 < n → ∃ F : Finset (K × K), #F = n ∧
      ∀ k : ℕ, Splits (threeClouds K) F k → n < 16 * k ^ 2) := by
  refine ⟨fun F hF k hk => three_clouds_upper F (hF ▸ hk), fun hn => ?_⟩
  set t := Nat.sqrt n
  have ht2 : t ^ 2 ≤ n := Nat.sqrt_le' n
  have hlt : n < (t + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have ht : 0 < t := Nat.sqrt_pos.2 hn
  obtain ⟨F, hsub, hF⟩ := Infinite.exists_superset_card_eq (grid (K := K) t) n
    (by rw [card_grid]; exact ht2)
  refine ⟨F, hF, fun k hk => ?_⟩
  have h := grid_splits_le t (splits_mono _ hsub hk)
  have h4 : t < 4 * k := by
    by_contra hc
    push Not at hc
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp at h; omega
    have e : k * (4 * t - 1) + k = k * (4 * t) := by
      rw [← Nat.mul_succ]; congr 1; omega
    have : k * (4 * t) ≤ t * t := by nlinarith
    nlinarith
  have h5 : t + 1 ≤ 4 * k := h4
  calc n < (t + 1) ^ 2 := hlt
    _ ≤ (4 * k) ^ 2 := Nat.pow_le_pow_left h5 2
    _ = 16 * k ^ 2 := by ring

end Plane

/-- **Theorem 4 over `ℝ`.** -/
theorem real_three_clouds_theta_sqrt (n : ℕ) :
    (∀ F : Finset (ℝ × ℝ), #F = n → ∀ k : ℕ, n ≤ 4 * k ^ 2 → Splits (threeClouds ℝ) F k) ∧
    (0 < n → ∃ F : Finset (ℝ × ℝ), #F = n ∧
      ∀ k : ℕ, Splits (threeClouds ℝ) F k → n < 16 * k ^ 2) :=
  three_clouds_theta_sqrt n

end FiniteShadows
