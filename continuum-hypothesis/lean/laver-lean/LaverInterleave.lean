import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.List.Infix
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.GetD

/-!
# Laver interleaving: Lemma 1 of LAVER-COMPLEMENTATION.md

For `x : ℕ → ℕ` put `b_n(x) = n + max(x(0), …, x(n))` and
`F(x) = ⋃_j [b_{2j}(x), b_{2j+1}(x))`.

**Lemma 1 (interleaving).** Every Laver tree `T` has branches `x, y` with
`F(x) ∩ F(y)` finite, and branches `x', y'` with `F(x') ∪ F(y')` cofinite.
Hence for every nonprincipal ultrafilter `U` on `ℕ`, no Laver tree has all
its branches in `A_U = {x : F(x) ∈ U}`, and none has all its branches
outside `A_U`.

A Laver tree here is a set of finite sequences closed under initial
segments, with a stem in it, such that every node extending the stem has
infinitely many immediate successors. A branch is an `x` all of whose
finite initial segments are in the tree. Rigidity (disjoint successor sets)
is allowed and not used. No hypothesis is left unproved.
-/

set_option autoImplicit false

open Set Filter

namespace LaverInterleave

/-! ## The coding -/

/-- `b_n(x) = n + max(x(0), …, x(n))`. -/
def b (x : ℕ → ℕ) (n : ℕ) : ℕ := n + (Finset.range (n + 1)).sup x

/-- `F(x) = ⋃_j [b_{2j}(x), b_{2j+1}(x))`. -/
def F (x : ℕ → ℕ) : Set ℕ := {m | ∃ j, b x (2 * j) ≤ m ∧ m < b x (2 * j + 1)}

theorem b_lt_succ (x : ℕ → ℕ) (n : ℕ) : b x n < b x (n + 1) := by
  unfold b
  have : (Finset.range (n + 1)).sup x ≤ (Finset.range (n + 1 + 1)).sup x :=
    Finset.sup_mono (Finset.range_subset_range.mpr (by omega))
  omega

theorem b_strictMono (x : ℕ → ℕ) : StrictMono (b x) :=
  strictMono_nat_of_lt_succ (b_lt_succ x)

theorem b_mono (x : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) : b x m ≤ b x n :=
  (b_strictMono x).monotone h

/-- If `x n` is the largest of `x 0, …, x n`, then `b_n(x) = n + x n`. -/
theorem b_eq_of_max (x : ℕ → ℕ) (n : ℕ) (h : ∀ i ≤ n, x i ≤ x n) : b x n = n + x n := by
  unfold b
  congr 1
  apply le_antisymm
  · exact Finset.sup_le (fun i hi => h i (by simpa [Nat.lt_succ_iff] using hi))
  · exact Finset.le_sup (f := x) (by simp)

/-! ## Interval arithmetic for the two patterns -/

/-- **Almost disjoint.** If from an even index `K` on the boundaries
interleave as `a_{2j} < a_{2j+1} < c_{2j} < c_{2j+1} < a_{2j+2}`, then
`F(x) ∩ F(y)` is finite. -/
theorem inter_finite_of_pattern (x y : ℕ → ℕ) (K r : ℕ) (hr : K = 2 * r)
    (h1 : ∀ j, K ≤ 2 * j → b x (2 * j + 1) < b y (2 * j))
    (h2 : ∀ j, K ≤ 2 * j → b y (2 * j + 1) < b x (2 * j + 2)) :
    (F x ∩ F y).Finite := by
  apply (Set.finite_lt_nat (b x K + b y K)).subset
  rintro m ⟨⟨j, hj1, hj2⟩, ⟨j', hj1', hj2'⟩⟩
  by_contra hm
  simp only [Set.mem_setOf_eq, not_lt] at hm
  -- both interval indices are at least K
  have hjK : K ≤ 2 * j := by
    by_contra hlt
    have : b x (2 * j + 1) ≤ b x K := b_mono x (by omega)
    omega
  have hjK' : K ≤ 2 * j' := by
    by_contra hlt
    have : b y (2 * j' + 1) ≤ b y K := b_mono y (by omega)
    omega
  rcases le_or_gt j j' with hle | hlt
  · have : b y (2 * j) ≤ b y (2 * j') := b_mono y (by omega)
    have := h1 j hjK
    omega
  · have : b x (2 * j' + 2) ≤ b x (2 * j) := b_mono x (by omega)
    have := h2 j' hjK'
    omega

/-- **Almost covering.** If from an even index `K` on
`a_{2j} < c_{2j} < a_{2j+1}` and `a_{2j+2} < c_{2j+1}`, then
`F(x) ∪ F(y) ⊇ [a_K, ∞)`, so it is cofinite. -/
theorem union_cofinite_of_pattern (x y : ℕ → ℕ) (K r : ℕ) (hr : K = 2 * r)
    (h1 : ∀ j, K ≤ 2 * j → b y (2 * j) < b x (2 * j + 1))
    (h2 : ∀ j, K ≤ 2 * j → b x (2 * j + 2) < b y (2 * j + 1)) :
    (F x ∪ F y)ᶜ.Finite := by
  apply (Set.finite_lt_nat (b x K)).subset
  intro m hm
  simp only [Set.mem_setOf_eq]
  by_contra hge
  simp only [not_lt] at hge
  apply hm
  -- claim: for every j ≥ r, if m < b x (2j+1) then m ∈ F x ∪ F y
  have claim : ∀ d, m < b x (2 * (r + d) + 1) → m ∈ F x ∪ F y := by
    intro d
    induction d with
    | zero =>
      intro hlt
      left
      exact ⟨r, by rw [show 2 * r = K by omega]; exact hge, by simpa using hlt⟩
    | succ d ih =>
      intro hlt
      by_cases hA : b x (2 * (r + d + 1)) ≤ m
      · left; exact ⟨r + d + 1, hA, by simpa [Nat.add_assoc] using hlt⟩
      · simp only [not_le] at hA
        have e2 := h2 (r + d) (by omega)
        rw [show 2 * (r + d) + 2 = 2 * (r + d + 1) by omega] at e2
        by_cases hC : b y (2 * (r + d)) ≤ m
        · right; exact ⟨r + d, hC, by omega⟩
        · simp only [not_le] at hC
          have e1 := h1 (r + d) (by omega)
          exact ih (by omega)
  obtain ⟨d, hd⟩ : ∃ d, m < b x (2 * (r + d) + 1) := by
    refine ⟨m, ?_⟩
    unfold b; omega
  exact claim d hd

/-- A nonprincipal ultrafilter contains no finite set. -/
theorem not_mem_of_finite (U : Ultrafilter ℕ) (hU : ↑U ≤ (cofinite : Filter ℕ))
    {s : Set ℕ} (hs : s.Finite) : s ∉ U := by
  intro hmem
  have : sᶜ ∈ (cofinite : Filter ℕ) := by simpa [mem_cofinite] using hs
  exact Ultrafilter.compl_notMem_iff.mpr hmem (hU this)

/-! ## Laver trees and the two-branch construction -/

/-- A Laver tree: closed under initial segments, with a stem, and every node
extending the stem has infinitely many immediate successors. -/
structure LaverTree where
  mem : List ℕ → Prop
  stem : List ℕ
  stem_mem : mem stem
  prefix_closed : ∀ u v, mem v → u <+: v → mem u
  succ_infinite : ∀ u, mem u → stem <+: u → {n | mem (u ++ [n])}.Infinite

/-- The first `n` values of `x`. -/
def pre (x : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).map x

/-- `x` is a branch of `T`. -/
def IsBranch (T : LaverTree) (x : ℕ → ℕ) : Prop := ∀ n, T.mem (pre x n)

namespace LaverTree

variable (T : LaverTree)

/-- A successor of `u` above `B` (any value off the tree). -/
noncomputable def pick (u : List ℕ) (B : ℕ) : ℕ := by
  classical
  exact if h : T.mem u ∧ T.stem <+: u then
    Classical.choose (Set.Infinite.exists_gt (T.succ_infinite u h.1 h.2) B) else 0

theorem pick_spec (u : List ℕ) (B : ℕ) (hu : T.mem u) (hs : T.stem <+: u) :
    T.mem (u ++ [T.pick u B]) ∧ B < T.pick u B := by
  have h : T.mem u ∧ T.stem <+: u := ⟨hu, hs⟩
  have := Classical.choose_spec (Set.Infinite.exists_gt (T.succ_infinite u h.1 h.2) B)
  simp only [pick, dif_pos h]
  exact ⟨this.1, this.2⟩

end LaverTree

/-- A construction state: the two branches built so far and a bound above
every value used. -/
structure St where
  u : List ℕ
  w : List ℕ
  B : ℕ

/-- The invariant. -/
def Good (T : LaverTree) (s : St) : Prop :=
  T.mem s.u ∧ T.mem s.w ∧ T.stem <+: s.u ∧ T.stem <+: s.w ∧
    s.u.length = s.w.length ∧ (∀ a ∈ s.u, a ≤ s.B) ∧ (∀ a ∈ s.w, a ≤ s.B)

/-- Choose `x(L)` then `y(L)`. -/
noncomputable def single (T : LaverTree) (s : St) : St :=
  let v1 := T.pick s.u (s.B + 1)
  let v2 := T.pick s.w (v1 + 1)
  ⟨s.u ++ [v1], s.w ++ [v2], v2⟩

/-- Choose `x(L), x(L+1), y(L), y(L+1)` in that order. -/
noncomputable def pair (T : LaverTree) (s : St) : St :=
  let v1 := T.pick s.u (s.B + 1)
  let v2 := T.pick (s.u ++ [v1]) (v1 + 1)
  let v3 := T.pick s.w (v2 + 1)
  let v4 := T.pick (s.w ++ [v3]) (v3 + 1)
  ⟨s.u ++ [v1] ++ [v2], s.w ++ [v3] ++ [v4], v4⟩

variable {T : LaverTree}

theorem good_extend {l : List ℕ} {B : ℕ} (hl : T.mem l) (hs : T.stem <+: l) (hB : ∀ a ∈ l, a ≤ B) :
    T.mem (l ++ [T.pick l B]) ∧ T.stem <+: l ++ [T.pick l B] ∧ B < T.pick l B ∧
      (∀ a ∈ l ++ [T.pick l B], a ≤ T.pick l B) := by
  obtain ⟨h1, h2⟩ := T.pick_spec l B hl hs
  refine ⟨h1, hs.trans (List.prefix_append _ _), h2, ?_⟩
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact (hB a h).trans h2.le
  · simp at h; omega

/-- What `single` does: two new values, `B + 1 < v₁`, `v₁ + 1 < v₂`. -/
theorem single_spec (s : St) (hs : Good T s) :
    Good T (single T s) ∧ (single T s).u = s.u ++ [T.pick s.u (s.B + 1)] ∧
      (single T s).w = s.w ++ [T.pick s.w (T.pick s.u (s.B + 1) + 1)] ∧
      (single T s).B = T.pick s.w (T.pick s.u (s.B + 1) + 1) ∧
      s.B + 1 < T.pick s.u (s.B + 1) ∧
      T.pick s.u (s.B + 1) + 1 < T.pick s.w (T.pick s.u (s.B + 1) + 1) := by
  obtain ⟨mu, mw, su, sw, hlen, bu, bw⟩ := hs
  have e1 := good_extend (B := s.B + 1) mu su (fun a ha => (bu a ha).trans (by omega))
  set v1 := T.pick s.u (s.B + 1)
  have e2 := good_extend (B := v1 + 1) mw sw (fun a ha => (bw a ha).trans (by omega))
  set v2 := T.pick s.w (v1 + 1)
  refine ⟨⟨e1.1, e2.1, e1.2.1, e2.2.1, by simp [single, hlen], ?_, e2.2.2.2⟩,
    rfl, rfl, rfl, e1.2.2.1, e2.2.2.1⟩
  show ∀ a ∈ s.u ++ [v1], a ≤ v2
  intro a ha
  have := e2.2.2.1
  exact (e1.2.2.2 a ha).trans (by omega)

/-- What `pair` does: four new values, each more than one above the last. -/
theorem pair_spec (s : St) (hs : Good T s) :
    ∃ v1 v2 v3 v4 : ℕ, Good T (pair T s) ∧ (pair T s).u = s.u ++ [v1] ++ [v2] ∧
      (pair T s).w = s.w ++ [v3] ++ [v4] ∧ (pair T s).B = v4 ∧
      s.B + 1 < v1 ∧ v1 + 1 < v2 ∧ v2 + 1 < v3 ∧ v3 + 1 < v4 := by
  obtain ⟨mu, mw, su, sw, hlen, bu, bw⟩ := hs
  have e1 := good_extend (B := s.B + 1) mu su (fun a ha => (bu a ha).trans (by omega))
  set v1 := T.pick s.u (s.B + 1)
  have e2 := good_extend (B := v1 + 1) e1.1 e1.2.1 (fun a ha => (e1.2.2.2 a ha).trans (by omega))
  set v2 := T.pick (s.u ++ [v1]) (v1 + 1)
  have e3 := good_extend (B := v2 + 1) mw sw (fun a ha => (bw a ha).trans (by omega))
  set v3 := T.pick s.w (v2 + 1)
  have e4 := good_extend (B := v3 + 1) e3.1 e3.2.1 (fun a ha => (e3.2.2.2 a ha).trans (by omega))
  set v4 := T.pick (s.w ++ [v3]) (v3 + 1)
  refine ⟨v1, v2, v3, v4, ⟨e2.1, e4.1, e2.2.1, e4.2.1, by simp [pair, hlen], ?_, e4.2.2.2⟩,
    rfl, rfl, rfl, e1.2.2.1, e2.2.2.1, e3.2.2.1, e4.2.2.1⟩
  show ∀ a ∈ s.u ++ [v1] ++ [v2], a ≤ v4
  intro a ha
  have := e3.2.2.1
  have := e4.2.2.1
  exact (e2.2.2.2 a ha).trans (by omega)

/-! ### Branches from a growing sequence of nodes -/

theorem pre_succ (x : ℕ → ℕ) (n : ℕ) : pre x (n + 1) = pre x n ++ [x n] := by
  simp [pre, List.range_succ]

theorem pre_length (x : ℕ → ℕ) (n : ℕ) : (pre x n).length = n := by simp [pre]

theorem pre_prefix (x : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) : pre x n <+: pre x m := by
  induction m with
  | zero => rw [Nat.le_zero.mp h]
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with hlt | hge
    · exact (ih (by omega)).trans (by rw [pre_succ]; exact List.prefix_append _ _)
    · rw [Nat.le_antisymm h hge]

theorem getD_of_prefix {u v : List ℕ} (h : u <+: v) {n : ℕ} (hn : n < u.length) :
    u.getD n 0 = v.getD n 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hn]

/-- A growing sequence of nodes. -/
structure Grow (T : LaverTree) (l : ℕ → List ℕ) : Prop where
  mem : ∀ i, T.mem (l i)
  step : ∀ i, l i <+: l (i + 1)
  len : ∀ i, i ≤ (l i).length

/-- The branch through a growing sequence of nodes. -/
def lim (l : ℕ → List ℕ) (n : ℕ) : ℕ := (l (n + 1)).getD n 0

theorem Grow.mono {l : ℕ → List ℕ} (hl : Grow T l) {i j : ℕ} (h : i ≤ j) : l i <+: l j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact (ih (by omega)).trans (hl.step j)
    · rw [Nat.le_antisymm h hge]

theorem Grow.lim_eq {l : ℕ → List ℕ} (hl : Grow T l) (i n : ℕ) (hn : n < (l i).length) :
    lim l n = (l i).getD n 0 := by
  unfold lim
  rcases Nat.le_total (n + 1) i with h | h
  · exact getD_of_prefix (hl.mono h) (by have := hl.len (n + 1); omega)
  · exact (getD_of_prefix (hl.mono h) hn).symm

theorem Grow.pre_lim {l : ℕ → List ℕ} (hl : Grow T l) (i : ℕ) :
    pre (lim l) (l i).length = l i := by
  apply List.ext_getElem (pre_length _ _)
  intro n h1 h2
  simp only [pre, List.getElem_map, List.getElem_range]
  rw [hl.lim_eq i n h2, List.getD_eq_getElem _ _ h2]

theorem Grow.isBranch {l : ℕ → List ℕ} (hl : Grow T l) : IsBranch T (lim l) := by
  intro n
  apply T.prefix_closed _ (l n) (hl.mem n)
  rw [← hl.pre_lim n]
  exact pre_prefix _ (hl.len n)

theorem Grow.lim_mem {l : ℕ → List ℕ} (hl : Grow T l) (i n : ℕ) (hn : n < (l i).length) :
    lim l n ∈ l i := by
  rw [hl.lim_eq i n hn, List.getD_eq_getElem _ _ hn]
  exact List.getElem_mem hn

theorem getD_two (l : List ℕ) (p q : ℕ) :
    (l ++ [p] ++ [q]).getD l.length 0 = p ∧ (l ++ [p] ++ [q]).getD (l.length + 1) 0 = q := by
  constructor <;> simp [List.getD_eq_getElem?_getD]

theorem getD_one (l : List ℕ) (p : ℕ) : (l ++ [p]).getD l.length 0 = p := by
  simp [List.getD_eq_getElem?_getD]

/-! ### Iterating `pair` -/

section Iterate

variable (T)

/-- `pair` applied `i` times. -/
noncomputable def P (s0 : St) (i : ℕ) : St := (pair T)^[i] s0

variable {T} {s0 : St}

theorem P_succ (i : ℕ) : P T s0 (i + 1) = pair T (P T s0 i) :=
  Function.iterate_succ_apply' _ _ _

theorem P_good (h : Good T s0) : ∀ i, Good T (P T s0 i)
  | 0 => h
  | i + 1 => by
    rw [P_succ]
    obtain ⟨_, _, _, _, hg, _⟩ := pair_spec (P T s0 i) (P_good h i)
    exact hg

theorem P_len (h : Good T s0) : ∀ i, (P T s0 i).u.length = s0.u.length + 2 * i ∧
    (P T s0 i).w.length = s0.u.length + 2 * i
  | 0 => ⟨rfl, h.2.2.2.2.1.symm⟩
  | i + 1 => by
    rw [P_succ]
    obtain ⟨_, _, _, _, _, hu, hw, _⟩ := pair_spec (P T s0 i) (P_good h i)
    have := P_len h i
    rw [hu, hw]
    simp only [List.length_append, List.length_singleton]
    omega

theorem P_grow_u (h : Good T s0) : Grow T (fun i => (P T s0 i).u) where
  mem i := (P_good h i).1
  step i := by
    rw [P_succ]
    obtain ⟨_, _, _, _, _, hu, _⟩ := pair_spec (P T s0 i) (P_good h i)
    rw [hu, List.append_assoc]
    exact List.prefix_append _ _
  len i := by have := (P_len h i).1; omega

theorem P_grow_w (h : Good T s0) : Grow T (fun i => (P T s0 i).w) where
  mem i := (P_good h i).2.1
  step i := by
    rw [P_succ]
    obtain ⟨_, _, _, _, _, _, hw, _⟩ := pair_spec (P T s0 i) (P_good h i)
    rw [hw, List.append_assoc]
    exact List.prefix_append _ _
  len i := by have := (P_len h i).2; omega

variable (T s0)

/-- The two branches built by iterating `pair` from `s0`. -/
noncomputable def X : ℕ → ℕ := lim (fun i => (P T s0 i).u)
noncomputable def Y : ℕ → ℕ := lim (fun i => (P T s0 i).w)

variable {T s0}

/-- Stage `i` of the construction, at `L = |s0| + 2i`. -/
theorem stage (h : Good T s0) (i : ℕ) :
    (P T s0 i).B + 1 < X T s0 (s0.u.length + 2 * i) ∧
    X T s0 (s0.u.length + 2 * i) + 1 < X T s0 (s0.u.length + 2 * i + 1) ∧
    X T s0 (s0.u.length + 2 * i + 1) + 1 < Y T s0 (s0.u.length + 2 * i) ∧
    Y T s0 (s0.u.length + 2 * i) + 1 < Y T s0 (s0.u.length + 2 * i + 1) ∧
    (P T s0 (i + 1)).B = Y T s0 (s0.u.length + 2 * i + 1) := by
  obtain ⟨v1, v2, v3, v4, _, hu, hw, hB, h1, h2, h3, h4⟩ := pair_spec (P T s0 i) (P_good h i)
  have hl := P_len h i
  have gu := P_grow_u h
  have gw := P_grow_w h
  have xu : (P T s0 (i + 1)).u = (P T s0 i).u ++ [v1] ++ [v2] := by rw [P_succ]; exact hu
  have yw : (P T s0 (i + 1)).w = (P T s0 i).w ++ [v3] ++ [v4] := by rw [P_succ]; exact hw
  have lu : ((P T s0 (i + 1)).u).length = s0.u.length + 2 * i + 2 := by
    rw [xu]; simp [hl.1]
  have lw : ((P T s0 (i + 1)).w).length = s0.u.length + 2 * i + 2 := by
    rw [yw]; simp [hl.2]
  have ex0 : X T s0 (s0.u.length + 2 * i) = v1 := by
    unfold X; rw [gu.lim_eq (i + 1) _ (by omega), xu, ← hl.1]; exact (getD_two _ _ _).1
  have ex1 : X T s0 (s0.u.length + 2 * i + 1) = v2 := by
    unfold X; rw [gu.lim_eq (i + 1) _ (by omega), xu, ← hl.1]; exact (getD_two _ _ _).2
  have ey0 : Y T s0 (s0.u.length + 2 * i) = v3 := by
    unfold Y; rw [gw.lim_eq (i + 1) _ (by omega), yw, ← hl.2]; exact (getD_two _ _ _).1
  have ey1 : Y T s0 (s0.u.length + 2 * i + 1) = v4 := by
    unfold Y; rw [gw.lim_eq (i + 1) _ (by omega), yw, ← hl.2]; exact (getD_two _ _ _).2
  have hB' : (P T s0 (i + 1)).B = v4 := by rw [P_succ]; exact hB
  rw [ex0, ex1, ey0, ey1, hB']
  exact ⟨h1, h2, h3, h4, rfl⟩

/-- Every value before stage `i` is at most the stage-`i` bound. -/
theorem below (h : Good T s0) (i k : ℕ) (hk : k < s0.u.length + 2 * i) :
    X T s0 k ≤ (P T s0 i).B ∧ Y T s0 k ≤ (P T s0 i).B := by
  have hl := P_len h i
  have hg := P_good h i
  exact ⟨hg.2.2.2.2.2.1 _ ((P_grow_u h).lim_mem i k (by omega)),
    hg.2.2.2.2.2.2 _ ((P_grow_w h).lim_mem i k (by omega))⟩

/-- From `|s0|` on, each value is the largest so far. -/
theorem X_max (h : Good T s0) (n : ℕ) (hn : s0.u.length ≤ n) (k : ℕ) (hk : k ≤ n) :
    X T s0 k ≤ X T s0 n ∧ Y T s0 k ≤ Y T s0 n := by
  obtain ⟨i, e, he, rfl⟩ : ∃ i e, e < 2 ∧ n = s0.u.length + 2 * i + e :=
    ⟨(n - s0.u.length) / 2, (n - s0.u.length) % 2, Nat.mod_lt _ (by omega), by omega⟩
  have st := stage h i
  obtain ⟨s1, s2, s3, s4, -⟩ := st
  rcases Nat.lt_or_ge k (s0.u.length + 2 * i) with hlt | hge
  · obtain ⟨b1, b2⟩ := below h i k hlt
    obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    · constructor <;> simp only [Nat.add_zero] <;> omega
    · constructor <;> omega
  · obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    · have : k = s0.u.length + 2 * i := by omega
      subst this; simp
    · rcases Nat.lt_or_ge k (s0.u.length + 2 * i + 1) with h2 | h2
      · have : k = s0.u.length + 2 * i := by omega
        subst this; constructor <;> omega
      · have : k = s0.u.length + 2 * i + 1 := by omega
        subst this; simp

theorem b_X (h : Good T s0) (n : ℕ) (hn : s0.u.length ≤ n) :
    b (X T s0) n = n + X T s0 n ∧ b (Y T s0) n = n + Y T s0 n :=
  ⟨b_eq_of_max _ n (fun k hk => (X_max h n hn k hk).1),
    b_eq_of_max _ n (fun k hk => (X_max h n hn k hk).2)⟩

end Iterate

/-! ### The starting state -/

theorem le_sum_of_mem' : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → a ≤ l.sum
  | [], _, h => by simp at h
  | c :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := le_sum_of_mem' h
      simp only [List.sum_cons]; omega

/-- The stem, twice, with bound the sum of its values. -/
def base (T : LaverTree) : St := ⟨T.stem, T.stem, T.stem.sum⟩

theorem base_good : Good T (base T) :=
  ⟨T.stem_mem, T.stem_mem, List.prefix_refl _, List.prefix_refl _, rfl,
    fun _ ha => le_sum_of_mem' ha, fun _ ha => le_sum_of_mem' ha⟩

/-- Make the common length even, choosing one coordinate of each if needed. -/
noncomputable def start (T : LaverTree) : St :=
  if T.stem.length % 2 = 1 then single T (base T) else base T

theorem start_good : Good T (start T) := by
  unfold start; split
  · exact (single_spec _ base_good).1
  · exact base_good

theorem start_even : (start T).u.length % 2 = 0 := by
  unfold start; split
  · rename_i hodd
    rw [(single_spec _ base_good).2.1]; simp [base]; omega
  · rename_i hev; simp [base]; omega

/-! ## Lemma 1 -/

/-- **Lemma 1, almost disjoint half.** Every Laver tree has branches `x, y`
with `F(x) ∩ F(y)` finite. -/
theorem exists_inter_finite (T : LaverTree) :
    ∃ x y, IsBranch T x ∧ IsBranch T y ∧ (F x ∩ F y).Finite := by
  have hg := start_good (T := T)
  set K := (start T).u.length with hK
  refine ⟨X T (start T), Y T (start T), (P_grow_u hg).isBranch, (P_grow_w hg).isBranch, ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, K = 2 * r := ⟨K / 2, by have := start_even (T := T); omega⟩
  apply inter_finite_of_pattern _ _ K r hr
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = r + i := ⟨j - r, by omega⟩
    have st := stage hg i
    rw [← hK] at st
    have e1 := (b_X hg (2 * (r + i) + 1) (by omega)).1
    have e2 := (b_X hg (2 * (r + i)) (by omega)).2
    rw [e1, e2, show 2 * (r + i) = K + 2 * i by omega]
    omega
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = r + i := ⟨j - r, by omega⟩
    have st := stage hg i
    have st' := stage hg (i + 1)
    rw [← hK] at st st'
    have e1 := (b_X hg (2 * (r + i) + 1) (by omega)).2
    have e2 := (b_X hg (2 * (r + i) + 2) (by omega)).1
    rw [e1, e2, show 2 * (r + i) = K + 2 * i by omega,
      show K + 2 * i + 2 = K + 2 * (i + 1) by omega]
    omega

/-- **Lemma 1, almost covering half.** Every Laver tree has branches `x, y`
with `F(x) ∪ F(y)` cofinite. -/
theorem exists_union_cofinite (T : LaverTree) :
    ∃ x y, IsBranch T x ∧ IsBranch T y ∧ (F x ∪ F y)ᶜ.Finite := by
  have hg0 := start_good (T := T)
  obtain ⟨hg, hsu, hsw, hsB, hs1, hs2⟩ := single_spec (start T) hg0
  set s0 := single T (start T) with hs0
  set K := (start T).u.length with hK
  have hL : s0.u.length = K + 1 := by rw [hsu]; simp [hK]
  refine ⟨X T s0, Y T s0, (P_grow_u hg).isBranch, (P_grow_w hg).isBranch, ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, K = 2 * r := ⟨K / 2, by have := start_even (T := T); omega⟩
  -- the values at index K, from `single`
  have gu := P_grow_u hg
  have gw := P_grow_w hg
  have hw0 : (start T).w.length = K := by rw [hK]; exact hg0.2.2.2.2.1.symm
  have lu0 : (P T s0 0).u.length = K + 1 := by rw [show P T s0 0 = s0 from rfl, hL]
  have lw0 : (P T s0 0).w.length = K + 1 := by
    rw [show P T s0 0 = s0 from rfl, hsw]; simp [hw0]
  have xK : X T s0 K = T.pick (start T).u ((start T).B + 1) := by
    unfold X; rw [gu.lim_eq 0 K (by omega), show P T s0 0 = s0 from rfl, hsu, hK]
    exact getD_one _ _
  have yK : Y T s0 K = T.pick (start T).w (T.pick (start T).u ((start T).B + 1) + 1) := by
    unfold Y; rw [gw.lim_eq 0 K (by omega), show P T s0 0 = s0 from rfl, hsw, ← hw0]
    exact getD_one _ _
  have hB0 : (P T s0 0).B = Y T s0 K := by rw [yK, show P T s0 0 = s0 from rfl, hsB]
  -- values before K are at most the starting bound
  have early : ∀ k < K, X T s0 k ≤ (start T).B ∧ Y T s0 k ≤ (start T).B := by
    intro k hk
    constructor
    · unfold X
      rw [gu.lim_eq 0 k (by omega), show P T s0 0 = s0 from rfl, hsu,
        List.getD_append _ _ _ _ (by omega)]
      exact hg0.2.2.2.2.2.1 _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    · unfold Y
      rw [gw.lim_eq 0 k (by omega), show P T s0 0 = s0 from rfl, hsw,
        List.getD_append _ _ _ _ (by omega)]
      exact hg0.2.2.2.2.2.2 _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  have bK : b (X T s0) K = K + X T s0 K ∧ b (Y T s0) K = K + Y T s0 K := by
    constructor
    · apply b_eq_of_max; intro k hk
      rcases Nat.lt_or_ge k K with h1 | h1
      · have := (early k h1).1; rw [xK]; omega
      · rw [show k = K by omega]
    · apply b_eq_of_max; intro k hk
      rcases Nat.lt_or_ge k K with h1 | h1
      · have := (early k h1).2; rw [yK, xK] at *; omega
      · rw [show k = K by omega]
  have st0 := stage hg 0
  apply union_cofinite_of_pattern _ _ K r hr
  · intro j hj
    rcases Nat.eq_or_lt_of_le hj with heq | hlt
    · -- j = r: y(K) < x(K+1)
      rw [← heq, bK.2, (b_X hg (K + 1) (by omega)).1]
      rw [hL] at st0
      simp only [Nat.mul_zero, Nat.add_zero] at st0
      omega
    · obtain ⟨i, rfl⟩ : ∃ i, j = r + 1 + i := ⟨j - r - 1, by omega⟩
      have st := stage hg i
      have st' := stage hg (i + 1)
      rw [hL] at st st'
      rw [show K + 1 + 2 * (i + 1) = K + 1 + 2 * i + 1 + 1 by omega] at st'
      rw [show 2 * (r + 1 + i) = K + 1 + 2 * i + 1 by omega,
        (b_X hg (K + 1 + 2 * i + 1) (by omega)).2,
        (b_X hg (K + 1 + 2 * i + 1 + 1) (by omega)).1]
      omega
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = r + i := ⟨j - r, by omega⟩
    have st := stage hg i
    rw [hL] at st
    rw [show 2 * (r + i) + 2 = K + 1 + 2 * i + 1 by omega,
      show 2 * (r + i) + 1 = K + 1 + 2 * i by omega,
      (b_X hg (K + 1 + 2 * i + 1) (by omega)).1, (b_X hg (K + 1 + 2 * i) (by omega)).2]
    omega

/-- **Lemma 1, the consequence.** For a nonprincipal ultrafilter `U`, no
Laver tree has all its branches in `A_U = {x : F(x) ∈ U}`, and none has all
its branches outside it. -/
theorem not_measured (T : LaverTree) (U : Ultrafilter ℕ) (hU : ↑U ≤ (cofinite : Filter ℕ)) :
    ¬ (∀ x, IsBranch T x → F x ∈ U) ∧ ¬ (∀ x, IsBranch T x → F x ∉ U) := by
  constructor
  · intro hall
    obtain ⟨x, y, hx, hy, hfin⟩ := exists_inter_finite T
    exact not_mem_of_finite U hU hfin (Filter.inter_mem (hall x hx) (hall y hy))
  · intro hall
    obtain ⟨x, y, hx, hy, hfin⟩ := exists_union_cofinite T
    have cx : (F x)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr (hall x hx)
    have cy : (F y)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr (hall y hy)
    apply not_mem_of_finite U hU hfin
    rw [Set.compl_union]
    exact Filter.inter_mem cx cy

/-! ## Non-vacuity -/

/-- The full tree `ℕ^{<ω}` with empty stem is a Laver tree. -/
def fullTree : LaverTree where
  mem _ := True
  stem := []
  stem_mem := trivial
  prefix_closed _ _ _ _ := trivial
  succ_infinite _ _ _ := by simpa using Set.infinite_univ

/-- Lemma 1 applies to an actual tree and an actual nonprincipal
ultrafilter (Mathlib's `hyperfilter`). -/
example : ¬ (∀ x, IsBranch fullTree x → F x ∈ (hyperfilter ℕ : Ultrafilter ℕ)) ∧
    ¬ (∀ x, IsBranch fullTree x → F x ∉ (hyperfilter ℕ : Ultrafilter ℕ)) :=
  not_measured fullTree _ hyperfilter_le_cofinite

end LaverInterleave
