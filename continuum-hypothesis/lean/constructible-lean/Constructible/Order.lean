/-
# The canonical well-order `<_L` of the constructible universe

Gödel's well-order of `L`, defined explicitly level by level (no well-order is picked by the axiom
of choice; `#print axioms` still lists `Classical.choice`, which Mathlib's `sInf` on ordinals and
`ZFSet` use internally):

* `x <_L y` if `x` appears at an earlier level (`lev x < lev y`, where `lev x` is the least `a`
  with `x ∈ L (a + 1)`);
* at the same level `c`, compare the least defining codes `(φ, ps)` of `x` and `y` over `L c`:
  first the Gödel number of `φ`, then the parameter lists `ps` in shortlex order (shorter
  first, then lexicographic) of `<_L` on `L c`.

The order on `L a` is `ltAt a`, defined by well-founded recursion on `a`; `LtL` is the order on
the whole class `L`. The clause "least code of `x` is below least code of `y`" is written without
taking a minimum (`KeyLt`: some code of `x` is below every code of `y`), so the definition needs
no proof of well-foundedness.

Main results:

* `wellFounded_ltAt`, `trichotomous_ltAt` : `ltAt a` is well-founded and total on `L a`.
* `wellFounded_LtL`, `LtL_trichotomous`, `LtL_irrefl`, `LtL_trans` : `<_L` is a strict
  well-order of the constructible sets.
* `ltAt_iff_LtL` : the orders `ltAt a` are the restrictions of `<_L` (each `L a` is an initial
  segment, `mem_L_of_LtL`).
-/
import Constructible.Hull
import Mathlib.Data.List.Shortlex

universe u

open Cardinal

namespace Constructible

open ZFSet

variable {a b c : Ordinal.{u}} {x y z : ZFSet.{u}}

/-! ## The level of a constructible set -/

/-- `lev x` is the least `a` with `x ∈ L (a + 1)` (the level at which `x` is first defined).
Meaningful for constructible `x`; it is `0` otherwise. -/
noncomputable def lev (x : ZFSet.{u}) : Ordinal.{u} := sInf {a | x ∈ L (a + 1)}

theorem mem_L_lev_add_one (hx : IsConstructible x) : x ∈ L (lev x + 1) := by
  obtain ⟨o, ho⟩ := hx
  obtain ⟨a, -, ha⟩ := mem_L.1 ho
  rw [← L_add_one] at ha
  exact csInf_mem (s := {a | x ∈ L (a + 1)}) ⟨a, ha⟩

theorem lev_lt_of_mem_L (hx : x ∈ L a) : lev x < a := by
  obtain ⟨b, hb, hx⟩ := mem_L.1 hx
  rw [← L_add_one] at hx
  exact lt_of_le_of_lt (csInf_le' hx) hb

theorem mem_L_iff_lev_lt : x ∈ L a ↔ IsConstructible x ∧ lev x < a :=
  ⟨fun h => ⟨⟨a, h⟩, lev_lt_of_mem_L h⟩, fun ⟨hx, h⟩ =>
    L_subset_L (Order.add_one_le_iff.2 h) (mem_L_lev_add_one hx)⟩

theorem mem_L_of_lev_lt (hx : IsConstructible x) (h : lev x < a) : x ∈ L a :=
  mem_L_iff_lev_lt.2 ⟨hx, h⟩

theorem mem_L_lev_add_one_iff : x ∈ L (lev x + 1) ↔ IsConstructible x :=
  ⟨fun h => ⟨_, h⟩, mem_L_lev_add_one⟩

/-! ## Defining codes and their order -/

/-- `k = (φ, ps)` defines `x` over `L c`: the parameters are in `L c` and
`x = {w ∈ L c ∣ L c ⊨ φ[w, ps]}`. -/
def IsCode (c : Ordinal.{u}) (x : ZFSet.{u}) (k : Formula × List ZFSet.{u}) : Prop :=
  (∀ p ∈ k.2, p ∈ L c) ∧ x = defSet (L c) k.1 k.2

theorem exists_isCode (hx : x ∈ L (c + 1)) : ∃ k, IsCode c x k := by
  rw [L_add_one] at hx
  obtain ⟨φ, ps, hps, rfl⟩ := mem_Def.1 hx
  exact ⟨(φ, ps), hps, rfl⟩

theorem exists_isCode_lev (hx : IsConstructible x) : ∃ k, IsCode (lev x) x k :=
  exists_isCode (mem_L_lev_add_one hx)

/-- The order of codes, given an order `r` of the parameters: Gödel number of the formula first,
then the parameter lists in shortlex order. -/
def CodeLt (r : ZFSet.{u} → ZFSet.{u} → Prop) :
    Formula × List ZFSet.{u} → Formula × List ZFSet.{u} → Prop :=
  InvImage (Prod.Lex (· < ·) (List.Shortlex r)) fun k => (k.1.code, k.2)

theorem wellFounded_codeLt {r : ZFSet.{u} → ZFSet.{u} → Prop} (hr : WellFounded r) :
    WellFounded (CodeLt r) :=
  InvImage.wf _ (WellFounded.prod_lex wellFounded_lt (List.Shortlex.wf hr))

/-- `x` comes before `y` at level `c`: some code of `x` is below every code of `y`. (When the
codes are well-ordered this says that the least code of `x` is below the least code of `y`,
`keyLt_iff`.) -/
def KeyLt (r : ZFSet.{u} → ZFSet.{u} → Prop) (c : Ordinal.{u}) (x y : ZFSet.{u}) : Prop :=
  ∃ k, IsCode c x k ∧ ∀ k', IsCode c y k' → CodeLt r k k'

/-! ## The order of `L a` -/

/-- **The canonical well-order of `L a`.** `ltAt a x y`: both in `L a`, and `x` is defined at an
earlier level, or at the same level `c` with a smaller least code (parameters compared by
`ltAt c`). -/
noncomputable def ltAt (a : Ordinal.{u}) (x y : ZFSet.{u}) : Prop :=
  x ∈ L a ∧ y ∈ L a ∧ (lev x < lev y ∨
    (lev x = lev y ∧ if _h : lev x < a then KeyLt (ltAt (lev x)) (lev x) x y else False))
termination_by a

theorem ltAt_iff : ltAt a x y ↔ x ∈ L a ∧ y ∈ L a ∧
    (lev x < lev y ∨ (lev x = lev y ∧ KeyLt (ltAt (lev x)) (lev x) x y)) := by
  rw [ltAt]
  constructor
  · rintro ⟨hx, hy, h | ⟨he, h⟩⟩
    · exact ⟨hx, hy, Or.inl h⟩
    · rw [dif_pos (lev_lt_of_mem_L hx)] at h
      exact ⟨hx, hy, Or.inr ⟨he, h⟩⟩
  · rintro ⟨hx, hy, h | ⟨he, h⟩⟩
    · exact ⟨hx, hy, Or.inl h⟩
    · refine ⟨hx, hy, Or.inr ⟨he, ?_⟩⟩
      rw [dif_pos (lev_lt_of_mem_L hx)]
      exact h

theorem mem_L_left_of_ltAt (h : ltAt a x y) : x ∈ L a := (ltAt_iff.1 h).1
theorem mem_L_right_of_ltAt (h : ltAt a x y) : y ∈ L a := (ltAt_iff.1 h).2.1

/-- The orders `ltAt` cohere: for `c ≤ a`, `ltAt c` is `ltAt a` restricted to `L c`. -/
theorem ltAt_iff_of_le (hca : c ≤ a) : ltAt c x y ↔ x ∈ L c ∧ y ∈ L c ∧ ltAt a x y := by
  rw [ltAt_iff, ltAt_iff]
  constructor
  · rintro ⟨hx, hy, h⟩
    exact ⟨hx, hy, L_subset_L hca hx, L_subset_L hca hy, h⟩
  · rintro ⟨hx, hy, -, -, h⟩
    exact ⟨hx, hy, h⟩

/-! ## Well-foundedness and totality -/

/-- On a set where a well-founded relation is trichotomous, it is transitive. -/
theorem trans_of_wf_trichotomous {α : Type*} {r : α → α → Prop} (hr : WellFounded r)
    {S : Set α} (htri : ∀ p ∈ S, ∀ q ∈ S, r p q ∨ p = q ∨ r q p) {p q s : α}
    (hp : p ∈ S) (hs : s ∈ S) (hpq : r p q) (hqs : r q s) : r p s := by
  rcases htri p hp s hs with h | rfl | h
  · exact h
  · exact (hr.asymmetric _ _ hpq hqs).elim
  · exact (hr.asymmetric₃ _ _ _ hpq hqs h).elim

section Tri

variable {r : ZFSet.{u} → ZFSet.{u} → Prop} {S : Set ZFSet.{u}}

theorem lex_trichotomous (htri : ∀ p ∈ S, ∀ q ∈ S, r p q ∨ p = q ∨ r q p) :
    ∀ (l l' : List ZFSet.{u}), (∀ p ∈ l, p ∈ S) → (∀ p ∈ l', p ∈ S) →
      l.length = l'.length → List.Lex r l l' ∨ l = l' ∨ List.Lex r l' l
  | [], [], _, _, _ => Or.inr (Or.inl rfl)
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | p :: l, q :: l', hl, hl', h => by
    rcases htri p (hl p (by simp)) q (hl' q (by simp)) with hpq | rfl | hqp
    · exact Or.inl (.rel hpq)
    · rcases lex_trichotomous htri l l' (fun s hs => hl s (by simp [hs]))
        (fun s hs => hl' s (by simp [hs])) (by simpa using h) with h' | rfl | h'
      · exact Or.inl (.cons h')
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (.cons h'))
    · exact Or.inr (Or.inr (.rel hqp))

theorem shortlex_trichotomous (htri : ∀ p ∈ S, ∀ q ∈ S, r p q ∨ p = q ∨ r q p)
    {l l' : List ZFSet.{u}} (hl : ∀ p ∈ l, p ∈ S) (hl' : ∀ p ∈ l', p ∈ S) :
    List.Shortlex r l l' ∨ l = l' ∨ List.Shortlex r l' l := by
  rcases lt_trichotomy l.length l'.length with h | h | h
  · exact Or.inl (.of_length_lt h)
  · rcases lex_trichotomous htri l l' hl hl' h with h' | h' | h'
    · exact Or.inl (.of_lex h h')
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (.of_lex h.symm h'))
  · exact Or.inr (Or.inr (.of_length_lt h))

theorem codeLt_trichotomous (htri : ∀ p ∈ S, ∀ q ∈ S, r p q ∨ p = q ∨ r q p)
    {k k' : Formula × List ZFSet.{u}} (hk : ∀ p ∈ k.2, p ∈ S) (hk' : ∀ p ∈ k'.2, p ∈ S) :
    CodeLt r k k' ∨ k = k' ∨ CodeLt r k' k := by
  obtain ⟨φ, l⟩ := k
  obtain ⟨φ', l'⟩ := k'
  rcases lt_trichotomy φ.code φ'.code with h | h | h
  · exact Or.inl (Prod.Lex.left _ _ h)
  · obtain rfl := Formula.code_injective h
    rcases shortlex_trichotomous htri hk hk' with h' | rfl | h'
    · exact Or.inl (Prod.Lex.right _ h')
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Prod.Lex.right _ h'))
  · exact Or.inr (Or.inr (Prod.Lex.left _ _ h))

/-- At one level, `KeyLt` is total: the least codes decide. -/
theorem keyLt_trichotomous (hr : WellFounded r)
    (htri : ∀ p ∈ L c, ∀ q ∈ L c, r p q ∨ p = q ∨ r q p)
    (hx : ∃ k, IsCode c x k) (hy : ∃ k, IsCode c y k) :
    KeyLt r c x y ∨ x = y ∨ KeyLt r c y x := by
  have hw := wellFounded_codeLt hr
  set T : Set (Formula × List ZFSet.{u}) := {k | ∀ p ∈ k.2, p ∈ L c}
  have htriT : ∀ k ∈ T, ∀ k' ∈ T, CodeLt r k k' ∨ k = k' ∨ CodeLt r k' k :=
    fun k hk k' hk' => codeLt_trichotomous htri hk hk'
  have below : ∀ {z : ZFSet.{u}} {m k}, IsCode c z m → (∀ k', IsCode c z k' → ¬ CodeLt r k' m) →
      k ∈ T → CodeLt r k m → ∀ k', IsCode c z k' → CodeLt r k k' := by
    intro z m k hm hmin hk hkm k' hk'
    rcases htriT m hm.1 k' hk'.1 with h | rfl | h
    · exact trans_of_wf_trichotomous hw htriT hk hk'.1 hkm h
    · exact hkm
    · exact (hmin k' hk' h).elim
  have hmx : IsCode c x (hw.min {k | IsCode c x k} hx) := hw.min_mem _ hx
  have hmy : IsCode c y (hw.min {k | IsCode c y k} hy) := hw.min_mem _ hy
  have hminx : ∀ k', IsCode c x k' → ¬ CodeLt r k' (hw.min {k | IsCode c x k} hx) :=
    fun k' hk' => hw.not_lt_min _ hk'
  have hminy : ∀ k', IsCode c y k' → ¬ CodeLt r k' (hw.min {k | IsCode c y k} hy) :=
    fun k' hk' => hw.not_lt_min _ hk'
  rcases htriT _ hmx.1 _ hmy.1 with h | h | h
  · exact Or.inl ⟨_, hmx, below hmy hminy hmx.1 h⟩
  · refine Or.inr (Or.inl ?_)
    rw [hmx.2, hmy.2, h]
  · exact Or.inr (Or.inr ⟨_, hmy, below hmx hminx hmy.1 h⟩)

end Tri

/-- **`ltAt a` is a well-order of `L a`**: well-founded, and total on `L a`. -/
theorem ltAt_good (a : Ordinal.{u}) :
    WellFounded (ltAt a) ∧ ∀ x ∈ L a, ∀ y ∈ L a, ltAt a x y ∨ x = y ∨ ltAt a y x := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  constructor
  · -- well-foundedness, by induction on the level and then on a code
    refine ⟨fun x => ?_⟩
    by_cases hxa : x ∈ L a
    swap
    · exact Acc.intro x fun y hy => (hxa (mem_L_right_of_ltAt hy)).elim
    suffices H : ∀ c, ∀ x, x ∈ L a → lev x = c → Acc (ltAt a) x from H _ x hxa rfl
    intro c
    induction c using WellFoundedLT.induction with
    | _ c ihc =>
    intro x hx hxc
    have hca : c < a := hxc ▸ lev_lt_of_mem_L hx
    have hwc := (ih c hca).1
    obtain ⟨k, hk⟩ := exists_isCode_lev (x := x) ⟨a, hx⟩
    rw [hxc] at hk
    induction k using (wellFounded_codeLt hwc).induction generalizing x with
    | _ k ihk =>
    refine Acc.intro x fun y hy => ?_
    obtain ⟨hyL, -, h | ⟨he, ⟨ky, hky, hall⟩⟩⟩ := ltAt_iff.1 hy
    · exact ihc _ (hxc ▸ h) y hyL rfl
    · rw [he, hxc] at hky hall
      exact ihk ky (hall k hk) y hyL (he.trans hxc) hky
  · -- totality
    intro x hx y hy
    rcases lt_trichotomy (lev x) (lev y) with h | h | h
    · exact Or.inl (ltAt_iff.2 ⟨hx, hy, Or.inl h⟩)
    · have hca := lev_lt_of_mem_L hx
      obtain ⟨hwc, htric⟩ := ih _ hca
      rcases keyLt_trichotomous hwc htric (exists_isCode_lev ⟨a, hx⟩)
        (h ▸ exists_isCode_lev ⟨a, hy⟩) with h' | h' | h'
      · exact Or.inl (ltAt_iff.2 ⟨hx, hy, Or.inr ⟨h, h'⟩⟩)
      · exact Or.inr (Or.inl h')
      · refine Or.inr (Or.inr (ltAt_iff.2 ⟨hy, hx, Or.inr ⟨h.symm, ?_⟩⟩))
        rw [← h]; exact h'
    · exact Or.inr (Or.inr (ltAt_iff.2 ⟨hy, hx, Or.inl h⟩))

theorem wellFounded_ltAt (a : Ordinal.{u}) : WellFounded (ltAt a) := (ltAt_good a).1

theorem trichotomous_ltAt {a : Ordinal.{u}} (hx : x ∈ L a) (hy : y ∈ L a) :
    ltAt a x y ∨ x = y ∨ ltAt a y x := (ltAt_good a).2 x hx y hy

theorem ltAt_irrefl (a : Ordinal.{u}) (x : ZFSet.{u}) : ¬ ltAt a x x :=
  (wellFounded_ltAt a).irrefl.irrefl x

theorem ltAt_trans (hxy : ltAt a x y) (hyz : ltAt a y z) : ltAt a x z :=
  trans_of_wf_trichotomous (wellFounded_ltAt a) (S := (L a : Set ZFSet.{u}))
    (fun _ hp _ hq => trichotomous_ltAt hp hq) (mem_L_left_of_ltAt hxy)
    (mem_L_right_of_ltAt hyz) hxy hyz

/-! ## The well-order of the class `L` -/

/-- **Gödel's well-order `<_L` of the constructible sets.** -/
def LtL (x y : ZFSet.{u}) : Prop := ltAt (max (lev x) (lev y) + 1) x y

theorem ltAt_iff_LtL : ltAt a x y ↔ x ∈ L a ∧ y ∈ L a ∧ LtL x y := by
  constructor
  · intro h
    have hx := mem_L_left_of_ltAt h
    have hy := mem_L_right_of_ltAt h
    refine ⟨hx, hy, ?_⟩
    have hm : max (lev x) (lev y) + 1 ≤ a :=
      Order.add_one_le_iff.2 (max_lt (lev_lt_of_mem_L hx) (lev_lt_of_mem_L hy))
    exact (ltAt_iff_of_le hm).2
      ⟨mem_L_of_lev_lt ⟨a, hx⟩ (Order.lt_add_one_iff.2 (le_max_left _ _)),
        mem_L_of_lev_lt ⟨a, hy⟩ (Order.lt_add_one_iff.2 (le_max_right _ _)), h⟩
  · rintro ⟨hx, hy, h⟩
    rw [LtL, ltAt_iff] at h
    rw [ltAt_iff]
    exact ⟨hx, hy, h.2.2⟩

theorem isConstructible_left_of_LtL (h : LtL x y) : IsConstructible x :=
  ⟨_, mem_L_left_of_ltAt h⟩

theorem isConstructible_right_of_LtL (h : LtL x y) : IsConstructible y :=
  ⟨_, mem_L_right_of_ltAt h⟩

/-- Earlier elements have at most the same level. -/
theorem lev_le_of_LtL (h : LtL x y) : lev x ≤ lev y := by
  rw [LtL, ltAt_iff] at h
  rcases h.2.2 with h | h
  · exact h.le
  · exact h.1.le

/-- Each `L (lev y + 1)` is closed downwards under `<_L`. -/
theorem mem_L_of_LtL (h : LtL x y) : x ∈ L (lev y + 1) :=
  mem_L_of_lev_lt (isConstructible_left_of_LtL h) (Order.lt_add_one_iff.2 (lev_le_of_LtL h))

theorem LtL_irrefl (x : ZFSet.{u}) : ¬ LtL x x := ltAt_irrefl _ x

theorem LtL_trichotomous (hx : IsConstructible x) (hy : IsConstructible y) :
    LtL x y ∨ x = y ∨ LtL y x := by
  set a := max (lev x) (lev y) + 1
  have hxa : x ∈ L a := mem_L_of_lev_lt hx (Order.lt_add_one_iff.2 (le_max_left _ _))
  have hya : y ∈ L a := mem_L_of_lev_lt hy (Order.lt_add_one_iff.2 (le_max_right _ _))
  rcases trichotomous_ltAt hxa hya with h | h | h
  · exact Or.inl (ltAt_iff_LtL.1 h).2.2
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (ltAt_iff_LtL.1 h).2.2)

theorem LtL_trans (hxy : LtL x y) (hyz : LtL y z) : LtL x z := by
  set a := max (max (lev x) (lev y)) (lev z) + 1
  have hmem : ∀ {w : ZFSet.{u}}, IsConstructible w → lev w ≤ max (max (lev x) (lev y)) (lev z) →
      w ∈ L a := fun hw h => mem_L_of_lev_lt hw (Order.lt_add_one_iff.2 h)
  have hx := hmem (isConstructible_left_of_LtL hxy) (le_max_of_le_left (le_max_left _ _))
  have hy := hmem (isConstructible_right_of_LtL hxy) (le_max_of_le_left (le_max_right _ _))
  have hz := hmem (isConstructible_right_of_LtL hyz) (le_max_right _ _)
  exact (ltAt_iff_LtL.1 (ltAt_trans (ltAt_iff_LtL.2 ⟨hx, hy, hxy⟩)
    (ltAt_iff_LtL.2 ⟨hy, hz, hyz⟩))).2.2

/-- **`<_L` is well-founded.** -/
theorem wellFounded_LtL : WellFounded (LtL : ZFSet.{u} → ZFSet.{u} → Prop) := by
  refine ⟨fun x => ?_⟩
  by_cases hx : IsConstructible x
  swap
  · exact Acc.intro x fun y hy => (hx (isConstructible_right_of_LtL hy)).elim
  -- below `x`, `<_L` is `ltAt (lev x + 1)`
  have hxa : x ∈ L (lev x + 1) := mem_L_lev_add_one hx
  suffices H : ∀ z, Acc (ltAt (lev x + 1)) z → z ∈ L (lev x + 1) → Acc LtL z from
    H x ((wellFounded_ltAt _).apply x) hxa
  intro z hz
  induction hz with
  | intro z _ ih =>
  intro hzL
  refine Acc.intro z fun w hw => ?_
  have hwL : w ∈ L (lev x + 1) :=
    L_subset_L (Order.add_one_le_iff.2 (lev_lt_of_mem_L hzL)) (mem_L_of_LtL hw)
  exact ih w (ltAt_iff_LtL.2 ⟨hwL, hzL, hw⟩) hwL

end Constructible
