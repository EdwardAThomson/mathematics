/-
# `<_L` on the reals: a well-order with countable initial segments

A real `x : ℕ → Bool` is the subset `realSet x = {n ∈ ω ∣ x n = true}` of `ω` in `ZFSet`, and
`RealLt x y` is Gödel's order `realSet x <_L realSet y` (`Constructible.Order`).

* `wellFounded_realLt`, `realLt_irrefl`, `realLt_trans` : unconditionally a strict well-founded
  order (on the reals that are constructible it is a well-order).
* `realLt_total` : under `V = L` it is total, so it well-orders all of `ℕ → Bool`.
* **`countable_realLt`** : for every constructible real `x`, `{y ∣ y <_L x}` is countable. This
  uses Gödel's condensation for reals (`constructibleRealsCountableLevel`): `x` is defined at a
  countable level `lev x < ω₁`, everything `<_L`-below it lies in `L (lev x + 1)`, and that level
  is countable.
-/
import Constructible.Order

universe u

open Cardinal

namespace Constructible

open ZFSet

/-! ## Reals as subsets of `ω` -/

/-- The natural number `n` as a von Neumann ordinal in `ZFSet`. -/
noncomputable abbrev natSet (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

theorem natSet_mem_omegaSet (n : ℕ) : natSet.{u} n ∈ omegaSet.{u} :=
  Ordinal.mem_toZFSet_iff.2 ⟨n, Ordinal.natCast_lt_omega0 n, rfl⟩

theorem natSet_injective : Function.Injective natSet.{u} := fun m n h => by
  exact_mod_cast Ordinal.toZFSet_injective h

/-- A real `x : ℕ → Bool`, as the subset `{n ∈ ω ∣ x n = true}` of `ω` in `ZFSet`. -/
noncomputable def realSet (x : ℕ → Bool) : ZFSet.{u} :=
  omegaSet.sep fun w => ∃ n, natSet n = w ∧ x n = true

theorem natSet_mem_realSet {x : ℕ → Bool} {n : ℕ} :
    natSet.{u} n ∈ realSet.{u} x ↔ x n = true := by
  rw [realSet, mem_sep]
  constructor
  · rintro ⟨-, m, hm, hx⟩
    rwa [← natSet_injective hm]
  · exact fun h => ⟨natSet_mem_omegaSet n, n, rfl, h⟩

theorem realSet_subset_omegaSet (x : ℕ → Bool) : realSet.{u} x ⊆ omegaSet.{u} :=
  fun _ h => (mem_sep.1 h).1

theorem realSet_injective : Function.Injective realSet.{u} := by
  intro x y h
  funext n
  have hn : natSet.{u} n ∈ realSet.{u} x ↔ x n = true := natSet_mem_realSet
  rw [h, natSet_mem_realSet] at hn
  exact Bool.eq_iff_iff.2 hn.symm

/-- Under `V = L`, every real is constructible. -/
theorem isConstructible_realSet (hV : VEqL.{u}) (x : ℕ → Bool) : IsConstructible (realSet.{u} x) :=
  hV _

/-! ## The order -/

/-- **Gödel's well-order of the reals**: `x <_L y` iff `realSet x <_L realSet y`. -/
def RealLt (x y : ℕ → Bool) : Prop := LtL (realSet.{u} x) (realSet.{u} y)

theorem wellFounded_realLt : WellFounded RealLt.{u} :=
  InvImage.wf realSet wellFounded_LtL

theorem realLt_irrefl (x : ℕ → Bool) : ¬ RealLt.{u} x x := LtL_irrefl _

theorem realLt_trans {x y z : ℕ → Bool} (hxy : RealLt.{u} x y) (hyz : RealLt.{u} y z) :
    RealLt.{u} x z :=
  LtL_trans hxy hyz

/-- Under `V = L`, `<_L` is total on the reals. -/
theorem realLt_total (hV : VEqL.{u}) {x y : ℕ → Bool} (hxy : x ≠ y) :
    RealLt.{u} x y ∨ RealLt.{u} y x := by
  rcases LtL_trichotomous (isConstructible_realSet hV x) (isConstructible_realSet hV y) with
    h | h | h
  · exact Or.inl h
  · exact (hxy (realSet_injective h)).elim
  · exact Or.inr h

/-! ## Countable initial segments -/

/-- A constructible real is defined at a countable level. -/
theorem lev_realSet_lt_omega1 {x : ℕ → Bool} (hx : IsConstructible (realSet.{u} x)) :
    lev (realSet.{u} x) < omega1.{u} :=
  lev_lt_of_mem_L (constructibleRealsCountableLevel _ (realSet_subset_omegaSet x) hx)

/-- Levels below `ω₁` are countable. -/
theorem countable_L_of_lt_omega1 {o : Ordinal.{u}} (ho : o < omega1.{u}) :
    (L o : Set ZFSet.{u}).Countable := by
  have hcard : o.card ≤ ℵ₀ := lt_aleph_one_iff.1 (Cardinal.lt_ord.1 ho)
  have hc : card (L o) ≤ ℵ₀ := (card_L_le o).trans (max_le le_rfl hcard)
  have hmk : #(L o) ≤ ℵ₀ := by
    rw [ZFSet.cardinalMk_coe_sort, ← lift_aleph0.{u + 1, u}, lift_le]
    exact hc
  exact Set.countable_coe_iff.1 (mk_le_aleph0_iff.1 hmk)

/-- `L (o + 1)` is countable for `o < ω₁`. -/
theorem countable_L_add_one_of_lt_omega1 {o : Ordinal.{u}} (ho : o < omega1.{u}) :
    (L (o + 1) : Set ZFSet.{u}).Countable := by
  have hcard : o.card ≤ ℵ₀ := lt_aleph_one_iff.1 (Cardinal.lt_ord.1 ho)
  have hc : card (L (o + 1)) ≤ ℵ₀ := by
    refine (card_L_le _).trans (max_le le_rfl ?_)
    rw [Ordinal.card_add_one]
    exact add_le_aleph0.2 ⟨hcard, one_le_aleph0⟩
  have hmk : #(L (o + 1)) ≤ ℵ₀ := by
    rw [ZFSet.cardinalMk_coe_sort, ← lift_aleph0.{u + 1, u}, lift_le]
    exact hc
  exact Set.countable_coe_iff.1 (mk_le_aleph0_iff.1 hmk)

/-- **Every proper initial segment of `<_L` on the reals is countable** (for a constructible real
`x`; under `V = L`, for every real). -/
theorem countable_realLt {x : ℕ → Bool} (hx : IsConstructible (realSet.{u} x)) :
    {y | RealLt.{u} y x}.Countable := by
  refine ((countable_L_add_one_of_lt_omega1 (lev_realSet_lt_omega1 hx)).preimage
    realSet_injective).mono fun y hy => ?_
  exact mem_L_of_LtL hy

/-- The reals `<_L`-below a constructible real are constructible at a level `≤` its own. -/
theorem lev_le_of_realLt {x y : ℕ → Bool} (h : RealLt.{u} y x) :
    lev (realSet.{u} y) ≤ lev (realSet.{u} x) :=
  lev_le_of_LtL h

/-- **Summary (`V = L`).** `<_L` is a strict well-order of all reals in which every proper
initial segment is countable. -/
theorem realLt_wellOrder_of_VEqL (hV : VEqL.{u}) :
    WellFounded RealLt.{u} ∧ (∀ x, ¬ RealLt.{u} x x) ∧
    (∀ x y z, RealLt.{u} x y → RealLt.{u} y z → RealLt.{u} x z) ∧
    (∀ x y, x ≠ y → RealLt.{u} x y ∨ RealLt.{u} y x) ∧
    (∀ x, {y | RealLt.{u} y x}.Countable) :=
  ⟨wellFounded_realLt, realLt_irrefl, fun _ _ _ => realLt_trans, fun _ _ => realLt_total hV,
    fun x => countable_realLt (isConstructible_realSet hV x)⟩

end Constructible
