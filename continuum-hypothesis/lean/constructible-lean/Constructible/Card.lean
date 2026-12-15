/-
# Cardinality of the levels `L_α`

* `card_L_le` : `card (L o) ≤ max ℵ₀ o.card`.
* `card_le_card_L` : `o.card ≤ card (L o)`.
* `card_L_of_omega0_le` : `card (L o) = o.card` for `ω ≤ o`.
-/
import Constructible.Hierarchy

universe u

open Cardinal

namespace Constructible

open ZFSet

theorem card_L_le (o : Ordinal.{u}) : card (L o) ≤ max ℵ₀ o.card := by
  have hstep : ∀ a : Set.Iio o, card (Def (L a)) ≤ max ℵ₀ o.card := fun a =>
    (card_Def_le _).trans <| max_le (le_max_left _ _) <|
      (card_L_le a).trans <| max_le (le_max_left _ _) <|
        (Ordinal.card_le_card a.2.le).trans (le_max_right _ _)
  rw [L, ← lift_le.{u + 1}]
  refine lift_card_iUnion_le_sum_card.trans ?_
  refine (sum_le_sum _ _ hstep).trans ?_
  rw [sum_const, mk_Iio_ordinal, lift_lift, ← lift_mul, lift_le]
  exact (mul_le_max _ _).trans (max_le (max_le (le_max_right _ _) le_rfl) (le_max_left _ _))
termination_by o
decreasing_by exact a.2

theorem card_le_card_L (o : Ordinal.{u}) : o.card ≤ card (L o) := by
  simpa [Ordinal.card_toZFSet] using card_mono (toZFSet_subset_L o)

theorem card_L_of_omega0_le {o : Ordinal.{u}} (h : Ordinal.omega0 ≤ o) : card (L o) = o.card := by
  refine le_antisymm ((card_L_le o).trans (max_le ?_ le_rfl)) (card_le_card_L o)
  exact Ordinal.aleph0_le_card.2 h

end Constructible
