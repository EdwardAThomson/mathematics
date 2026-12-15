import Mathlib.SetTheory.Cardinal.Arithmetic
import LemmaMProjections

/-!
# Discharging `PatchLegal`: Lemmas 2.1 and 2.2 for actual supports

`LemmaMProjections.lean` proves Lemmas 2.1 and 2.2 of
`LEMMA-M-ALEPH-OMEGA-PLUS-ONE.md` from the hypothesis `PatchLegal`. Here
that hypothesis is proved for the supports the note uses:

* an `R`-condition is legal iff its domain `{t | q t ≠ none}` is countable;
* each `P t` is a product `∀ i : I, F t i` of fields with tops `top t i`
  (the note's kill field and base-θ_i fields), and a `𝐏`-condition is legal
  iff for every field `i` its support `{t | p t i ≠ top t i}` has
  cardinality `< κ i`.

The only assumption is `ℵ₀ < κ i` for every field. The note's supports
are of this kind: `κ = ℵ₁` for the countable base-θ₁ field, `κ = θ_i`
for the base-θ_i field, and full support for the kill field can be written
as `κ = (#N)⁺ ⊔ ℵ₁`. The order on each `P t` stays arbitrary (any preorder
with top `fun i => top t i`), since legality looks only at supports.
-/

set_option autoImplicit false

open Cardinal LemmaMProjections

namespace LemmaMSupports

universe u

variable {N I : Type u} (F : N → I → Type u) (top : ∀ t i, F t i)

/-- Support of `p` in field `i`. -/
def supp (p : ∀ t i, F t i) (i : I) : Set N := {t | p t i ≠ top t i}

/-- The stage-0 setting with countable `R`-domains and `< κ i` supports. -/
def setting (κ : I → Cardinal.{u})
    (le : ∀ t, (∀ i, F t i) → (∀ i, F t i) → Prop)
    (le_refl : ∀ t x, le t x x)
    (le_trans : ∀ t x y z, le t x y → le t y z → le t x z)
    (le_one : ∀ t x, le t x (fun i => top t i)) : Setting.{u} where
  N := N
  P := fun t => ∀ i, F t i
  le := le
  one := fun t i => top t i
  le_refl := le_refl
  le_trans := le_trans
  le_one := le_one
  RLegal := fun q => {t | q t ≠ none}.Countable
  PLegal := fun p => ∀ i, #(supp F top p i) < κ i

variable (κ : I → Cardinal.{u})
  (le : ∀ t, (∀ i, F t i) → (∀ i, F t i) → Prop)
  (le_refl : ∀ t x, le t x x)
  (le_trans : ∀ t x y z, le t x y → le t y z → le t x z)
  (le_one : ∀ t x, le t x (fun i => top t i))

/-- The patched condition's support lies in the old support plus the
countable domain of `q′`. -/
theorem supp_patch_subset (q' : N → Option Bool) (p' p : ∀ t i, F t i) (i : I) :
    supp F top (fun t => if q' t = some false then p t else p' t) i ⊆
      supp F top p' i ∪ {t | q' t ≠ none} := by
  intro t ht
  by_cases h : q' t = some false
  · right
    simp [h]
  · left
    simpa [supp, h] using ht

/-- **`PatchLegal` holds** whenever every bound is uncountable. -/
theorem patchLegal (hκ : ∀ i, ℵ₀ < κ i) :
    (setting F top κ le le_refl le_trans le_one).PatchLegal := by
  intro q' p' p hq hp' _ i
  have hsub := supp_patch_subset F top q' p' p i
  have hB : #({t | q' t ≠ none} : Set N) ≤ ℵ₀ := hq.le_aleph0
  calc #(supp F top (Setting.patch _ q' p' p) i)
      ≤ #(↥(supp F top p' i ∪ {t | q' t ≠ none})) := mk_le_mk_of_subset hsub
    _ ≤ #(supp F top p' i) + #({t | q' t ≠ none} : Set N) := mk_union_le _ _
    _ < κ i := add_lt_of_lt (hκ i).le (hp' i) (lt_of_le_of_lt hB (hκ i))

/-- The empty `R`-condition and the top of `𝐏` are legal. -/
theorem topLegal (hκ : ∀ i, ℵ₀ < κ i) :
    (setting F top κ le le_refl le_trans le_one).TopLegal := by
  refine ⟨?_, fun i => ?_⟩
  · exact Set.countable_empty.mono (fun t ht => (ht rfl).elim)
  · have : supp F top (fun t i => top t i) i = ∅ := by
      ext t; simp [supp]
    show #(supp F top (fun t i => top t i) i) < κ i
    rw [this, mk_eq_zero]
    exact lt_trans aleph0_pos (hκ i)

/-- **Lemma 2.1, no hypothesis left**: for countable `R`-domains and
uncountable support bounds, the identity `R × 𝐏 → S` is a projection. -/
theorem lemma_2_1 (hκ : ∀ i, ℵ₀ < κ i) :
    let X := setting F top κ le le_refl le_trans le_one
    IsProjection X.xleC X.sleC (X.stop (topLegal F top κ le le_refl le_trans le_one hκ))
      (X.stop (topLegal F top κ le le_refl le_trans le_one hκ)) id :=
  (setting F top κ le le_refl le_trans le_one).lemma_2_1 _
    (patchLegal F top κ le le_refl le_trans le_one hκ)

instance decEqN [DecidableEq N] :
    DecidableEq (setting F top κ le le_refl le_trans le_one).N :=
  inferInstanceAs (DecidableEq N)

/-- **Lemma 2.2, no hypothesis left.** -/
theorem lemma_2_2 [DecidableEq N] (hκ : ∀ i, ℵ₀ < κ i) (t₀ : N)
    (q₀ : N → Option Bool) (hq₀ : {t | q₀ t ≠ none}.Countable)
    (h₀ : q₀ t₀ = some false) :
    IsProjection ((setting F top κ le le_refl le_trans le_one).dle t₀ q₀)
      ((setting F top κ le le_refl le_trans le_one).sble q₀)
      ((setting F top κ le le_refl le_trans le_one).dtop t₀ q₀ hq₀
        (topLegal F top κ le le_refl le_trans le_one hκ).2)
      ((setting F top κ le le_refl le_trans le_one).sbtop q₀ hq₀
        (topLegal F top κ le le_refl le_trans le_one hκ).2)
      ((setting F top κ le le_refl le_trans le_one).sigma t₀ q₀) :=
  (setting F top κ le le_refl le_trans le_one).lemma_2_2 t₀ q₀ hq₀ h₀ _
    (patchLegal F top κ le le_refl le_trans le_one hκ)

/-- Example bound: countable supports (`κ = ℵ₁`) satisfy the hypothesis. -/
theorem aleph1_ok {I : Type u} : ∀ _ : I, ℵ₀ < (aleph 1 : Cardinal.{u}) :=
  fun _ => by simp

end LemmaMSupports
