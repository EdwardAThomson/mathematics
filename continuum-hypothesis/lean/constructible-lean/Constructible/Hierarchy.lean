/-
# Gödel's constructible hierarchy `L_α` inside `ZFSet`

`L o = ⋃_{a < o} Def (L a)`, the same shape as Mathlib's `vonNeumann` (`V_ o = ⋃_{a<o} 𝒫 (V_ a)`).

Main results:

* `L_zero`, `L_add_one` (`L (o+1) = Def (L o)`), `L_of_isSuccPrelimit` (unions at limits).
* `isTransitive_L`, `L_mem_L` (`a < b → L a ∈ L b`), `L_subset_L` (monotone).
* `L_subset_vonNeumann` : `L o ⊆ V_ o`; so every member of `L o` has rank `< o`.
* `ordinal_mem_L_iff` : the ordinals of `L o` are exactly the ordinals `< o`
  (`toZFSet o = defSet (L o) isOrdinalFormula []`), so `o.toZFSet ∈ L (o + 1)`.
* `Constructible x` / `VEqL` : the class `L` and the axiom `V = L` (as a hypothesis on `ZFSet`).
-/
import Constructible.Def

universe u

open Cardinal Order

namespace Constructible

open ZFSet

/-- The constructible hierarchy. -/
noncomputable def L (o : Ordinal.{u}) : ZFSet.{u} :=
  ⋃ a : Set.Iio o, Def (L a)
termination_by o
decreasing_by exact a.2

variable {a b o : Ordinal.{u}} {x : ZFSet.{u}}

theorem mem_L : x ∈ L o ↔ ∃ a < o, x ∈ Def (L a) := by
  rw [L]; simp

theorem isTransitive_L (o : Ordinal.{u}) : (L o).IsTransitive := by
  rw [L]
  exact .iUnion fun ⟨a, _⟩ => isTransitive_Def (isTransitive_L a)
termination_by o

theorem L_mem_L (h : a < b) : L a ∈ L b :=
  mem_L.2 ⟨a, h, self_mem_Def _⟩

theorem L_subset_L (h : a ≤ b) : L a ⊆ L b :=
  h.eq_or_lt.rec (by rintro rfl; exact subset_rfl) fun h =>
    (isTransitive_L b).subset_of_mem (L_mem_L h)

theorem L_monotone : Monotone L := fun _ _ h => L_subset_L h

@[simp] theorem L_zero : L 0 = ∅ := by
  ext x; simp [mem_L]

theorem Def_L_subset_L (h : a < b) : Def (L a) ⊆ L b :=
  fun _ hx => mem_L.2 ⟨a, h, hx⟩

theorem L_add_one (o : Ordinal.{u}) : L (o + 1) = Def (L o) := by
  ext x
  rw [mem_L]
  constructor
  · rintro ⟨a, ha, hx⟩
    rcases (Order.lt_add_one_iff.1 ha).eq_or_lt with rfl | ha
    · exact hx
    · exact subset_Def (isTransitive_L o) (Def_L_subset_L ha hx)
  · exact fun hx => ⟨o, Order.lt_add_one_iff.2 le_rfl, hx⟩

theorem L_succ (o : Ordinal.{u}) : L (succ o) = Def (L o) := L_add_one o

theorem L_of_isSuccPrelimit (h : IsSuccPrelimit o) : L o = ⋃ a : Set.Iio o, L a := by
  ext x
  simp only [mem_iUnion, Subtype.exists, Set.mem_Iio, exists_prop]
  constructor
  · intro hx
    obtain ⟨a, ha, hx⟩ := mem_L.1 hx
    exact ⟨a + 1, h.add_one_lt ha, by rw [L_add_one]; exact hx⟩
  · rintro ⟨a, ha, hx⟩
    exact L_subset_L ha.le hx

theorem L_subset_vonNeumann (o : Ordinal.{u}) : L o ⊆ V_ o := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := mem_L.1 hx
  exact mem_vonNeumann'.2 ⟨a, ha, (subset_of_mem_Def hx).trans (L_subset_vonNeumann a)⟩
termination_by o

theorem rank_lt_of_mem_L (hx : x ∈ L o) : rank x < o :=
  mem_vonNeumann.1 (L_subset_vonNeumann o hx)

/-! ## Ordinals in `L` -/

/-- `x₀` is a transitive set of transitive sets (a von Neumann ordinal, given foundation). -/
def isOrdinalFormula : Formula :=
  .and
    (.all (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 2)))))
    (.all (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 2)))))))

/-- `isOrdinalFormula` is absolute for transitive sets. -/
theorem sat_isOrdinalFormula {X y : ZFSet.{u}} (hX : X.IsTransitive) (hy : y ∈ X)
    (e : ℕ → ZFSet.{u}) : Sat X isOrdinalFormula (scons y e) ↔ y.IsOrdinal := by
  rw [isOrdinalFormula_iff_forall_mem_isTransitive]
  simp only [isOrdinalFormula, sat_and, sat_all, sat_imp, sat_mem, scons_zero, scons_succ]
  have h₁ : ∀ {z}, z ∈ y → z ∈ X := fun hz => hX.subset_of_mem hy hz
  have h₂ : ∀ {z w}, z ∈ y → w ∈ z → w ∈ X := fun hz hw => hX.subset_of_mem (h₁ hz) hw
  have h₃ : ∀ {z w v}, z ∈ y → w ∈ z → v ∈ w → v ∈ X :=
    fun hz hw hv => hX.subset_of_mem (h₂ hz hw) hv
  constructor
  · rintro ⟨hT, hE⟩
    exact ⟨fun z hz w hw => hT z (h₁ hz) hz w (h₂ hz hw) hw,
      fun z hz w hw v hv => hE z (h₁ hz) hz w (h₂ hz hw) hw v (h₃ hz hw hv) hv⟩
  · rintro ⟨hT, hE⟩
    exact ⟨fun z _ hz w _ hw => hT z hz w hw, fun z _ hz w _ hw v _ hv => hE z hz w hw v hv⟩
where
  isOrdinalFormula_iff_forall_mem_isTransitive {y : ZFSet.{u}} :
      y.IsOrdinal ↔ (∀ z ∈ y, ∀ w ∈ z, w ∈ y) ∧ ∀ z ∈ y, ∀ w ∈ z, ∀ v ∈ w, v ∈ z := by
    rw [isOrdinal_iff_forall_mem_isTransitive]
    rfl

/-- The ordinals of `L o` are exactly the ordinals below `o`. -/
theorem ordinal_mem_L_iff (o : Ordinal.{u}) {y : ZFSet.{u}} :
    y ∈ L o ∧ y.IsOrdinal ↔ ∃ a < o, a.toZFSet = y := by
  constructor
  · rintro ⟨hy, hord⟩
    exact ⟨rank y, rank_lt_of_mem_L hy, hord.toZFSet_rank_eq⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨?_, isOrdinal_toZFSet a⟩
    have : a.toZFSet = defSet (L a) isOrdinalFormula [] := by
      ext y
      rw [mem_defSet, Ordinal.mem_toZFSet_iff]
      constructor
      · rintro ⟨b, hb, rfl⟩
        have hbL := ((ordinal_mem_L_iff a).2 ⟨b, hb, rfl⟩).1
        exact ⟨hbL, (sat_isOrdinalFormula (isTransitive_L a) hbL _).2 (isOrdinal_toZFSet b)⟩
      · rintro ⟨hy, hsat⟩
        exact (ordinal_mem_L_iff a).1 ⟨hy, (sat_isOrdinalFormula (isTransitive_L a) hy _).1 hsat⟩
    rw [this]
    exact Def_L_subset_L ha (defSet_mem_Def _ (by simp))
termination_by o

theorem toZFSet_mem_L (h : a < o) : a.toZFSet ∈ L o :=
  ((ordinal_mem_L_iff o).2 ⟨a, h, rfl⟩).1

theorem toZFSet_mem_L_add_one (o : Ordinal.{u}) : o.toZFSet ∈ L (o + 1) :=
  toZFSet_mem_L (Order.lt_add_one_iff.2 le_rfl)

theorem toZFSet_subset_L (o : Ordinal.{u}) : o.toZFSet ⊆ L o := by
  intro y hy
  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
  exact toZFSet_mem_L ha

/-! ## The class `L` and the axiom `V = L` -/

/-- `x` is constructible: it appears at some level of the hierarchy. -/
def IsConstructible (x : ZFSet.{u}) : Prop := ∃ o, x ∈ L o

/-- The axiom of constructibility for Mathlib's `ZFSet.{u}` model. Lean neither proves nor refutes
it (it is not even about the types Lean uses for reals), so it can only enter as a hypothesis. -/
def VEqL : Prop := ∀ x : ZFSet.{u}, IsConstructible x

theorem isConstructible_toZFSet (o : Ordinal.{u}) : IsConstructible o.toZFSet :=
  ⟨o + 1, toZFSet_mem_L_add_one o⟩

theorem isConstructible_of_mem {x y : ZFSet.{u}} (hy : IsConstructible y) (hx : x ∈ y) :
    IsConstructible x :=
  let ⟨o, ho⟩ := hy
  ⟨o, (isTransitive_L o).subset_of_mem ho hx⟩

end Constructible
