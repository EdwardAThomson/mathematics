/-
# Mostowski collapse in `ZFSet`, and transfer of satisfaction

For a set `M : Set ZFSet` (any class of sets), `collapse M z = {collapse M w | w ∈ z ∩ M}`.
Note that `collapse M X` is the image of `X ∩ M` under the collapse, whether or not `X ∈ M`.

* `collapse_injOn` : on an extensional `M` the collapse is injective.
* `collapse_mem_collapse_iff` : and it reflects membership.
* `collapse_eq_self_of_transitive` : it is the identity on a transitive set contained in `M`.
* `isOrdinal_collapse` : it sends ordinals to ordinals.
* `sat_congr` : satisfaction only depends on the variables below `φ.bound`.
* `sat_iff_of_iso` : satisfaction is preserved by an `∈`-isomorphism.
* `sat_sep_iff` : Tarski–Vaught: an `M` closed under witnesses is elementary in `X`.
-/
import Constructible.Hierarchy

universe u

open Cardinal

namespace Constructible

open ZFSet

instance small_inter_set (z : ZFSet.{u}) (M : Set ZFSet.{u}) :
    Small.{u} ((z : Set ZFSet.{u}) ∩ M : Set ZFSet.{u}) :=
  haveI : Small.{u} (z : Set ZFSet.{u}) := ZFSet.small_coe z
  small_subset Set.inter_subset_left

/-- The Mostowski collapse of `M`, applied to any set `z`. -/
noncomputable def collapse (M : Set ZFSet.{u}) (z : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun w : ((z : Set ZFSet.{u}) ∩ M : Set ZFSet.{u}) => collapse M w.1
termination_by rank z
decreasing_by exact rank_lt_of_mem w.2.1

variable {M : Set ZFSet.{u}} {x y z w : ZFSet.{u}}

theorem mem_collapse : y ∈ collapse M z ↔ ∃ w ∈ z, w ∈ M ∧ collapse M w = y := by
  rw [collapse, mem_range]
  constructor
  · rintro ⟨⟨w, hwz, hwM⟩, rfl⟩
    exact ⟨w, hwz, hwM, rfl⟩
  · rintro ⟨w, hwz, hwM, rfl⟩
    exact ⟨⟨w, hwz, hwM⟩, rfl⟩

theorem collapse_mem_collapse (hw : w ∈ z) (hM : w ∈ M) : collapse M w ∈ collapse M z :=
  mem_collapse.2 ⟨w, hw, hM, rfl⟩

/-- Members of `M` are told apart by members of `M`. -/
def IsExtensional (M : Set ZFSet.{u}) : Prop :=
  ∀ z ∈ M, ∀ z' ∈ M, (∀ w ∈ M, w ∈ z ↔ w ∈ z') → z = z'

theorem collapse_injOn (hM : IsExtensional M) : Set.InjOn (collapse M) M := by
  intro z hz
  induction z using ZFSet.inductionOn with
  | h z ih =>
    intro z' hz' heq
    refine hM z hz z' hz' fun w hw => ⟨fun hwz => ?_, fun hwz' => ?_⟩
    · obtain ⟨w', hw'z', hw'M, hw'⟩ := mem_collapse.1 (heq ▸ collapse_mem_collapse hwz hw)
      rwa [ih w hwz hw hw'M hw'.symm]
    · obtain ⟨w', hw'z, hw'M, hw'⟩ := mem_collapse.1 (heq.symm ▸ collapse_mem_collapse hwz' hw)
      rwa [← ih w' hw'z hw'M hw hw']

theorem collapse_mem_collapse_iff (hM : IsExtensional M) (hw : w ∈ M) :
    collapse M w ∈ collapse M z ↔ w ∈ z := by
  refine ⟨fun h => ?_, fun h => collapse_mem_collapse h hw⟩
  obtain ⟨w', hw'z, hw'M, hw'⟩ := mem_collapse.1 h
  rwa [collapse_injOn hM hw'M hw hw'] at hw'z

theorem collapse_eq_self (h : ∀ w ∈ y, w ∈ M ∧ collapse M w = w) : collapse M y = y := by
  ext v
  rw [mem_collapse]
  constructor
  · rintro ⟨w, hw, -, rfl⟩
    rwa [(h w hw).2]
  · intro hv
    exact ⟨v, hv, (h v hv).1, (h v hv).2⟩

/-- The collapse is the identity on a transitive set all of whose members are in `M`. -/
theorem collapse_eq_self_of_transitive {T : ZFSet.{u}} (hT : T.IsTransitive)
    (hTM : ∀ w ∈ T, w ∈ M) : ∀ y ∈ T, collapse M y = y := by
  intro y
  induction y using ZFSet.inductionOn with
  | h y ih =>
    intro hy
    exact collapse_eq_self fun w hw =>
      ⟨hTM w (hT.subset_of_mem hy hw), ih w hw (hT.subset_of_mem hy hw)⟩

theorem isOrdinal_collapse (hz : z.IsOrdinal) : (collapse M z).IsOrdinal := by
  induction z using ZFSet.inductionOn with
  | h z ih =>
    rw [isOrdinal_iff_forall_mem_isOrdinal]
    refine ⟨fun v hv u hu => ?_, fun v hv => ?_⟩
    · obtain ⟨w, hwz, hwM, rfl⟩ := mem_collapse.1 hv
      obtain ⟨w', hw'w, hw'M, rfl⟩ := mem_collapse.1 hu
      exact collapse_mem_collapse (hz.mem_trans hw'w hwz) hw'M
    · obtain ⟨w, hwz, -, rfl⟩ := mem_collapse.1 hv
      exact ih w hwz (hz.mem hwz)

/-- The collapse of an ordinal `toZFSet β` is the ordinal `toZFSet (rank (collapse …))`. -/
theorem collapse_toZFSet (β : Ordinal.{u}) :
    collapse M β.toZFSet = (rank (collapse M β.toZFSet)).toZFSet :=
  ((isOrdinal_collapse (isOrdinal_toZFSet β)).toZFSet_rank_eq).symm

/-! ## Satisfaction: free variables, isomorphisms, Tarski–Vaught -/

namespace Formula

/-- One more than the largest free variable (`0` if there is none). -/
def bound : Formula → ℕ
  | mem i j => max i j + 1
  | eq i j => max i j + 1
  | neg φ => bound φ
  | and φ ψ => max (bound φ) (bound ψ)
  | ex φ => bound φ - 1

end Formula

theorem sat_congr {X : ZFSet.{u}} (φ : Formula) {e e' : ℕ → ZFSet.{u}}
    (h : ∀ n < φ.bound, e n = e' n) : Sat X φ e ↔ Sat X φ e' := by
  induction φ generalizing e e' with
  | mem i j =>
    simp only [Formula.bound] at h
    simp only [sat_mem, h i (by omega), h j (by omega)]
  | eq i j =>
    simp only [Formula.bound] at h
    simp only [sat_eq, h i (by omega), h j (by omega)]
  | neg φ ih => simp only [sat_neg, ih h]
  | and φ ψ ihφ ihψ =>
    simp only [Formula.bound] at h
    simp only [sat_and, ihφ fun n hn => h n (by omega), ihψ fun n hn => h n (by omega)]
  | ex φ ih =>
    simp only [Formula.bound] at h
    simp only [sat_ex]
    refine exists_congr fun y => and_congr_right fun _ => ih fun n hn => ?_
    cases n with
    | zero => rfl
    | succ k => exact h k (by omega)

/-- Satisfaction is preserved by an `∈`-isomorphism `f : X → Y`. -/
theorem sat_iff_of_iso {X Y : ZFSet.{u}} (f : ZFSet.{u} → ZFSet.{u})
    (hmaps : ∀ a ∈ X, f a ∈ Y) (hsurj : ∀ b ∈ Y, ∃ a ∈ X, f a = b)
    (hinj : ∀ a ∈ X, ∀ b ∈ X, f a = f b → a = b)
    (hmem : ∀ a ∈ X, ∀ b ∈ X, f a ∈ f b ↔ a ∈ b) (φ : Formula) {e : ℕ → ZFSet.{u}}
    (he : ∀ n, e n ∈ X) : Sat X φ e ↔ Sat Y φ (f ∘ e) := by
  induction φ generalizing e with
  | mem i j => exact (hmem _ (he i) _ (he j)).symm
  | eq i j =>
    exact ⟨fun h => show f (e i) = f (e j) from congrArg f h, fun h => hinj _ (he i) _ (he j) h⟩
  | neg φ ih => simp only [sat_neg, ih he]
  | and φ ψ ihφ ihψ => simp only [sat_and, ihφ he, ihψ he]
  | ex φ ih =>
    have hcomp : ∀ a, f ∘ scons a e = scons (f a) (f ∘ e) := fun a => by
      funext n; cases n <;> rfl
    simp only [sat_ex]
    constructor
    · rintro ⟨a, ha, hsat⟩
      have he' : ∀ n, scons a e n ∈ X := fun n => by cases n <;> simp [ha, he]
      exact ⟨f a, hmaps a ha, by rw [← hcomp]; exact (ih he').1 hsat⟩
    · rintro ⟨b, hb, hsat⟩
      obtain ⟨a, ha, rfl⟩ := hsurj b hb
      have he' : ∀ n, scons a e n ∈ X := fun n => by cases n <;> simp [ha, he]
      exact ⟨a, ha, (ih he').2 (by rw [hcomp]; exact hsat)⟩

/-- Witness closure for `M` in `X`, for environments with finitely many values. -/
def TVClosed (X : ZFSet.{u}) (M : Set ZFSet.{u}) : Prop :=
  ∀ (φ : Formula) (e : ℕ → ZFSet.{u}), (∀ n, e n ∈ X ∧ e n ∈ M) →
    (∃ y ∈ X, Sat X φ (scons y e)) → ∃ y ∈ X, y ∈ M ∧ Sat X φ (scons y e)

/-- Tarski–Vaught: if `M` is closed under witnesses in `X`, then `X ∩ M ≺ X`. -/
theorem sat_sep_iff {X : ZFSet.{u}} (hTV : TVClosed X M) (φ : Formula) {e : ℕ → ZFSet.{u}}
    (he : ∀ n, e n ∈ X ∧ e n ∈ M) : Sat (X.sep (· ∈ M)) φ e ↔ Sat X φ e := by
  induction φ generalizing e with
  | mem i j => rfl
  | eq i j => rfl
  | neg φ ih => simp only [sat_neg, ih he]
  | and φ ψ ihφ ihψ => simp only [sat_and, ihφ he, ihψ he]
  | ex φ ih =>
    simp only [sat_ex]
    have he' : ∀ a ∈ X, a ∈ M → ∀ n, scons a e n ∈ X ∧ scons a e n ∈ M :=
      fun a ha haM n => by cases n <;> simp [ha, haM, he]
    constructor
    · rintro ⟨a, ha, hsat⟩
      rw [mem_sep] at ha
      exact ⟨a, ha.1, (ih (he' a ha.1 ha.2)).1 hsat⟩
    · rintro h
      obtain ⟨a, ha, haM, hsat⟩ := hTV φ e he h
      exact ⟨a, mem_sep.2 ⟨ha, haM⟩, (ih (he' a ha haM)).2 hsat⟩

end Constructible
