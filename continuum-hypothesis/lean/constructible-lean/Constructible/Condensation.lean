/-
# Condensation: the collapse of a good hull of `L` is an initial segment of `L`

`IsHull M` lists what the proof of Gödel's condensation uses about a set `M` of sets:
extensionality, Tarski–Vaught witnesses in every `L γ` whose index `γ` is in `M`, a defining code
for every member of `M`, and closure under the defining codes. From these alone:

* `collapse_defSet` : the collapse of a definable set is defined by the same formula over the
  collapse, with collapsed parameters.
* `collapse_L` : `collapse M (L β) = L β̄` for every `β` in `M`, where `β̄` is the collapse of `β`.
-/
import Constructible.Collapse

universe u

open Cardinal

namespace Constructible

open ZFSet

/-! ## List helpers -/

theorem getD_mem_of_forall {α : Type*} {P : α → Prop} {ps : List α} {d : α}
    (hps : ∀ p ∈ ps, P p) (hd : P d) (n : ℕ) : P (ps.getD n d) := by
  induction ps generalizing n with
  | nil => simpa using hd
  | cons p ps ih =>
    cases n with
    | zero => simpa using hps p (by simp)
    | succ n =>
      rw [List.getD_cons_succ]
      exact ih (fun q hq => hps q (by simp [hq])) n

theorem getD_map' {α β : Type*} (f : α → β) (ps : List α) (d : α) (n : ℕ) :
    (ps.map f).getD n (f d) = f (ps.getD n d) := by
  induction ps generalizing n with
  | nil => simp
  | cons p ps ih => cases n <;> simp_all

theorem exists_list_map_eq {α β : Type*} {f : α → β} {P : α → Prop} {qs : List β}
    (h : ∀ q ∈ qs, ∃ p, P p ∧ f p = q) : ∃ ps : List α, (∀ p ∈ ps, P p) ∧ ps.map f = qs := by
  induction qs with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons q qs ih =>
    obtain ⟨p, hp, rfl⟩ := h q (by simp)
    obtain ⟨ps, hps, hmap⟩ := ih fun q hq => h q (by simp [hq])
    exact ⟨p :: ps, by simp_all, by simp [hmap]⟩

theorem envOf_comp (f : ZFSet.{u} → ZFSet.{u}) (w : ZFSet.{u}) (ps : List ZFSet.{u}) :
    envOf (f w) (ps.map f) = f ∘ envOf w ps := by
  funext n
  cases n with
  | zero => rfl
  | succ n => exact getD_map' f ps w n

theorem envOf_mem {P : ZFSet.{u} → Prop} {w : ZFSet.{u}} {ps : List ZFSet.{u}}
    (hw : P w) (hps : ∀ p ∈ ps, P p) (n : ℕ) : P (envOf w ps n) := by
  cases n with
  | zero => exact hw
  | succ n => exact getD_mem_of_forall hps hw n

/-! ## Good hulls -/

/-- What condensation needs from a hull `M`. -/
structure IsHull (M : Set ZFSet.{u}) : Prop where
  ext : IsExtensional M
  tv : ∀ γ : Ordinal.{u}, γ.toZFSet ∈ M → TVClosed (L γ) M
  code : ∀ β : Ordinal.{u}, β.toZFSet ∈ M → ∀ z ∈ M, z ∈ L β →
    ∃ γ < β, γ.toZFSet ∈ M ∧
      ∃ (φ : Formula) (ps : List ZFSet.{u}), (∀ p ∈ ps, p ∈ L γ ∧ p ∈ M) ∧ z = defSet (L γ) φ ps
  defs : ∀ γ : Ordinal.{u}, γ.toZFSet ∈ M → ∀ (φ : Formula) (ps : List ZFSet.{u}),
    (∀ p ∈ ps, p ∈ L γ ∧ p ∈ M) → defSet (L γ) φ ps ∈ M

variable {M : Set ZFSet.{u}}

theorem collapse_defSet (hH : IsHull M) {γ : Ordinal.{u}} (hγ : γ.toZFSet ∈ M) (φ : Formula)
    {ps : List ZFSet.{u}} (hps : ∀ p ∈ ps, p ∈ L γ ∧ p ∈ M) :
    collapse M (defSet (L γ) φ ps) = defSet (collapse M (L γ)) φ (ps.map (collapse M)) := by
  -- satisfaction over `L γ` at `w ∈ L γ ∩ M` equals satisfaction over the collapse at `π w`
  have key : ∀ w, w ∈ L γ → w ∈ M →
      (Sat (collapse M (L γ)) φ (envOf (collapse M w) (ps.map (collapse M))) ↔
        Sat (L γ) φ (envOf w ps)) := by
    intro w hw hwM
    have he : ∀ n, envOf w ps n ∈ L γ ∧ envOf w ps n ∈ M := envOf_mem ⟨hw, hwM⟩ hps
    rw [envOf_comp, ← sat_sep_iff (hH.tv γ hγ) φ he]
    refine (sat_iff_of_iso (X := (L γ).sep (· ∈ M)) (collapse M) ?_ ?_ ?_ ?_ φ ?_).symm
    · intro a ha
      rw [mem_sep] at ha
      exact collapse_mem_collapse ha.1 ha.2
    · intro b hb
      obtain ⟨a, ha, haM, rfl⟩ := mem_collapse.1 hb
      exact ⟨a, mem_sep.2 ⟨ha, haM⟩, rfl⟩
    · intro a ha b hb h
      exact collapse_injOn hH.ext (mem_sep.1 ha).2 (mem_sep.1 hb).2 h
    · intro a ha b _
      exact collapse_mem_collapse_iff hH.ext (mem_sep.1 ha).2
    · intro n
      exact mem_sep.2 (he n)
  ext u
  rw [mem_collapse, mem_defSet]
  constructor
  · rintro ⟨w, hw, hwM, rfl⟩
    rw [mem_defSet] at hw
    exact ⟨collapse_mem_collapse hw.1 hwM, (key w hw.1 hwM).2 hw.2⟩
  · rintro ⟨hu, hsat⟩
    obtain ⟨w, hw, hwM, rfl⟩ := mem_collapse.1 hu
    exact ⟨w, mem_defSet.2 ⟨hw, (key w hw hwM).1 hsat⟩, hwM, rfl⟩

/-- The collapse of an ordinal of `M`, as an ordinal. -/
noncomputable def bar (M : Set ZFSet.{u}) (β : Ordinal.{u}) : Ordinal.{u} :=
  rank (collapse M β.toZFSet)

theorem toZFSet_bar (β : Ordinal.{u}) : (bar M β).toZFSet = collapse M β.toZFSet :=
  (collapse_toZFSet β).symm

theorem bar_lt_bar {γ β : Ordinal.{u}} (h : γ < β) (hγ : γ.toZFSet ∈ M) : bar M γ < bar M β :=
  rank_lt_of_mem (collapse_mem_collapse (Ordinal.toZFSet_mem_toZFSet_iff.2 h) hγ)

theorem exists_of_lt_bar {β δ : Ordinal.{u}} (h : δ < bar M β) :
    ∃ γ < β, γ.toZFSet ∈ M ∧ bar M γ = δ := by
  have : δ.toZFSet ∈ collapse M β.toZFSet := by
    rw [← toZFSet_bar]; exact Ordinal.toZFSet_mem_toZFSet_iff.2 h
  obtain ⟨w, hw, hwM, hcw⟩ := mem_collapse.1 this
  obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hw
  exact ⟨γ, hγ, hwM, by rw [bar, hcw, Ordinal.rank_toZFSet]⟩

/-- **Condensation.** For a good hull `M`, the collapse of `L β ∩ M` is `L β̄`. -/
theorem collapse_L (hH : IsHull M) (β : Ordinal.{u}) (hβ : β.toZFSet ∈ M) :
    collapse M (L β) = L (bar M β) := by
  ext u
  constructor
  · intro hu
    obtain ⟨z, hz, hzM, rfl⟩ := mem_collapse.1 hu
    obtain ⟨γ, hγβ, hγ, φ, ps, hps, rfl⟩ := hH.code β hβ z hzM hz
    have ih := collapse_L hH γ hγ
    rw [collapse_defSet hH hγ φ hps, ih]
    refine Def_L_subset_L (bar_lt_bar hγβ hγ) (defSet_mem_Def φ fun q hq => ?_)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    rw [← ih]
    exact collapse_mem_collapse (hps p hp).1 (hps p hp).2
  · intro hu
    obtain ⟨δ, hδ, hu⟩ := mem_L.1 hu
    obtain ⟨γ, hγβ, hγ, rfl⟩ := exists_of_lt_bar hδ
    have ih := collapse_L hH γ hγ
    obtain ⟨φ, qs, hqs, rfl⟩ := mem_Def.1 hu
    rw [← ih] at hqs ⊢
    obtain ⟨ps, hps, rfl⟩ := exists_list_map_eq (P := fun p => p ∈ L γ ∧ p ∈ M)
      (f := collapse M) fun q hq => by
        obtain ⟨p, hp, hpM, rfl⟩ := mem_collapse.1 (hqs q hq)
        exact ⟨p, ⟨hp, hpM⟩, rfl⟩
    rw [← collapse_defSet hH hγ φ hps]
    exact collapse_mem_collapse (Def_L_subset_L hγβ (defSet_mem_Def φ fun p hp => (hps p hp).1))
      (hH.defs γ hγ φ ps hps)
termination_by β
decreasing_by all_goals assumption

end Constructible
