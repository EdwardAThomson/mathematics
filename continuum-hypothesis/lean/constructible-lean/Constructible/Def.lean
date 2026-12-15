/-
# First-order formulas of set theory, satisfaction in a set, and the definable powerset

Everything lives in Mathlib's `ZFSet` model. A formula is a Lean term (de Bruijn variables, `ex`
binds variable `0`); its satisfaction in a set `X` is a Lean-level `Prop` with quantifiers
ranging over the members of `X`. So the definable powerset `Def X` needs no internal coding of
syntax: it is the range of a family of `ZFSet.sep`s indexed by a formula and a finite list of
parameters from `X`.

Main results:

* `mem_Def` : `x ∈ Def X ↔ ∃ φ ps, (∀ p ∈ ps, p ∈ X) ∧ x = defSet X φ ps`.
* `subset_of_mem_Def` : every member of `Def X` is a subset of `X`.
* `mem_Def_of_mem` : for transitive `X`, `X ⊆ Def X`.
* `self_mem_Def` : `X ∈ Def X`.
* `isTransitive_Def` : `Def` preserves transitivity.
* `card_Def_le` : `card (Def X) ≤ max ℵ₀ (card X)`.
-/
import Mathlib.SetTheory.ZFC.Rank
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Logic.Small.List
import Mathlib.Data.Countable.Small

universe u

open Cardinal

namespace Constructible

/-- First-order formulas in the language `{∈, =}`, with de Bruijn variables: `ex φ` binds
variable `0` of `φ`, and variable `n + 1` of `φ` is variable `n` outside. -/
inductive Formula : Type
  | mem : ℕ → ℕ → Formula
  | eq : ℕ → ℕ → Formula
  | neg : Formula → Formula
  | and : Formula → Formula → Formula
  | ex : Formula → Formula
  deriving DecidableEq

namespace Formula

/-- Gödel numbering, used only to show that there are countably many formulas. -/
def code : Formula → ℕ
  | mem i j => 5 * Nat.pair i j
  | eq i j => 5 * Nat.pair i j + 1
  | neg φ => 5 * code φ + 2
  | and φ ψ => 5 * Nat.pair (code φ) (code ψ) + 3
  | ex φ => 5 * code φ + 4

theorem code_injective : Function.Injective code := by
  intro φ
  induction φ with
  | mem i j =>
    intro ψ h; cases ψ <;> simp only [code] at h <;> try omega
    case mem k l =>
      have := Nat.pair_eq_pair.1 (by omega : Nat.pair i j = Nat.pair k l)
      rw [this.1, this.2]
  | eq i j =>
    intro ψ h; cases ψ <;> simp only [code] at h <;> try omega
    case eq k l =>
      have := Nat.pair_eq_pair.1 (by omega : Nat.pair i j = Nat.pair k l)
      rw [this.1, this.2]
  | neg φ ih =>
    intro ψ h; cases ψ <;> simp only [code] at h <;> try omega
    case neg ψ => rw [ih (by omega : code φ = code ψ)]
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h; cases ψ <;> simp only [code] at h <;> try omega
    case and ψ₁ ψ₂ =>
      have := Nat.pair_eq_pair.1 (by omega : Nat.pair (code φ₁) (code φ₂) =
        Nat.pair (code ψ₁) (code ψ₂))
      rw [ih₁ this.1, ih₂ this.2]
  | ex φ ih =>
    intro ψ h; cases ψ <;> simp only [code] at h <;> try omega
    case ex ψ => rw [ih (by omega : code φ = code ψ)]

instance : Countable Formula := code_injective.countable

/-- `∀`, as `¬ ∃ ¬`. -/
def all (φ : Formula) : Formula := neg (ex (neg φ))

/-- `→`, as `¬ (φ ∧ ¬ ψ)`. -/
def imp (φ ψ : Formula) : Formula := neg (and φ (neg ψ))

/-- `⊤`, as `x₀ = x₀`. -/
def verum : Formula := eq 0 0

end Formula

/-- Push a new value in front of an environment (variable `0`). -/
def scons (y : ZFSet.{u}) (e : ℕ → ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => y
  | n + 1 => e n

@[simp] theorem scons_zero (y : ZFSet.{u}) (e : ℕ → ZFSet.{u}) : scons y e 0 = y := rfl
@[simp] theorem scons_succ (y : ZFSet.{u}) (e : ℕ → ZFSet.{u}) (n : ℕ) :
    scons y e (n + 1) = e n := rfl

/-- Satisfaction in the structure `(X, ∈)`: quantifiers range over the members of `X`. -/
def Sat (X : ZFSet.{u}) : Formula → (ℕ → ZFSet.{u}) → Prop
  | .mem i j, e => e i ∈ e j
  | .eq i j, e => e i = e j
  | .neg φ, e => ¬ Sat X φ e
  | .and φ ψ, e => Sat X φ e ∧ Sat X ψ e
  | .ex φ, e => ∃ y ∈ X, Sat X φ (scons y e)

section Sat

variable {X : ZFSet.{u}} {e : ℕ → ZFSet.{u}}

@[simp] theorem sat_mem (i j : ℕ) : Sat X (.mem i j) e ↔ e i ∈ e j := Iff.rfl
@[simp] theorem sat_eq (i j : ℕ) : Sat X (.eq i j) e ↔ e i = e j := Iff.rfl
@[simp] theorem sat_neg (φ : Formula) : Sat X (.neg φ) e ↔ ¬ Sat X φ e := Iff.rfl
@[simp] theorem sat_and (φ ψ : Formula) : Sat X (.and φ ψ) e ↔ Sat X φ e ∧ Sat X ψ e := Iff.rfl
@[simp] theorem sat_ex (φ : Formula) : Sat X (.ex φ) e ↔ ∃ y ∈ X, Sat X φ (scons y e) := Iff.rfl

@[simp] theorem sat_all (φ : Formula) : Sat X φ.all e ↔ ∀ y ∈ X, Sat X φ (scons y e) := by
  simp [Formula.all]

@[simp] theorem sat_imp (φ ψ : Formula) : Sat X (φ.imp ψ) e ↔ (Sat X φ e → Sat X ψ e) := by
  simp [Formula.imp]

@[simp] theorem sat_verum : Sat X Formula.verum e := by simp [Formula.verum]

end Sat

/-- The environment for defining a subset: variable `0` is the element being tested, variables
`1, 2, …` are the parameters, and any variable past the parameters is read as variable `0` (so
every variable denotes a member of `X` when the element and the parameters are in `X`). -/
def envOf (y : ZFSet.{u}) (ps : List ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => y
  | n + 1 => ps.getD n y

/-- The subset of `X` defined over `(X, ∈)` by `φ` with parameters `ps`. -/
def defSet (X : ZFSet.{u}) (φ : Formula) (ps : List ZFSet.{u}) : ZFSet.{u} :=
  X.sep fun y => Sat X φ (envOf y ps)

@[simp] theorem mem_defSet {X x : ZFSet.{u}} {φ : Formula} {ps : List ZFSet.{u}} :
    x ∈ defSet X φ ps ↔ x ∈ X ∧ Sat X φ (envOf x ps) := ZFSet.mem_sep

theorem defSet_subset (X : ZFSet.{u}) (φ : Formula) (ps : List ZFSet.{u}) :
    defSet X φ ps ⊆ X := fun _ h => (mem_defSet.1 h).1

/-- The definable powerset: all subsets of `X` definable over `(X, ∈)` with parameters. -/
noncomputable def Def (X : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun p : Formula × List X => defSet X p.1 (p.2.map Subtype.val)

theorem mem_Def {X x : ZFSet.{u}} :
    x ∈ Def X ↔ ∃ (φ : Formula) (ps : List ZFSet.{u}), (∀ p ∈ ps, p ∈ X) ∧ x = defSet X φ ps := by
  constructor
  · rintro h
    obtain ⟨⟨φ, ps⟩, rfl⟩ := ZFSet.mem_range.1 h
    refine ⟨φ, ps.map Subtype.val, ?_, rfl⟩
    intro p hp
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    exact q.2
  · rintro ⟨φ, ps, hps, rfl⟩
    refine ZFSet.mem_range.2 ⟨⟨φ, ps.attach.map fun p => ⟨p.1, hps p.1 p.2⟩⟩, ?_⟩
    simp [List.map_attach_eq_pmap]

theorem defSet_mem_Def {X : ZFSet.{u}} (φ : Formula) {ps : List ZFSet.{u}}
    (hps : ∀ p ∈ ps, p ∈ X) : defSet X φ ps ∈ Def X :=
  mem_Def.2 ⟨φ, ps, hps, rfl⟩

theorem subset_of_mem_Def {X x : ZFSet.{u}} (h : x ∈ Def X) : x ⊆ X := by
  obtain ⟨φ, ps, -, rfl⟩ := mem_Def.1 h
  exact defSet_subset X φ ps

theorem Def_subset_powerset (X : ZFSet.{u}) : Def X ⊆ ZFSet.powerset X :=
  fun _ h => ZFSet.mem_powerset.2 (subset_of_mem_Def h)

/-- `X` itself is definable over `X` (by `x₀ = x₀`). -/
theorem self_mem_Def (X : ZFSet.{u}) : X ∈ Def X := by
  have : defSet X Formula.verum [] = X := by
    ext y
    exact ⟨fun h => (mem_defSet.1 h).1, fun h => mem_defSet.2 ⟨h, sat_verum⟩⟩
  have h := defSet_mem_Def (X := X) Formula.verum (ps := []) (fun p hp => by simp at hp)
  rwa [this] at h

/-- For transitive `X`, each member `x` of `X` is definable over `X` (by `x₀ ∈ x₁`, with
parameter `x`). -/
theorem mem_Def_of_mem {X x : ZFSet.{u}} (hX : X.IsTransitive) (hx : x ∈ X) : x ∈ Def X := by
  have : defSet X (.mem 0 1) [x] = x := by
    ext y
    simp only [mem_defSet, sat_mem]
    exact ⟨fun h => h.2, fun h => ⟨hX.subset_of_mem hx h, h⟩⟩
  exact this ▸ defSet_mem_Def _ (fun p hp => by rw [List.mem_singleton] at hp; exact hp ▸ hx)

theorem subset_Def {X : ZFSet.{u}} (hX : X.IsTransitive) : X ⊆ Def X :=
  fun _ hx => mem_Def_of_mem hX hx

theorem isTransitive_Def {X : ZFSet.{u}} (hX : X.IsTransitive) : (Def X).IsTransitive :=
  fun _ hx _ hy => mem_Def_of_mem hX (subset_of_mem_Def hx hy)

/-- There are at most `max ℵ₀ |X|` definable subsets of `X`. -/
theorem card_Def_le (X : ZFSet.{u}) : ZFSet.card (Def X) ≤ max ℵ₀ (ZFSet.card X) := by
  have h₁ := ZFSet.lift_card_range_le
    (f := fun p : Formula × List X => defSet X p.1 (p.2.map Subtype.val))
  have h₂ : #(Formula × List X) ≤ max ℵ₀ #X := by
    rw [mk_prod]
    refine (mul_le_max _ _).trans (max_le (max_le ?_ ?_) (le_max_left _ _))
    · exact (lift_le_aleph0.2 mk_le_aleph0).trans (le_max_left _ _)
    · rw [lift_uzero]; exact mk_list_le_max _
  rw [← lift_le.{u + 1}]
  refine h₁.trans ?_
  rw [lift_id'.{u, u + 1}, lift_max, lift_aleph0, ← ZFSet.cardinalMk_coe_sort]
  exact h₂

end Constructible
