/-
The bridge left on paper by `FreilingDarts.MDA`: **`Σ¹₁` names define analytic sets**,
so Proposition 1 (`MDA_1`) holds for actual `Σ¹₁` names, lightface and boldface.

Syntax and semantics are Foundation's second-order logic (`LO.SecondOrder.Semiformula`,
`Semiformula.EvalAux`), the same library as `rayo-lean-boolos`. A formula
`φ : Semiformula L Ξ ξ N n` has `N` bound set variables, `n` bound number variables,
free set variables in `Ξ` and free number variables in `ξ`. Foundation's formulas are in
negation normal form (negation is a defined operation that pushes `∼` to the atoms), so:

* `IsArith φ`: no set quantifier at all (an *arithmetical* formula).
* `IsSigma11 φ`: no universal set quantifier `∀²`. This is the closure of the arithmetical
  formulas under `∧, ∨, ∃¹, ∀¹, ∃²`; it contains the usual normal form `∃X ψ` with `ψ`
  arithmetical (`isSigma11_exs₂`), and every such formula is equivalent to one in normal
  form, but nothing below needs that.

Reals are points of Cantor space `ℕ → Bool` (the set `{k | x k = true}` of `ω`), and an
`N`-tuple of reals is a point of `Fin N → ℕ → Bool`. The number structure is any
`Structure L ℕ`, for instance the standard model of `ℒₒᵣ`; nothing about arithmetic is used.

Main results.
* `measurableSet_defSet_of_isArith`: arithmetical formulas define Borel sets
  (for any values of the number variables and any free-variable parameters).
* `analyticSet_defSet_of_isSigma11`: `Σ¹₁` formulas define analytic sets. Atoms are clopen,
  `∧ ∨ ∃¹ ∀¹` are countable intersections and unions, and `∃²` is a projection
  (a continuous image).
* `analyticSet_name`: a name `φ(n, X)` (one number variable, one set variable) defines, for
  each `n`, an analytic subset of Cantor space.
* `mda1_sigma11`, `da1_sigma11`: Proposition 1 and `DA_1` for any countable family of `Σ¹₁`
  names over any countable language, with any fixed real (set) parameters `F` and number
  parameters `f`: the boldface case is a nonempty `Ξ`, the lightface case `Ξ = ξ = Empty`.
* `mda1_sigma11_lightface`, `mda1_sigma11_boldface`: the two readings of Proposition 1 in
  FREILING-DARTS-AS-NAMING.md, for *all* `Σ¹₁` formulas of second-order arithmetic
  (`ℒₒᵣ`, standard model on `ℕ`) at once; the boldface version takes one real parameter `a`.
-/
import FreilingDarts.MDA
import Foundation.SecondOrder.Semantics
import Foundation.FirstOrder.Arithmetic.Basic.Model
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.Discrete

open Set MeasureTheory

namespace FreilingDarts

open LO LO.FirstOrder

namespace Sigma11

variable {L : Language} {Ξ ξ : Type*}

/-- Arithmetical: no set quantifiers. -/
def IsArith : {N n : ℕ} → SecondOrder.Semiformula L Ξ ξ N n → Prop
  | _, _, .rel _ _ => True
  | _, _, .nrel _ _ => True
  | _, _, .bvar _ _ => True
  | _, _, .nbvar _ _ => True
  | _, _, .fvar _ _ => True
  | _, _, .nfvar _ _ => True
  | _, _, .verum => True
  | _, _, .falsum => True
  | _, _, .and φ ψ => IsArith φ ∧ IsArith ψ
  | _, _, .or φ ψ => IsArith φ ∧ IsArith ψ
  | _, _, .all₁ φ => IsArith φ
  | _, _, .exs₁ φ => IsArith φ
  | _, _, .all₂ _ => False
  | _, _, .exs₂ _ => False

/-- `Σ¹₁` (in negation normal form): no universal set quantifier. -/
def IsSigma11 : {N n : ℕ} → SecondOrder.Semiformula L Ξ ξ N n → Prop
  | _, _, .rel _ _ => True
  | _, _, .nrel _ _ => True
  | _, _, .bvar _ _ => True
  | _, _, .nbvar _ _ => True
  | _, _, .fvar _ _ => True
  | _, _, .nfvar _ _ => True
  | _, _, .verum => True
  | _, _, .falsum => True
  | _, _, .and φ ψ => IsSigma11 φ ∧ IsSigma11 ψ
  | _, _, .or φ ψ => IsSigma11 φ ∧ IsSigma11 ψ
  | _, _, .all₁ φ => IsSigma11 φ
  | _, _, .exs₁ φ => IsSigma11 φ
  | _, _, .all₂ _ => False
  | _, _, .exs₂ φ => IsSigma11 φ

theorem IsArith.isSigma11 {N n : ℕ} {φ : SecondOrder.Semiformula L Ξ ξ N n} (h : IsArith φ) :
    IsSigma11 φ := by
  induction φ with
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | or φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | all₁ φ ih => exact ih h
  | exs₁ φ ih => exact ih h
  | all₂ φ _ => exact h.elim
  | exs₂ φ _ => exact h.elim
  | _ => trivial

/-- The normal form `∃X ψ`, `ψ` arithmetical, is `Σ¹₁`. -/
theorem isSigma11_exs₂ {N n : ℕ} {ψ : SecondOrder.Semiformula L Ξ ξ (N + 1) n}
    (h : IsArith ψ) : IsSigma11 (SecondOrder.Semiformula.exs₂ ψ) :=
  h.isSigma11

/-- The negation of an arithmetical formula is arithmetical. -/
theorem IsArith.neg {N n : ℕ} {φ : SecondOrder.Semiformula L Ξ ξ N n} (h : IsArith φ) :
    IsArith (∼φ) := by
  induction φ with
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | or φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | all₁ φ ih => exact ih h
  | exs₁ φ ih => exact ih h
  | all₂ φ _ => exact h.elim
  | exs₂ φ _ => exact h.elim
  | _ => trivial

/-- Tuples of reals form a Polish space (instance search does not find this unaided). -/
instance polishSpace_tuple {N : ℕ} : PolishSpace (Fin N → Dart) :=
  haveI : PolishSpace Bool := inferInstance
  inferInstance

/-- A tuple of points of Cantor space, read as a tuple of subsets of `ω`. -/
def toSets {N : ℕ} (E : Fin N → Dart) : Fin N → Set ℕ := fun i => {k | E i k = true}

variable [Structure L ℕ]

open scoped Classical

/-- The set of tuples of reals defined by `φ`, under full second-order semantics (set
quantifiers range over all subsets of `ω`), with the free set variables interpreted by `F`,
the free number variables by `f`, and the bound number variables by `e`. -/
def defSet {N n : ℕ} (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ)
    (φ : SecondOrder.Semiformula L Ξ ξ N n) : Set (Fin N → Dart) :=
  {E | SecondOrder.Semiformula.EvalAux (Set.univ : Set (Set ℕ)) F f (toSets E) e φ}

theorem defSet_eq_eval {N n : ℕ} (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ)
    (φ : SecondOrder.Semiformula L Ξ ξ N n) :
    defSet F f e φ = {E | SecondOrder.Semiformula.Eval (Set.univ : Set (Set ℕ)) F f (toSets E) e φ} :=
  rfl

/-- The atomic set `{E | k ∈ E i}` is clopen. -/
theorem isClopen_mem {N : ℕ} (i : Fin N) (k : ℕ) : IsClopen {E : Fin N → Dart | E i k = true} := by
  have hc : Continuous fun E : Fin N → Dart => E i k :=
    (continuous_apply k).comp (continuous_apply i)
  exact (isClopen_discrete {true}).preimage hc

/-- The defined set of each atomic formula is clopen. -/
theorem defSet_rel {N n k : ℕ} (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ) (R : L.Rel k)
    (v : Fin k → Semiterm L ξ n) :
    defSet F f e (.rel R v : SecondOrder.Semiformula L Ξ ξ N n) =
      if Structure.rel R (Semiterm.val e f ∘ v) then univ else ∅ := by
  split_ifs with h <;> ext E <;> simp [defSet, SecondOrder.Semiformula.EvalAux, h]

theorem defSet_nrel {N n k : ℕ} (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ) (R : L.Rel k)
    (v : Fin k → Semiterm L ξ n) :
    defSet F f e (.nrel R v : SecondOrder.Semiformula L Ξ ξ N n) =
      if Structure.rel R (Semiterm.val e f ∘ v) then ∅ else univ := by
  split_ifs with h <;> ext E <;> simp [defSet, SecondOrder.Semiformula.EvalAux, h]

theorem defSet_fvar {N n : ℕ} (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ) (X : Ξ)
    (t : Semiterm L ξ n) :
    defSet F f e (.fvar X t : SecondOrder.Semiformula L Ξ ξ N n) =
      if t.val e f ∈ F X then univ else ∅ := by
  split_ifs with h <;> ext E <;> simp [defSet, SecondOrder.Semiformula.EvalAux, h]

theorem defSet_nfvar {N n : ℕ} (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ) (X : Ξ)
    (t : Semiterm L ξ n) :
    defSet F f e (.nfvar X t : SecondOrder.Semiformula L Ξ ξ N n) =
      if t.val e f ∈ F X then ∅ else univ := by
  split_ifs with h <;> ext E <;> simp [defSet, SecondOrder.Semiformula.EvalAux, h]

theorem defSet_bvar {N n : ℕ} (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ) (X : Fin N)
    (t : Semiterm L ξ n) :
    defSet F f e (.bvar X t : SecondOrder.Semiformula L Ξ ξ N n) =
      {E | E X (t.val e f) = true} := by
  ext E; simp [defSet, SecondOrder.Semiformula.EvalAux, toSets]

theorem defSet_nbvar {N n : ℕ} (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ) (X : Fin N)
    (t : Semiterm L ξ n) :
    defSet F f e (.nbvar X t : SecondOrder.Semiformula L Ξ ξ N n) =
      {E | E X (t.val e f) = true}ᶜ := by
  ext E; simp [defSet, SecondOrder.Semiformula.EvalAux, toSets]

theorem defSet_verum {N n : ℕ} (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ) :
    defSet F f e (.verum : SecondOrder.Semiformula L Ξ ξ N n) = univ := by
  ext E; simp [defSet, SecondOrder.Semiformula.EvalAux]

theorem defSet_falsum {N n : ℕ} (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ) :
    defSet F f e (.falsum : SecondOrder.Semiformula L Ξ ξ N n) = ∅ := by
  ext E; simp [defSet, SecondOrder.Semiformula.EvalAux]

theorem defSet_and {N n : ℕ} (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ)
    (φ ψ : SecondOrder.Semiformula L Ξ ξ N n) :
    defSet F f e (.and φ ψ) = defSet F f e φ ∩ defSet F f e ψ := rfl

theorem defSet_or {N n : ℕ} (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ)
    (φ ψ : SecondOrder.Semiformula L Ξ ξ N n) :
    defSet F f e (.or φ ψ) = defSet F f e φ ∪ defSet F f e ψ := rfl

theorem defSet_all₁ {N n : ℕ} (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ)
    (φ : SecondOrder.Semiformula L Ξ ξ N (n + 1)) :
    defSet F f e (.all₁ φ) = ⋂ x : ℕ, defSet F f (x :> e) φ := by
  ext E; simp [defSet, SecondOrder.Semiformula.EvalAux]

theorem defSet_exs₁ {N n : ℕ} (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ)
    (φ : SecondOrder.Semiformula L Ξ ξ N (n + 1)) :
    defSet F f e (.exs₁ φ) = ⋃ x : ℕ, defSet F f (x :> e) φ := by
  ext E; simp [defSet, SecondOrder.Semiformula.EvalAux]

/-- Reading `Fin.cons x E` as sets gives `X :> toSets E`. -/
theorem toSets_cons {N : ℕ} (x : Dart) (E : Fin N → Dart) :
    toSets (Fin.cons x E : Fin (N + 1) → Dart) = ({k | x k = true} :> toSets E) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- **`∃²` is a projection.** The set defined by `∃X φ` is the image of the set defined by
`φ` under forgetting the first coordinate. -/
theorem defSet_exs₂ {N n : ℕ} (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ)
    (φ : SecondOrder.Semiformula L Ξ ξ (N + 1) n) :
    defSet F f e (.exs₂ φ) = (fun E : Fin (N + 1) → Dart => Fin.tail E) '' defSet F f e φ := by
  classical
  ext E
  simp only [defSet, SecondOrder.Semiformula.EvalAux, mem_setOf_eq, mem_univ, true_and,
    mem_image]
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨Fin.cons (fun k => decide (k ∈ X)) E, ?_, Fin.tail_cons _ _⟩
    rw [toSets_cons]
    have : {k | decide (k ∈ X) = true} = X := by ext k; simp
    rwa [this]
  · rintro ⟨E', hE', rfl⟩
    refine ⟨{k | E' 0 k = true}, ?_⟩
    have : E' = Fin.cons (E' 0) (Fin.tail E') := (Fin.cons_self_tail E').symm
    rw [this, toSets_cons] at hE'
    exact hE'

/-- **Arithmetical formulas define Borel sets**, for any values of the number variables
and of the parameters. -/
theorem measurableSet_defSet_of_isArith {N n : ℕ} (φ : SecondOrder.Semiformula L Ξ ξ N n)
    (hφ : IsArith φ) (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ) :
    MeasurableSet (defSet F f e φ) := by
  induction φ with
  | rel R v => rw [defSet_rel]; split_ifs <;> simp
  | nrel R v => rw [defSet_nrel]; split_ifs <;> simp
  | fvar X t => rw [defSet_fvar]; split_ifs <;> simp
  | nfvar X t => rw [defSet_nfvar]; split_ifs <;> simp
  | bvar X t => rw [defSet_bvar]; exact (isClopen_mem X _).isClosed.measurableSet
  | nbvar X t => rw [defSet_nbvar]; exact (isClopen_mem X _).isClosed.measurableSet.compl
  | verum => rw [defSet_verum]; exact MeasurableSet.univ
  | falsum => rw [defSet_falsum]; exact MeasurableSet.empty
  | and φ ψ ihφ ihψ => rw [defSet_and]; exact (ihφ hφ.1 e).inter (ihψ hφ.2 e)
  | or φ ψ ihφ ihψ => rw [defSet_or]; exact (ihφ hφ.1 e).union (ihψ hφ.2 e)
  | all₁ φ ih => rw [defSet_all₁]; exact MeasurableSet.iInter fun x => ih hφ (x :> e)
  | exs₁ φ ih => rw [defSet_exs₁]; exact MeasurableSet.iUnion fun x => ih hφ (x :> e)
  | all₂ φ _ => exact hφ.elim
  | exs₂ φ _ => exact hφ.elim

/-- **`Σ¹₁` formulas define analytic sets** (Suslin–Lusin), for any values of the number
variables and of the parameters. -/
theorem analyticSet_defSet_of_isSigma11 {N n : ℕ} (φ : SecondOrder.Semiformula L Ξ ξ N n)
    (hφ : IsSigma11 φ) (F : Ξ → Set ℕ) (f : ξ → ℕ) (e : Fin n → ℕ) :
    AnalyticSet (defSet F f e φ) := by
  induction φ with
  | rel R v => rw [defSet_rel]; split_ifs
               · exact isClosed_univ.analyticSet
               · exact analyticSet_empty
  | nrel R v => rw [defSet_nrel]; split_ifs
                · exact analyticSet_empty
                · exact isClosed_univ.analyticSet
  | fvar X t => rw [defSet_fvar]; split_ifs
                · exact isClosed_univ.analyticSet
                · exact analyticSet_empty
  | nfvar X t => rw [defSet_nfvar]; split_ifs
                 · exact analyticSet_empty
                 · exact isClosed_univ.analyticSet
  | bvar X t => rw [defSet_bvar]; exact (isClopen_mem X _).isClosed.analyticSet
  | nbvar X t => rw [defSet_nbvar]; exact (isClopen_mem X _).compl.isClosed.analyticSet
  | verum => rw [defSet_verum]; exact isClosed_univ.analyticSet
  | falsum => rw [defSet_falsum]; exact analyticSet_empty
  | and φ ψ ihφ ihψ =>
    rw [defSet_and, inter_eq_iInter]
    exact AnalyticSet.iInter fun b => by cases b <;> simp [ihφ hφ.1 e, ihψ hφ.2 e]
  | or φ ψ ihφ ihψ =>
    rw [defSet_or, union_eq_iUnion]
    exact AnalyticSet.iUnion fun b => by cases b <;> simp [ihφ hφ.1 e, ihψ hφ.2 e]
  | all₁ φ ih => rw [defSet_all₁]; exact AnalyticSet.iInter fun x => ih hφ (x :> e)
  | exs₁ φ ih => rw [defSet_exs₁]; exact AnalyticSet.iUnion fun x => ih hφ (x :> e)
  | all₂ φ _ => exact hφ.elim
  | exs₂ φ ih =>
    rw [defSet_exs₂]
    exact (ih hφ e).image_of_continuous (continuous_pi fun i => continuous_apply _)

/-- A **name** `φ(n, X)`: one bound number variable `n` and one bound set variable `X`
(the real being named about). For each `n` it defines a subset of Cantor space. -/
def nameSet (F : Ξ → Set ℕ) (f : ξ → ℕ) (φ : SecondOrder.Semiformula L Ξ ξ 1 1) (n : ℕ) :
    Set Dart :=
  {x | SecondOrder.Semiformula.EvalAux (Set.univ : Set (Set ℕ)) F f ![{k | x k = true}] ![n] φ}

theorem nameSet_eq_image (F : Ξ → Set ℕ) (f : ξ → ℕ) (φ : SecondOrder.Semiformula L Ξ ξ 1 1)
    (n : ℕ) : nameSet F f φ n = (fun E : Fin 1 → Dart => E 0) '' defSet F f ![n] φ := by
  ext x
  constructor
  · intro hx
    refine ⟨![x], ?_, rfl⟩
    have : toSets ![x] = ![{k | x k = true}] := by
      funext i; fin_cases i; rfl
    simpa [defSet, nameSet, this] using hx
  · rintro ⟨E, hE, rfl⟩
    have : toSets E = ![{k | E 0 k = true}] := by
      funext i; fin_cases i; rfl
    simpa [defSet, nameSet, this] using hE

/-- Each `Σ¹₁` name defines an analytic subset of Cantor space for every `n`. -/
theorem analyticSet_name (F : Ξ → Set ℕ) (f : ξ → ℕ) {φ : SecondOrder.Semiformula L Ξ ξ 1 1}
    (hφ : IsSigma11 φ) (n : ℕ) : AnalyticSet (nameSet F f φ n) := by
  rw [nameSet_eq_image]
  exact (analyticSet_defSet_of_isSigma11 φ hφ F f ![n]).image_of_continuous (continuous_apply 0)

/-- **Proposition 1 (`MDA_1`) for `Σ¹₁` names.** For any countable family of `Σ¹₁` names
`φ_e(n, X)`, any parameters `F` (reals) and `f` (numbers), and any finite atomless
`μ, ν` on Cantor space, `μ ⊗ ν`-almost every pair of darts has neither dart named from the
other, where `y` is named from `x` by `e` iff `y = {n | φ_e(n, x)}`. -/
theorem mda1_sigma11 {ι : Type*} [Countable ι] (φ : ι → SecondOrder.Semiformula L Ξ ξ 1 1)
    (hφ : ∀ e, IsSigma11 (φ e)) (F : Ξ → Set ℕ) (f : ξ → ℕ)
    (μ ν : Measure Dart) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ]
    [NullSingletonClass ν] :
    ∀ᵐ p ∂(μ.prod ν), ¬ Named (fun e => nameSet F f (φ e)) p.1 p.2 ∧
      ¬ Named (fun e => nameSet F f (φ e)) p.2 p.1 :=
  mda1 (fun e n => analyticSet_name F f (hφ e) n) μ ν

/-- **`DA_1` for `Σ¹₁` names**: some pair of darts has neither named from the other. -/
theorem da1_sigma11 {ι : Type*} [Countable ι] (φ : ι → SecondOrder.Semiformula L Ξ ξ 1 1)
    (hφ : ∀ e, IsSigma11 (φ e)) (F : Ξ → Set ℕ) (f : ξ → ℕ) :
    ∃ x y, ¬ Named (fun e => nameSet F f (φ e)) x y ∧
      ¬ Named (fun e => nameSet F f (φ e)) y x :=
  da1_coin (fun e n => analyticSet_name F f (hφ e) n)

/-! ### Countably many names, and the two readings of Proposition 1 -/

section Countable

/-- An injection of a countable type into `ℕ`. -/
noncomputable def natCode {α : Type*} [Countable α] : α → ℕ :=
  Classical.choose (Countable.exists_injective_nat α)

theorem natCode_injective {α : Type*} [Countable α] : Function.Injective (natCode (α := α)) :=
  Classical.choose_spec (Countable.exists_injective_nat α)

variable [L.Encodable] [Countable Ξ] [Countable ξ]

/-- A Gödel numbering of second-order formulas (for fixed `N, n`), via `Nat.pair`. -/
noncomputable def godel : {N n : ℕ} → SecondOrder.Semiformula L Ξ ξ N n → ℕ
  | _, n, .rel (arity := k) R v =>
      Nat.pair 0 (natCode (⟨k, R, v⟩ : Σ k, L.Rel k × (Fin k → Semiterm L ξ n)))
  | _, n, .nrel (arity := k) R v =>
      Nat.pair 1 (natCode (⟨k, R, v⟩ : Σ k, L.Rel k × (Fin k → Semiterm L ξ n)))
  | _, _, .bvar X t => Nat.pair 2 (Nat.pair X.val (natCode t))
  | _, _, .nbvar X t => Nat.pair 3 (Nat.pair X.val (natCode t))
  | _, _, .fvar X t => Nat.pair 4 (Nat.pair (natCode X) (natCode t))
  | _, _, .nfvar X t => Nat.pair 5 (Nat.pair (natCode X) (natCode t))
  | _, _, .verum => Nat.pair 6 0
  | _, _, .falsum => Nat.pair 7 0
  | _, _, .and φ ψ => Nat.pair 8 (Nat.pair (godel φ) (godel ψ))
  | _, _, .or φ ψ => Nat.pair 9 (Nat.pair (godel φ) (godel ψ))
  | _, _, .all₁ φ => Nat.pair 10 (godel φ)
  | _, _, .exs₁ φ => Nat.pair 11 (godel φ)
  | _, _, .all₂ φ => Nat.pair 12 (godel φ)
  | _, _, .exs₂ φ => Nat.pair 13 (godel φ)

omit [Structure L ℕ] in
theorem godel_injective {N n : ℕ} :
    Function.Injective (godel : SecondOrder.Semiformula L Ξ ξ N n → ℕ) := by
  intro φ ψ h
  induction φ with
  | rel R v =>
    cases ψ <;> simp only [godel, Nat.pair_eq_pair] at h <;> try omega
    have := natCode_injective h.2
    simp only [Sigma.mk.inj_iff] at this
    obtain ⟨rfl, h2⟩ := this
    simp only [heq_eq_eq, Prod.mk.injEq] at h2
    rw [h2.1, h2.2]
  | nrel R v =>
    cases ψ <;> simp only [godel, Nat.pair_eq_pair] at h <;> try omega
    have := natCode_injective h.2
    simp only [Sigma.mk.inj_iff] at this
    obtain ⟨rfl, h2⟩ := this
    simp only [heq_eq_eq, Prod.mk.injEq] at h2
    rw [h2.1, h2.2]
  | bvar X t =>
    cases ψ <;> simp only [godel, Nat.pair_eq_pair] at h <;> try omega
    rw [Fin.ext h.2.1, natCode_injective h.2.2]
  | nbvar X t =>
    cases ψ <;> simp only [godel, Nat.pair_eq_pair] at h <;> try omega
    rw [Fin.ext h.2.1, natCode_injective h.2.2]
  | fvar X t =>
    cases ψ <;> simp only [godel, Nat.pair_eq_pair] at h <;> try omega
    rw [natCode_injective h.2.1, natCode_injective h.2.2]
  | nfvar X t =>
    cases ψ <;> simp only [godel, Nat.pair_eq_pair] at h <;> try omega
    rw [natCode_injective h.2.1, natCode_injective h.2.2]
  | verum => cases ψ <;> simp only [godel, Nat.pair_eq_pair] at h <;> first | rfl | omega
  | falsum => cases ψ <;> simp only [godel, Nat.pair_eq_pair] at h <;> first | rfl | omega
  | and φ₁ φ₂ ih₁ ih₂ =>
    cases ψ <;> simp only [godel, Nat.pair_eq_pair] at h <;> try omega
    rw [ih₁ h.2.1, ih₂ h.2.2]
  | or φ₁ φ₂ ih₁ ih₂ =>
    cases ψ <;> simp only [godel, Nat.pair_eq_pair] at h <;> try omega
    rw [ih₁ h.2.1, ih₂ h.2.2]
  | all₁ φ ih =>
    cases ψ <;> simp only [godel, Nat.pair_eq_pair] at h <;> try omega
    rw [ih h.2]
  | exs₁ φ ih =>
    cases ψ <;> simp only [godel, Nat.pair_eq_pair] at h <;> try omega
    rw [ih h.2]
  | all₂ φ ih =>
    cases ψ <;> simp only [godel, Nat.pair_eq_pair] at h <;> try omega
    rw [ih h.2]
  | exs₂ φ ih =>
    cases ψ <;> simp only [godel, Nat.pair_eq_pair] at h <;> try omega
    rw [ih h.2]

/-- Over a countable language with countably many free variables there are only countably
many second-order formulas. -/
instance countable_semiformula {N n : ℕ} : Countable (SecondOrder.Semiformula L Ξ ξ N n) :=
  godel_injective.countable

end Countable

end Sigma11

open Sigma11

/-- A lightface `Σ¹₁` name of second-order arithmetic: a `Σ¹₁` formula `φ(n, X)` of `ℒₒᵣ`
with no free variables, read in the standard model on `ℕ` with full set quantifiers. -/
abbrev LightfaceName := {φ : SecondOrder.Semiformula ℒₒᵣ Empty Empty 1 1 // IsSigma11 φ}

/-- A boldface `Σ¹₁` name: as `LightfaceName`, plus one free set variable for a real
parameter. -/
abbrev BoldfaceName := {φ : SecondOrder.Semiformula ℒₒᵣ Unit Empty 1 1 // IsSigma11 φ}

/-- The set `{x | φ(n, x)}` named by a lightface name. -/
def lightfaceSet (φ : LightfaceName) (n : ℕ) : Set Dart := nameSet Empty.elim Empty.elim φ.1 n

/-- The set `{x | φ(n, x, a)}` named by a boldface name with parameter `a`. -/
def boldfaceSet (a : Dart) (φ : BoldfaceName) (n : ℕ) : Set Dart :=
  nameSet (fun _ => {k | a k = true}) Empty.elim φ.1 n

/-- Sanity check that the semantics is the intended one: the atomic name `n ∈ X` names,
from `x`, the dart `x` itself. -/
theorem lightfaceSet_mem (n : ℕ) :
    lightfaceSet ⟨.bvar 0 (Semiterm.bvar 0), trivial⟩ n = {x | x n = true} := by
  ext x; simp [lightfaceSet, nameSet, SecondOrder.Semiformula.EvalAux]

/-- ... so the identity is a lightface naming, and `Named` is not vacuous. -/
theorem named_self (x : Dart) : Named lightfaceSet x x :=
  ⟨⟨.bvar 0 (Semiterm.bvar 0), trivial⟩, fun n => by rw [lightfaceSet_mem]; rfl⟩

/-- **Proposition 1, lightface.** For all finite atomless `μ, ν` on Cantor space,
`μ ⊗ ν`-almost every pair of darts has neither named from the other by any `Σ¹₁` formula of
second-order arithmetic. -/
theorem mda1_sigma11_lightface (μ ν : Measure Dart) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] :
    ∀ᵐ p ∂(μ.prod ν), ¬ Named lightfaceSet p.1 p.2 ∧ ¬ Named lightfaceSet p.2 p.1 :=
  mda1_sigma11 (fun φ : LightfaceName => φ.1) (fun φ => φ.2) Empty.elim Empty.elim μ ν

/-- **Proposition 1, boldface.** The same for `Σ¹₁` formulas with any fixed real
parameter `a`. -/
theorem mda1_sigma11_boldface (a : Dart) (μ ν : Measure Dart) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] :
    ∀ᵐ p ∂(μ.prod ν), ¬ Named (boldfaceSet a) p.1 p.2 ∧ ¬ Named (boldfaceSet a) p.2 p.1 :=
  mda1_sigma11 (fun φ : BoldfaceName => φ.1) (fun φ => φ.2) (fun _ => {k | a k = true})
    Empty.elim μ ν

/-- **`DA_1` for all `Σ¹₁` names in a real parameter `a`**, with fair coins. -/
theorem da1_sigma11_boldface (a : Dart) :
    ∃ x y, ¬ Named (boldfaceSet a) x y ∧ ¬ Named (boldfaceSet a) y x :=
  da1_sigma11 (fun φ : BoldfaceName => φ.1) (fun φ => φ.2) (fun _ => {k | a k = true})
    Empty.elim


end FreilingDarts
