/-
`RayoBoolos.AbstractNaming`: the abstract naming theorem of
`large-numbers/SECOND-ORDER-RUNGS.md` §2 (Theorem 1).

For a class `Γ` of formulas that is *admissible for naming*, truth naming
`N_Γ` and Busy Beaver over the oracles `Γ` can describe, `BB_Γ`, bound each
other up to a linear rescaling:

```
BB_Γ ℓ ≤ N_Γ (6ℓ + C),        N_Γ n ≤ BB_Γ (2n + c),
```

with `C, c` absolute constants (the same for every admissible `Γ`).

**What "admissible" means here (`AdmissibleClass`).** The class is abstract: a
type of formulas with a size and a truth predicate under assignments
`ℕ → ℕ` of the number variables (variable `0` is the free variable of a naming
formula; `scons y v` puts `y` in front, de Bruijn style). It must

* contain every `Σ₁` formula `ψ` of first-order arithmetic (`Foundation`'s
  `ArithmeticSemisentence k` with `Hierarchy 𝚺 1`), read on variables
  `ρ : Fin k → ℕ`, at size at most `fSize ψ + k + ∑ ρ i + 1`, with its standard
  meaning;
* be closed under `∧`, `∨` (size `+1`), unbounded `∃` over numbers (size `+1`)
  and `∀ y < x_j` bounded by a variable (size `+ j + 5`);
* have finitely many formulas of each size.

Variable `x_j` is charged `j` symbols. Some such charge is needed: if
variables were free, `x_j = 0` for `j = 0, 1, 2, …` would be infinitely many
inequivalent formulas of one size, contradicting finiteness, and the
structure would have no instances. `sigmaClosure` (end of file) is a concrete
instance, so the hypotheses are consistent.

This is conditions (i)–(iii) of the note with "contains `Δ₀`" strengthened
to "contains `Σ₁`" (equivalent up to the size of a few fixed formulas, since
(iii) closes `Δ₀` under `∃`). No set theory and no second-order syntax is
needed: second-order classes `Σ¹_k`, `Π¹_k` meet these conditions
syntactically, and that is all the theorem uses. Renaming of variables
(condition (iii), second half) is not needed with de Bruijn assignments.

**Oracle machines (`Runs`).** An oracle program is a Mathlib `Code` `c`. After
the oracle answers `as : List Bool`, `c` is run on `encode as`; the result
`Nat.pair 0 v` means "halt with output `v`" and `Nat.pair 1 q` means "ask
whether `q ∈ Y`". `Runs Y c v` says the run against oracle `Y` halts with
output `v`; it is deterministic (`Runs.unique`). As in `BusyBeaver.lean`,
Busy Beaver here counts *outputs*; the note's version counts *steps*, which is
not formalised. The length of program number `e` is `Nat.log2 e` bits.

**Definitions.**
* `Names Γ φ m`: `φ` is true exactly of `m`.
* `Describes Γ θp θm Y`: `θp` defines `Y` and `θm` defines its complement.
* `NΓ Γ n`: the largest number named by a formula of size `≤ n`.
* `BBΓ Γ ℓ`: the largest output of a program `e` run against an oracle `Y`
  described by `(θp, θm)`, with `size θp + size θm + log₂ e ≤ ℓ`.

**Results (all sorry-free).**
* `BBΓ_le_NΓ`: `BBΓ Γ ℓ ≤ NΓ Γ (6ℓ + C)`.
* `NΓ_le_BBΓ`: `NΓ Γ n ≤ BBΓ Γ (2n + c)`.
* `abstract_naming_theorem`: both, with one pair `C, c` for every `Γ`.
* `sigmaClosure`, `sigmaClosure_naming`: the closure of `Σ₁` under the
  operations is admissible, and the theorem holds for it.

`C` and `c` are absolute but not computed: they involve `fSize` of three
`Σ₁` formulas obtained from `Foundation`'s `codeOfPartrec'` and the code
number of the fixed search program.

**Not formalised.** That the second-order classes `Σ¹_k`, `Π¹_k` (or
arithmetic `Σ_{k+1}`) form admissible classes: there is no `ℒ₂` syntax here.
It is a syntactic check on the paper side (the size convention above has to
be adopted).
-/

module

public import RayoBoolos.TruthNaming

@[expose] public section

namespace RayoBoolos.Abstract

open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open Nat.Partrec (Code)
open Encodable

/-! ### Oracle machines -/

/-- Program number `e`. -/
def prog (e : ℕ) : Code := Denumerable.ofNat Code e

/-- `c`, given the answers `as` as its record, asks the queries `qs` in order
and then halts with output `v`. -/
def RunRec (c : Code) (qs : List ℕ) (as : List Bool) (v : ℕ) : Prop :=
  qs.length = as.length ∧
  (∀ j (hj : j < qs.length), Nat.pair 1 qs[j] ∈ c.eval (encode (as.take j))) ∧
  Nat.pair 0 v ∈ c.eval (encode as)

/-- The correct answers of the oracle `Y` to the queries `qs`. -/
noncomputable def answers (Y : Set ℕ) (qs : List ℕ) : List Bool :=
  qs.map fun q => @decide (q ∈ Y) (Classical.dec _)

/-- `c` run against the oracle `Y` halts with output `v`. -/
def Runs (Y : Set ℕ) (c : Code) (v : ℕ) : Prop :=
  ∃ qs, RunRec c qs (answers Y qs) v

lemma answers_take (Y : Set ℕ) (qs : List ℕ) (j : ℕ) :
    (answers Y qs).take j = answers Y (qs.take j) := by
  simp [answers, List.map_take]

lemma pair_inj {a b c d : ℕ} (h : Nat.pair a b = Nat.pair c d) : a = c ∧ b = d := by
  have := congrArg Nat.unpair h
  simp only [Nat.unpair_pair, Prod.mk.injEq] at this
  exact this

/-- Two runs against the same oracle agree on their first `j` queries. -/
lemma RunRec.take_eq {Y : Set ℕ} {c : Code} {qs qs' : List ℕ} {v v' : ℕ}
    (h : RunRec c qs (answers Y qs) v) (h' : RunRec c qs' (answers Y qs') v') :
    ∀ j, j ≤ qs.length → j ≤ qs'.length → qs.take j = qs'.take j := by
  intro j
  induction j with
  | zero => intro _ _; simp
  | succ j ih =>
    intro hj hj'
    have ih' := ih (by omega) (by omega)
    have e1 := h.2.1 j (by omega)
    have e2 := h'.2.1 j (by omega)
    rw [answers_take, ih', ← answers_take] at e1
    have := pair_inj (Part.mem_unique e1 e2)
    rw [List.take_add_one, List.take_add_one, ih', List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega), this.2]

lemma RunRec.length_le {Y : Set ℕ} {c : Code} {qs qs' : List ℕ} {v v' : ℕ}
    (h : RunRec c qs (answers Y qs) v) (h' : RunRec c qs' (answers Y qs') v') :
    qs'.length ≤ qs.length := by
  by_contra hlt
  rw [not_le] at hlt
  have ht := RunRec.take_eq h h' qs.length le_rfl hlt.le
  rw [List.take_length] at ht
  have e1 := h.2.2
  have e2 := h'.2.1 qs.length hlt
  rw [answers_take, ← ht] at e2
  have := pair_inj (Part.mem_unique e1 e2)
  omega

/-- **Determinism.** A run against a fixed oracle has at most one output. -/
theorem Runs.unique {Y : Set ℕ} {c : Code} {v v' : ℕ} (h : Runs Y c v) (h' : Runs Y c v') :
    v = v' := by
  obtain ⟨qs, hq⟩ := h
  obtain ⟨qs', hq'⟩ := h'
  have hl : qs.length = qs'.length := le_antisymm (RunRec.length_le hq' hq) (RunRec.length_le hq hq')
  have ht := RunRec.take_eq hq hq' qs.length le_rfl hl.le
  rw [List.take_length, hl, List.take_length] at ht
  subst ht
  exact (pair_inj (Part.mem_unique hq.2.2 hq'.2.2)).2

/-! ### Admissible classes -/

/-- Put `y` in front of the assignment `v` (de Bruijn index `0`). -/
def scons (y : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => y
  | i + 1 => v i

@[simp] lemma scons_zero (y : ℕ) (v : ℕ → ℕ) : scons y v 0 = y := rfl
@[simp] lemma scons_succ (y : ℕ) (v : ℕ → ℕ) (i : ℕ) : scons y v (i + 1) = v i := rfl

/-- A class of formulas admissible for naming (see the file header). -/
structure AdmissibleClass where
  /-- The formulas of the class. -/
  Form : Type
  /-- Formula size (symbol count). -/
  size : Form → ℕ
  /-- Truth in the intended model under an assignment of the number variables. -/
  Sat : Form → (ℕ → ℕ) → Prop
  finite_size : ∀ n, {φ : Form | size φ ≤ n}.Finite
  /-- Every `Σ₁` formula of arithmetic, read on the variables `ρ`. -/
  sigma1 : ∀ {k : ℕ} (ψ : ArithmeticSemisentence k), Hierarchy 𝚺 1 ψ → (Fin k → ℕ) → Form
  size_sigma1 : ∀ {k : ℕ} (ψ : ArithmeticSemisentence k) (hψ : Hierarchy 𝚺 1 ψ) (ρ : Fin k → ℕ),
    size (sigma1 ψ hψ ρ) ≤ fSize ψ + k + ∑ i, ρ i + 1
  sat_sigma1 : ∀ {k : ℕ} (ψ : ArithmeticSemisentence k) (hψ : Hierarchy 𝚺 1 ψ) (ρ : Fin k → ℕ)
    (v : ℕ → ℕ), Sat (sigma1 ψ hψ ρ) v ↔ ψ.Evalb (M := ℕ) (fun i => v (ρ i))
  and : Form → Form → Form
  size_and : ∀ φ ψ, size (and φ ψ) ≤ size φ + size ψ + 1
  sat_and : ∀ φ ψ v, Sat (and φ ψ) v ↔ Sat φ v ∧ Sat ψ v
  or : Form → Form → Form
  size_or : ∀ φ ψ, size (or φ ψ) ≤ size φ + size ψ + 1
  sat_or : ∀ φ ψ v, Sat (or φ ψ) v ↔ Sat φ v ∨ Sat ψ v
  /-- Unbounded `∃y` over numbers. -/
  ex : Form → Form
  size_ex : ∀ φ, size (ex φ) ≤ size φ + 1
  sat_ex : ∀ φ v, Sat (ex φ) v ↔ ∃ y, Sat φ (scons y v)
  /-- `∀ y < x_j`. -/
  ball : ℕ → Form → Form
  size_ball : ∀ j φ, size (ball j φ) ≤ size φ + j + 5
  sat_ball : ∀ j φ v, Sat (ball j φ) v ↔ ∀ y < v j, Sat φ (scons y v)

namespace AdmissibleClass

variable (Γ : AdmissibleClass)

/-- `φ` names `m`: it is true exactly when its variable `0` is `m`. -/
def Names (φ : Γ.Form) (m : ℕ) : Prop := ∀ v, Γ.Sat φ v ↔ v 0 = m

/-- `(θp, θm)` describes `Y`: `θp` defines `Y`, `θm` defines `ℕ ∖ Y`. -/
def Describes (θp θm : Γ.Form) (Y : Set ℕ) : Prop :=
  ∀ v, (Γ.Sat θp v ↔ v 0 ∈ Y) ∧ (Γ.Sat θm v ↔ v 0 ∉ Y)

variable {Γ}

lemma Names.unique {φ : Γ.Form} {a b : ℕ} (ha : Γ.Names φ a) (hb : Γ.Names φ b) : a = b :=
  (hb fun _ => a).mp ((ha fun _ => a).mpr rfl)

lemma Describes.unique {θp θm : Γ.Form} {Y Z : Set ℕ}
    (hY : Γ.Describes θp θm Y) (hZ : Γ.Describes θp θm Z) : Y = Z := by
  ext x
  exact ((hY fun _ => x).1.symm.trans (hZ fun _ => x).1)

variable (Γ)

/-- Numbers named by formulas of size `≤ n`. -/
def namedSet (n : ℕ) : Set ℕ := {m | ∃ φ : Γ.Form, Γ.size φ ≤ n ∧ Γ.Names φ m}

theorem namedSet_finite (n : ℕ) : (Γ.namedSet n).Finite := by
  have hcover : Γ.namedSet n ⊆ ⋃ φ ∈ {φ : Γ.Form | Γ.size φ ≤ n}, {m | Γ.Names φ m} := by
    rintro m ⟨φ, hφ, hm⟩
    exact Set.mem_biUnion hφ hm
  refine Set.Finite.subset (Set.Finite.biUnion (Γ.finite_size n) fun φ _ => ?_) hcover
  exact Set.Subsingleton.finite fun a ha b hb => Names.unique ha hb

/-- **Truth naming** `N_Γ`. -/
noncomputable def NΓ (n : ℕ) : ℕ := (Γ.namedSet_finite n).toFinset.sup id

/-- Outputs of programs of `≤ ℓ` bits run against oracles described within
the budget `ℓ`. -/
def bbSet (ℓ : ℕ) : Set ℕ :=
  {t | ∃ (θp θm : Γ.Form) (e : ℕ) (Y : Set ℕ),
    Γ.size θp + Γ.size θm + Nat.log2 e ≤ ℓ ∧ Γ.Describes θp θm Y ∧ Runs Y (prog e) t}

lemma lt_two_pow_of_log2_le {e ℓ : ℕ} (h : Nat.log2 e ≤ ℓ) : e < 2 ^ (ℓ + 1) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · exact Nat.two_pow_pos _
  · exact (Nat.log2_lt he.ne').mp (by omega)

theorem bbSet_finite (ℓ : ℕ) : (Γ.bbSet ℓ).Finite := by
  let S := {φ : Γ.Form | Γ.size φ ≤ ℓ}
  have hcover : Γ.bbSet ℓ ⊆ ⋃ θp ∈ S, ⋃ θm ∈ S, ⋃ e ∈ Set.Iio (2 ^ (ℓ + 1)),
      {t | ∃ Y, Γ.Describes θp θm Y ∧ Runs Y (prog e) t} := by
    rintro t ⟨θp, θm, e, Y, hs, hd, hr⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_Iio, exists_prop, S]
    exact ⟨θp, by omega, θm, by omega, e, lt_two_pow_of_log2_le (by omega), Y, hd, hr⟩
  refine Set.Finite.subset ?_ hcover
  refine Set.Finite.biUnion (Γ.finite_size ℓ) fun θp _ => ?_
  refine Set.Finite.biUnion (Γ.finite_size ℓ) fun θm _ => ?_
  refine Set.Finite.biUnion (Set.finite_Iio _) fun e _ => ?_
  refine Set.Subsingleton.finite ?_
  rintro a ⟨Y, hY, ha⟩ b ⟨Z, hZ, hb⟩
  rw [Describes.unique hY hZ] at ha
  exact Runs.unique ha hb

/-- **Busy Beaver over the `Γ`-describable oracles**, `BB_Γ`. -/
noncomputable def BBΓ (ℓ : ℕ) : ℕ := (Γ.bbSet_finite ℓ).toFinset.sup id

variable {Γ}

theorem le_NΓ {n m : ℕ} {φ : Γ.Form} (hs : Γ.size φ ≤ n) (hm : Γ.Names φ m) : m ≤ Γ.NΓ n :=
  Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr ⟨φ, hs, hm⟩)

theorem NΓ_le {n B : ℕ} (h : ∀ m ∈ Γ.namedSet n, m ≤ B) : Γ.NΓ n ≤ B :=
  Finset.sup_le fun m hm => h m ((Set.Finite.mem_toFinset _).mp hm)

theorem le_BBΓ {ℓ t : ℕ} (h : t ∈ Γ.bbSet ℓ) : t ≤ Γ.BBΓ ℓ :=
  Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr h)

theorem BBΓ_le {ℓ B : ℕ} (h : ∀ t ∈ Γ.bbSet ℓ, t ≤ B) : Γ.BBΓ ℓ ≤ B :=
  Finset.sup_le fun t ht => h t ((Set.Finite.mem_toFinset _).mp ht)

end AdmissibleClass

/-! ### `Σ₁` formulas from primitive recursive tests -/

/-- A `Σ₁` formula true at `w` exactly when the test `b` is `true` at `w`. -/
noncomputable def testForm {k : ℕ} (b : List.Vector ℕ k → Bool) : ArithmeticSemisentence k :=
  (codeOfPartrec' fun v => Part.some (bif b v then 0 else 1)) ⇜ (‘0’ :> fun i => #i)

lemma testForm_sigma1 {k : ℕ} (b : List.Vector ℕ k → Bool) : Hierarchy 𝚺 1 (testForm b) := by
  simp [testForm, codeOfPartrec']

lemma testForm_spec {k : ℕ} {b : List.Vector ℕ k → Bool} (hb : Primrec b) (w : Fin k → ℕ) :
    (testForm b).Evalb (M := ℕ) w ↔ b (List.Vector.ofFn w) = true := by
  have hf : Nat.Partrec' fun v : List.Vector ℕ k => Part.some (bif b v then 0 else 1) :=
    Nat.Partrec'.of_part (Primrec.cond hb (Primrec.const 0) (Primrec.const 1)).to_comp.partrec
  have := codeOfPartrec'_spec hf (y := 0) (v := w)
  simp only [testForm, Semiformula.eval_substs]
  rw [show (Semiterm.val w Empty.elim ∘ (‘0’ :> fun i : Fin k => (#i : Semiterm ℒₒᵣ Empty k))) =
      (0 :> w) by
    funext i; cases i using Fin.cases <;> simp]
  change Semiformula.Evalb (0 :> w) _ ↔ _
  rw [this]
  cases b (List.Vector.ofFn w) <;> simp

/-! ### The tests used by the oracle-run formula -/

/-- The record coded by `w`: queries and answers. -/
def record (w : ℕ) : Option (List ℕ × List Bool) := decode w

/-- `haltTest z w x l k`: `w` codes a record `(qs, as)` with `l` queries and
answers, and program `z` with fuel `k` halts on `as` with output `x`. -/
def haltTest (z w x l k : ℕ) : Bool :=
  Option.elim (record w) false fun p =>
    decide (l = p.1.length) && decide (p.2.length = p.1.length) &&
      decide (Code.evaln k (prog z) (encode p.2) = some (Nat.pair 0 x))

/-- `stepTest a z w k i q`: in the record coded by `w`, query `i` is `q` with
answer `a`, and program `z` with fuel `k` asks `q` after the first `i`
answers. -/
def stepTest (a : Bool) (z w k i q : ℕ) : Bool :=
  Option.elim (record w) false fun p =>
    decide (p.1[i]? = some q) && decide (p.2[i]? = some a) &&
      decide (Code.evaln k (prog z) (encode (p.2.take i)) = some (Nat.pair 1 q))

section Primrec

variable {α : Type} [Primcodable α]

lemma deq {β : Type} [Primcodable β] [DecidableEq β] {f g : α → β} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => decide (f a = g a) :=
  Primrec.eq.decide.comp hf hg

lemma record_primrec : Primrec record := Primrec.decode

lemma prog_primrec : Primrec prog := Primrec.ofNat Code

lemma evaln_comp {k : α → ℕ} {c : α → Code} {n : α → ℕ} (hk : Primrec k) (hc : Primrec c)
    (hn : Primrec n) : Primrec fun a => Code.evaln (k a) (c a) (n a) :=
  Code.primrec_evaln.comp ((hk.pair hc).pair hn)

lemma haltTest_primrec {z w x l k : α → ℕ} (hz : Primrec z) (hw : Primrec w) (hx : Primrec x)
    (hl : Primrec l) (hk : Primrec k) :
    Primrec fun a => haltTest (z a) (w a) (x a) (l a) (k a) := by
  unfold haltTest
  refine (Primrec.option_casesOn (record_primrec.comp hw) (Primrec.const false) ?_).of_eq
    (fun a => by cases record (w a) <;> rfl)
  apply Primrec₂.mk
  refine Primrec.and.comp (Primrec.and.comp ?_ ?_) ?_
  · exact deq (hl.comp Primrec.fst) (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
  · exact deq (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
  · refine deq ?_ (Primrec.option_some.comp
      (Primrec₂.natPair.comp (Primrec.const 0) (hx.comp Primrec.fst)))
    exact evaln_comp (hk.comp Primrec.fst) (prog_primrec.comp (hz.comp Primrec.fst))
      (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))

lemma stepTest_primrec (a : Bool) {z w k i q : α → ℕ} (hz : Primrec z) (hw : Primrec w)
    (hk : Primrec k) (hi : Primrec i) (hq : Primrec q) :
    Primrec fun x => stepTest a (z x) (w x) (k x) (i x) (q x) := by
  unfold stepTest
  refine (Primrec.option_casesOn (record_primrec.comp hw) (Primrec.const false) ?_).of_eq
    (fun x => by cases record (w x) <;> rfl)
  apply Primrec₂.mk
  refine Primrec.and.comp (Primrec.and.comp ?_ ?_) ?_
  · exact deq (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd)
      (hi.comp Primrec.fst)) (Primrec.option_some.comp (hq.comp Primrec.fst))
  · exact deq (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd)
      (hi.comp Primrec.fst)) (Primrec.const (some a))
  · refine deq ?_ (Primrec.option_some.comp
      (Primrec₂.natPair.comp (Primrec.const 1) (hq.comp Primrec.fst)))
    exact evaln_comp (hk.comp Primrec.fst) (prog_primrec.comp (hz.comp Primrec.fst))
      (Primrec.encode.comp (Primrec.list_take.comp (hi.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd)))

end Primrec

lemma vget {n : ℕ} (i : Fin n) : Primrec fun v : List.Vector ℕ n => v.get i :=
  Primrec.vector_get.comp Primrec.id (Primrec.const i)

/-- `haltTest` on a vector `(z, w, x, l, k)`. -/
def haltV (v : List.Vector ℕ 5) : Bool := haltTest (v.get 0) (v.get 1) (v.get 2) (v.get 3) (v.get 4)

/-- `stepTest a` on a vector `(z, w, k, i, q)`. -/
def stepV (a : Bool) (v : List.Vector ℕ 5) : Bool :=
  stepTest a (v.get 0) (v.get 1) (v.get 2) (v.get 3) (v.get 4)

lemma haltV_primrec : Primrec haltV :=
  haltTest_primrec (vget 0) (vget 1) (vget 2) (vget 3) (vget 4)

lemma stepV_primrec (a : Bool) : Primrec (stepV a) :=
  stepTest_primrec a (vget 0) (vget 1) (vget 2) (vget 3) (vget 4)

/-- The fixed `Σ₁` formulas. -/
noncomputable def haltF : ArithmeticSemisentence 5 := testForm haltV
noncomputable def stepF (a : Bool) : ArithmeticSemisentence 5 := testForm (stepV a)

lemma haltF_spec (w : Fin 5 → ℕ) :
    haltF.Evalb (M := ℕ) w ↔ haltTest (w 0) (w 1) (w 2) (w 3) (w 4) = true := by
  rw [haltF, testForm_spec haltV_primrec]
  simp [haltV, List.Vector.get_ofFn]

lemma stepF_spec (a : Bool) (w : Fin 5 → ℕ) :
    (stepF a).Evalb (M := ℕ) w ↔ stepTest a (w 0) (w 1) (w 2) (w 3) (w 4) = true := by
  rw [stepF, testForm_spec (stepV_primrec a)]
  simp [stepV, List.Vector.get_ofFn]

/-- `x = bin(e)`, a `Δ₀` formula of size `≤ 6·log₂ e + 3`. -/
noncomputable def binEq (e : ℕ) : ArithmeticSemisentence 1 := “#0 = !!(bin 1 e)”

lemma binEq_sigma1 (e : ℕ) : Hierarchy 𝚺 1 (binEq e) := by simp [binEq]

lemma binEq_spec (e : ℕ) (w : Fin 1 → ℕ) : (binEq e).Evalb (M := ℕ) w ↔ w 0 = e := by
  simp [binEq, val_bin]

lemma fSize_binEq (e : ℕ) : fSize (binEq e) ≤ 6 * Nat.log2 e + 3 := by
  have h2 : fSize (binEq e) = 1 + (1 + tSize (bin 1 e)) := by
    simp [binEq, Semiformula.Operator.eq_def, fSize, Fin.sum_univ_succ, tSize]
  have h3 := tSize_bin_le 1 e
  omega

/-! ### The first inequality: `BB_Γ ℓ ≤ N_Γ (6ℓ + C)` -/

section First

variable (Γ : AdmissibleClass)

/-- Under the binders `q, i, k, l, w, z` (indices `0..5`): query `i` is `q`,
and either the answer is yes and `θp(q)`, or no and `θm(q)`. -/
noncomputable def queryOK (θp θm : Γ.Form) : Γ.Form :=
  Γ.or (Γ.and (Γ.sigma1 (stepF true) (testForm_sigma1 _) ![5, 4, 2, 1, 0]) θp)
    (Γ.and (Γ.sigma1 (stepF false) (testForm_sigma1 _) ![5, 4, 2, 1, 0]) θm)

/-- The oracle-run formula: `∃z w l k [z = bin e ∧ halt(z,w,x,l,k) ∧
∀ i < l ∃q queryOK]`. -/
noncomputable def runForm (θp θm : Γ.Form) (e : ℕ) : Γ.Form :=
  Γ.ex <| Γ.ex <| Γ.ex <| Γ.ex <|
    Γ.and (Γ.and (Γ.sigma1 (binEq e) (binEq_sigma1 e) ![3])
        (Γ.sigma1 haltF (testForm_sigma1 _) ![3, 2, 4, 1, 0]))
      (Γ.ball 1 (Γ.ex (queryOK Γ θp θm)))

/-- The constant `C` of the first inequality. -/
noncomputable def C₁ : ℕ := fSize haltF + fSize (stepF true) + fSize (stepF false) + 80

lemma size_runForm (θp θm : Γ.Form) (e : ℕ) :
    Γ.size (runForm Γ θp θm e) ≤ Γ.size θp + Γ.size θm + 6 * Nat.log2 e + C₁ := by
  have := fSize_binEq e
  have a1 := Γ.size_sigma1 (binEq e) (binEq_sigma1 e) ![3]
  simp at a1
  have a2 := Γ.size_sigma1 haltF (testForm_sigma1 _) ![3, 2, 4, 1, 0]
  simp [Fin.sum_univ_succ] at a2
  have a3 := Γ.size_sigma1 (stepF true) (testForm_sigma1 _) ![5, 4, 2, 1, 0]
  simp [Fin.sum_univ_succ] at a3
  have a4 := Γ.size_sigma1 (stepF false) (testForm_sigma1 _) ![5, 4, 2, 1, 0]
  simp [Fin.sum_univ_succ] at a4
  have hq : Γ.size (queryOK Γ θp θm) ≤ Γ.size θp + Γ.size θm + fSize (stepF true) +
      fSize (stepF false) + 39 := by
    have q := Γ.size_or (Γ.and (Γ.sigma1 (stepF true) (testForm_sigma1 _) ![5, 4, 2, 1, 0]) θp)
      (Γ.and (Γ.sigma1 (stepF false) (testForm_sigma1 _) ![5, 4, 2, 1, 0]) θm)
    have q1 := Γ.size_and (Γ.sigma1 (stepF true) (testForm_sigma1 _) ![5, 4, 2, 1, 0]) θp
    have q2 := Γ.size_and (Γ.sigma1 (stepF false) (testForm_sigma1 _) ![5, 4, 2, 1, 0]) θm
    unfold queryOK
    omega
  have b1 := Γ.size_ex (queryOK Γ θp θm)
  have b2 := Γ.size_ball 1 (Γ.ex (queryOK Γ θp θm))
  have c1 := Γ.size_and (Γ.sigma1 (binEq e) (binEq_sigma1 e) ![3])
    (Γ.sigma1 haltF (testForm_sigma1 _) ![3, 2, 4, 1, 0])
  have c2 := Γ.size_and (Γ.and (Γ.sigma1 (binEq e) (binEq_sigma1 e) ![3])
        (Γ.sigma1 haltF (testForm_sigma1 _) ![3, 2, 4, 1, 0]))
      (Γ.ball 1 (Γ.ex (queryOK Γ θp θm)))
  have d1 := Γ.size_ex (Γ.and (Γ.and (Γ.sigma1 (binEq e) (binEq_sigma1 e) ![3])
        (Γ.sigma1 haltF (testForm_sigma1 _) ![3, 2, 4, 1, 0]))
      (Γ.ball 1 (Γ.ex (queryOK Γ θp θm))))
  have d2 := Γ.size_ex (Γ.ex (Γ.and (Γ.and (Γ.sigma1 (binEq e) (binEq_sigma1 e) ![3])
        (Γ.sigma1 haltF (testForm_sigma1 _) ![3, 2, 4, 1, 0]))
      (Γ.ball 1 (Γ.ex (queryOK Γ θp θm)))))
  have d3 := Γ.size_ex (Γ.ex (Γ.ex (Γ.and (Γ.and (Γ.sigma1 (binEq e) (binEq_sigma1 e) ![3])
        (Γ.sigma1 haltF (testForm_sigma1 _) ![3, 2, 4, 1, 0]))
      (Γ.ball 1 (Γ.ex (queryOK Γ θp θm))))))
  have d4 := Γ.size_ex (Γ.ex (Γ.ex (Γ.ex (Γ.and (Γ.and (Γ.sigma1 (binEq e) (binEq_sigma1 e) ![3])
        (Γ.sigma1 haltF (testForm_sigma1 _) ![3, 2, 4, 1, 0]))
      (Γ.ball 1 (Γ.ex (queryOK Γ θp θm)))))))
  rw [runForm, C₁]
  omega

/-- There is one fuel for finitely many terminating evaluations. -/
lemma common_fuel (c : Code) (inp out : ℕ → ℕ) (n : ℕ)
    (h : ∀ j < n, out j ∈ c.eval (inp j)) :
    ∃ K, ∀ j < n, out j ∈ Code.evaln K c (inp j) := by
  induction n with
  | zero => exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨K₁, hK₁⟩ := ih fun j hj => h j (by omega)
    obtain ⟨K₂, hK₂⟩ := Code.evaln_complete.mp (h n (by omega))
    refine ⟨max K₁ K₂, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact Code.evaln_mono (le_max_left _ _) (hK₁ j hj)
    · exact Code.evaln_mono (le_max_right _ _) hK₂

/-- The semantic core of `runForm`. -/
theorem runs_iff (Y : Set ℕ) (e x : ℕ) :
    (∃ z w l k, z = e ∧ haltTest z w x l k = true ∧
      ∀ i < l, ∃ q, (stepTest true z w k i q = true ∧ q ∈ Y) ∨
        (stepTest false z w k i q = true ∧ q ∉ Y)) ↔ Runs Y (prog e) x := by
  constructor
  · rintro ⟨z, w, l, k, rfl, hh, hs⟩
    cases hr : record w with
    | none => simp [haltTest, hr] at hh
    | some p =>
      obtain ⟨qs, as⟩ := p
      simp only [haltTest, hr, Option.elim, Bool.and_eq_true, decide_eq_true_eq] at hh
      obtain ⟨⟨rfl, hlen⟩, hev⟩ := hh
      have hstep : ∀ i < qs.length, ∃ a, as[i]? = some a ∧ (a = true ↔ qs[i]? ∈ (some '' Y)) ∧
          ∃ q, qs[i]? = some q ∧ Code.evaln k (prog z) (encode (as.take i)) = some (Nat.pair 1 q) := by
        intro i hi
        obtain ⟨q, hq⟩ := hs i hi
        rcases hq with ⟨h1, hqY⟩ | ⟨h1, hqY⟩
        · simp only [stepTest, hr, Option.elim, Bool.and_eq_true, decide_eq_true_eq] at h1
          obtain ⟨⟨h1a, h1b⟩, h1c⟩ := h1
          exact ⟨true, h1b, by simp [h1a, hqY], q, h1a, h1c⟩
        · simp only [stepTest, hr, Option.elim, Bool.and_eq_true, decide_eq_true_eq] at h1
          obtain ⟨⟨h1a, h1b⟩, h1c⟩ := h1
          exact ⟨false, h1b, by simp [h1a, hqY], q, h1a, h1c⟩
      have has : as = answers Y qs := by
        apply List.ext_getElem (by simp [answers, hlen])
        intro i hi1 hi2
        have hi : i < qs.length := by omega
        obtain ⟨a, ha, haY, -⟩ := hstep i hi
        rw [List.getElem?_eq_getElem hi1] at ha
        simp only [Option.some.injEq] at ha
        simp only [answers, List.getElem_map, ha]
        rw [List.getElem?_eq_getElem hi] at haY
        cases a <;> simp at haY ⊢ <;> tauto
      subst has
      refine ⟨qs, ?_, fun j hj => ?_, Code.evaln_sound (by simpa using hev)⟩
      · simp [answers]
      · obtain ⟨a, -, -, q, hq, hev'⟩ := hstep j hj
        rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hq
        rw [hq]
        exact Code.evaln_sound (by simpa using hev')
  · rintro ⟨qs, hlen, hq, hh⟩
    set as := answers Y qs with has
    let n := qs.length
    obtain ⟨K, hK⟩ := common_fuel (prog e) (fun j => encode (as.take j))
      (fun j => if h : j < n then Nat.pair 1 qs[j] else Nat.pair 0 x) (n + 1) (by
        intro j hj
        by_cases h : j < n
        · simp only [h, ↓reduceDIte]; exact hq j h
        · have : j = n := by omega
          subst this
          rw [dif_neg (_root_.lt_irrefl n)]
          rw [List.take_of_length_le (by rw [← hlen])]
          exact hh)
    refine ⟨e, encode (qs, as), n, K, rfl, ?_, fun i hi => ?_⟩
    · have := hK n (by omega)
      rw [dif_neg (_root_.lt_irrefl n)] at this
      rw [List.take_of_length_le (by rw [← hlen])] at this
      simp [haltTest, record, hlen, Option.mem_def.mp this, n]
    · have := hK i (by omega)
      simp only [show i < n from hi, ↓reduceDIte] at this
      have hai : as[i]? = some (@decide (qs[i] ∈ Y) (Classical.dec _)) := by
        simp [has, answers, List.getElem?_map, List.getElem?_eq_getElem hi]
      refine ⟨qs[i], ?_⟩
      by_cases hY : qs[i] ∈ Y
      · left
        refine ⟨?_, hY⟩
        simp only [stepTest, record, encodek, Option.elim, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨List.getElem?_eq_getElem hi, ?_⟩, this⟩
        rw [hai]; simp [hY]
      · right
        refine ⟨?_, hY⟩
        simp only [stepTest, record, encodek, Option.elim, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨List.getElem?_eq_getElem hi, ?_⟩, this⟩
        rw [hai]; simp [hY]

/-- **The oracle-run formula is correct**: if `(θp, θm)` describes `Y`,
`runForm θp θm e` is true at `x` exactly when `e` run against `Y` outputs `x`. -/
theorem sat_runForm {θp θm : Γ.Form} {Y : Set ℕ} (hd : Γ.Describes θp θm Y) (e : ℕ)
    (v : ℕ → ℕ) : Γ.Sat (runForm Γ θp θm e) v ↔ Runs Y (prog e) (v 0) := by
  have hθp : ∀ u : ℕ → ℕ, Γ.Sat θp u ↔ u 0 ∈ Y := fun u => (hd u).1
  have hθm : ∀ u : ℕ → ℕ, Γ.Sat θm u ↔ u 0 ∉ Y := fun u => (hd u).2
  rw [← runs_iff]
  simp only [runForm, queryOK, Γ.sat_ex, Γ.sat_and, Γ.sat_or, Γ.sat_ball, Γ.sat_sigma1,
    hθp, hθm, haltF_spec, stepF_spec, binEq_spec]
  simp [and_assoc]

/-- **Theorem 1, first inequality.** `BB_Γ ℓ ≤ N_Γ (6ℓ + C)`. -/
theorem BBΓ_le_NΓ (ℓ : ℕ) : Γ.BBΓ ℓ ≤ Γ.NΓ (6 * ℓ + C₁) := by
  apply AdmissibleClass.BBΓ_le
  rintro t ⟨θp, θm, e, Y, hs, hd, hr⟩
  refine AdmissibleClass.le_NΓ (φ := runForm Γ θp θm e) ?_ fun v => ?_
  · have := size_runForm Γ θp θm e
    omega
  · rw [sat_runForm Γ hd]
    exact ⟨fun h => Runs.unique h hr, fun h => h ▸ hr⟩

end First

/-! ### The second inequality: `N_Γ n ≤ BB_Γ (2n + c)` -/

/-- The search program's move after answers `as`: halt with output
`len as - 1` once the last answer is yes, otherwise ask `len as`. -/
def searchMove (as : List Bool) : ℕ :=
  if as.reverse.head? = some true then Nat.pair 0 (as.length - 1) else Nat.pair 1 as.length

lemma searchMove_primrec : Primrec searchMove := by
  unfold searchMove
  refine Primrec.ite ?_ ?_ ?_
  · exact Primrec.eq.comp (Primrec.list_head?.comp Primrec.list_reverse) (Primrec.const _)
  · exact Primrec₂.natPair.comp (Primrec.const 0)
      (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))
  · exact Primrec₂.natPair.comp (Primrec.const 1) Primrec.list_length

/-- The search move on codes. -/
def searchNat (n : ℕ) : ℕ := searchMove ((decode (α := List Bool) n).getD [])

lemma exists_searchCode : ∃ c : Code, ∀ as : List Bool,
    c.eval (encode as) = Part.some (searchMove as) := by
  have hp : Primrec searchNat :=
    searchMove_primrec.comp (Primrec.option_getD.comp Primrec.decode (Primrec.const []))
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hp))
  exact ⟨c, fun as => by rw [hc]; simp [searchNat]⟩

/-- The search program "ask `0, 1, 2, …` in turn; output the first yes". -/
noncomputable def searchCode : Code := Classical.choose exists_searchCode

lemma searchCode_eval (as : List Bool) :
    searchCode.eval (encode as) = Part.some (searchMove as) :=
  Classical.choose_spec exists_searchCode as

/-- Its program number. -/
noncomputable def e₀ : ℕ := encode searchCode

lemma prog_e₀ : prog e₀ = searchCode := by simp [prog, e₀]

/-- Against the oracle `{m}`, the search program outputs `m`. -/
theorem runs_search (m : ℕ) : Runs {m} (prog e₀) m := by
  rw [prog_e₀]
  have hans : ∀ j, j ≤ m + 1 → (answers {m} (List.range (m + 1))).take j =
      (List.range j).map fun q => decide (q = m) := by
    intro j hj
    rw [answers_take, List.take_range, Nat.min_eq_left hj]
    simp [answers]
  refine ⟨List.range (m + 1), by simp [answers], fun j hj => ?_, ?_⟩
  · rw [hans j (by simp at hj; omega), searchCode_eval]
    simp only [List.length_range] at hj
    have hjm : j ≤ m := by omega
    have hmove : searchMove ((List.range j).map fun q => decide (q = m)) = Nat.pair 1 j := by
      unfold searchMove
      rw [if_neg]
      · simp
      · rw [List.head?_reverse, List.getLast?_map, List.getLast?_range]
        split <;> (simp; try omega)
    rw [hmove]
    simp
  · have := hans (m + 1) le_rfl
    rw [List.take_of_length_le (by simp [answers])] at this
    rw [this, searchCode_eval]
    have hmove : searchMove ((List.range (m + 1)).map fun q => decide (q = m)) =
        Nat.pair 0 m := by
      unfold searchMove
      rw [if_pos]
      · simp
      · rw [List.head?_reverse, List.getLast?_map, List.getLast?_range]
        simp
    rw [hmove]
    exact Part.mem_some _

/-- `x₀ ≠ x₁`. -/
noncomputable def neqF : ArithmeticSemisentence 2 := “#0 ≠ #1”

lemma neqF_sigma1 : Hierarchy 𝚺 1 neqF := by simp [neqF]

lemma neqF_spec (w : Fin 2 → ℕ) : neqF.Evalb (M := ℕ) w ↔ w 0 ≠ w 1 := by
  simp [neqF]

section Second

variable (Γ : AdmissibleClass)

/-- `θ⁻(x) :≡ ∃y (y ≠ x ∧ φ(y))`. -/
noncomputable def compForm (φ : Γ.Form) : Γ.Form :=
  Γ.ex (Γ.and (Γ.sigma1 neqF neqF_sigma1 ![0, 1]) φ)

/-- The constant `c` of the second inequality. -/
noncomputable def c₂ : ℕ := fSize neqF + 6 + Nat.log2 e₀

/-- **Theorem 1, second inequality.** `N_Γ n ≤ BB_Γ (2n + c)`. -/
theorem NΓ_le_BBΓ (n : ℕ) : Γ.NΓ n ≤ Γ.BBΓ (2 * n + c₂) := by
  apply AdmissibleClass.NΓ_le
  rintro m ⟨φ, hs, hm⟩
  apply AdmissibleClass.le_BBΓ
  refine ⟨φ, compForm Γ φ, e₀, {m}, ?_, fun v => ⟨?_, ?_⟩, runs_search m⟩
  · have h1 := Γ.size_ex (Γ.and (Γ.sigma1 neqF neqF_sigma1 ![0, 1]) φ)
    have h2 := Γ.size_and (Γ.sigma1 neqF neqF_sigma1 ![0, 1]) φ
    have h3 := Γ.size_sigma1 neqF neqF_sigma1 ![0, 1]
    simp [Fin.sum_univ_succ] at h3
    unfold compForm c₂
    omega
  · rw [hm v]; simp
  · have hm' : ∀ u, Γ.Sat φ u ↔ u 0 = m := hm
    simp only [compForm, Γ.sat_ex, Γ.sat_and, Γ.sat_sigma1, neqF_spec, hm',
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, hym⟩ h
      have hy' : y = m := hym
      simp [scons] at hy
      exact hy (hy'.trans h.symm)
    · intro h
      refine ⟨m, ?_, rfl⟩
      simpa [scons] using fun h' => h h'.symm

end Second

/-- **The abstract naming theorem** (`SECOND-ORDER-RUNGS.md` §2, Theorem 1).
There are absolute constants `C, c` such that for every admissible class `Γ`
and all `ℓ, n`: `BB_Γ ℓ ≤ N_Γ (6ℓ + C)` and `N_Γ n ≤ BB_Γ (2n + c)`. -/
theorem abstract_naming_theorem :
    ∃ C c : ℕ, ∀ (Γ : AdmissibleClass) (ℓ n : ℕ),
      Γ.BBΓ ℓ ≤ Γ.NΓ (6 * ℓ + C) ∧ Γ.NΓ n ≤ Γ.BBΓ (2 * n + c) :=
  ⟨C₁, c₂, fun Γ ℓ n => ⟨BBΓ_le_NΓ Γ ℓ, NΓ_le_BBΓ Γ n⟩⟩

/-! ### A concrete admissible class: the hypotheses are consistent

`SForm` is the free closure of the `Σ₁` formulas of arithmetic under `∧`,
`∨`, `∃` and bounded `∀`, with the sizes of `AdmissibleClass` taken with
equality. A variable `x_j` costs `j` symbols (a `Σ₁` atom read on variables
`ρ` costs `∑ ρ i` extra, and `∀ y < x_j` costs `j` extra), so there are
finitely many formulas of each size (`SForm.finite_size`). `sigmaClosure` is
the resulting admissible class; semantically it is just `Σ₁`, so for it
`N_Γ` is `Σ₁` truth naming and Theorem 1 relates it to Busy Beaver over the
`Δ₁` (computable) oracles. Its role here is to show that `AdmissibleClass`
is not vacuous. -/

/-- The free closure of `Σ₁` under `∧`, `∨`, `∃`, bounded `∀`. -/
inductive SForm : Type
  | sig {k : ℕ} (ψ : ArithmeticSemisentence k) (hψ : Hierarchy 𝚺 1 ψ) (ρ : Fin k → ℕ)
  | and (φ ψ : SForm)
  | or (φ ψ : SForm)
  | ex (φ : SForm)
  | ball (j : ℕ) (φ : SForm)

namespace SForm

/-- Symbol count; a variable `x_j` costs `j`. -/
def size : SForm → ℕ
  | @sig k ψ _ ρ => fSize ψ + k + ∑ i, ρ i + 1
  | and φ ψ => size φ + size ψ + 1
  | or φ ψ => size φ + size ψ + 1
  | ex φ => size φ + 1
  | ball j φ => size φ + j + 5

/-- Truth in `ℕ`. -/
def Sat : SForm → (ℕ → ℕ) → Prop
  | sig ψ _ ρ, v => ψ.Evalb (M := ℕ) (fun i => v (ρ i))
  | and φ ψ, v => Sat φ v ∧ Sat ψ v
  | or φ ψ, v => Sat φ v ∨ Sat ψ v
  | ex φ, v => ∃ y, Sat φ (scons y v)
  | ball j φ, v => ∀ y < v j, Sat φ (scons y v)

lemma size_pos (φ : SForm) : 1 ≤ size φ := by
  cases φ <;> simp [size]

/-- The atoms of size `≤ n`. -/
def sigSet (n : ℕ) : Set SForm :=
  {φ | ∃ (k : ℕ) (ψ : ArithmeticSemisentence k) (hψ : Hierarchy 𝚺 1 ψ) (ρ : Fin k → ℕ),
    φ = sig ψ hψ ρ ∧ fSize ψ + k + ∑ i, ρ i + 1 ≤ n}

lemma sigSet_finite (n : ℕ) : (sigSet n).Finite := by
  have hcover : sigSet n ⊆ ⋃ k ∈ Set.Iic n, ⋃ ψ ∈ {ψ : ArithmeticSemisentence k | fSize ψ ≤ n},
      ⋃ ρ ∈ Set.pi Set.univ (fun _ : Fin k => Set.Iic n),
        {φ | ∃ hψ : Hierarchy 𝚺 1 ψ, φ = sig ψ hψ ρ} := by
    rintro φ ⟨k, ψ, hψ, ρ, rfl, hs⟩
    have hρ : ∀ i, ρ i ≤ n := fun i => by
      have := Finset.single_le_sum (f := ρ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ,
      true_implies, exists_prop]
    exact ⟨k, by omega, ψ, by omega, ρ, hρ, hψ, rfl⟩
  refine Set.Finite.subset ?_ hcover
  refine Set.Finite.biUnion (Set.finite_Iic n) fun k _ => ?_
  refine Set.Finite.biUnion (formsUpTo_finite n k) fun ψ _ => ?_
  refine Set.Finite.biUnion (Set.Finite.pi fun _ => Set.finite_Iic n) fun ρ _ => ?_
  refine Set.Subsingleton.finite ?_
  rintro a ⟨h1, rfl⟩ b ⟨h2, rfl⟩
  rfl

theorem finite_size (n : ℕ) : {φ : SForm | size φ ≤ n}.Finite := by
  induction n with
  | zero =>
    convert Set.finite_empty
    ext φ
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact size_pos φ
  | succ n ih =>
    have hcover : {φ : SForm | size φ ≤ n + 1} ⊆ sigSet (n + 1) ∪
        Set.image2 and {φ | size φ ≤ n} {φ | size φ ≤ n} ∪
        Set.image2 or {φ | size φ ≤ n} {φ | size φ ≤ n} ∪
        ex '' {φ | size φ ≤ n} ∪
        ⋃ j ∈ Set.Iic (n + 1), ball j '' {φ | size φ ≤ n} := by
      intro φ hφ
      simp only [Set.mem_setOf_eq] at hφ
      cases φ with
      | sig ψ hψ ρ => exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, ψ, hψ, ρ, rfl, hφ⟩)))
      | and a b =>
        simp only [size] at hφ
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, by simp; omega, b, by simp; omega, rfl⟩)))
      | or a b =>
        simp only [size] at hφ
        exact Or.inl (Or.inl (Or.inr ⟨a, by simp; omega, b, by simp; omega, rfl⟩))
      | ex a =>
        simp only [size] at hφ
        exact Or.inl (Or.inr ⟨a, by simp; omega, rfl⟩)
      | ball j a =>
        simp only [size] at hφ
        refine Or.inr ?_
        simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_image, Set.mem_setOf_eq, exists_prop]
        exact ⟨j, by omega, a, by omega, rfl⟩
    refine Set.Finite.subset ?_ hcover
    refine ((((sigSet_finite _).union (ih.image2 _ ih)).union (ih.image2 _ ih)).union
      (ih.image _)).union ?_
    exact Set.Finite.biUnion (Set.finite_Iic _) fun j _ => ih.image _

end SForm

/-- **The closure of `Σ₁` is an admissible class**, so `AdmissibleClass` is
not vacuous and `abstract_naming_theorem` applies to it. -/
def sigmaClosure : AdmissibleClass where
  Form := SForm
  size := SForm.size
  Sat := SForm.Sat
  finite_size := SForm.finite_size
  sigma1 := fun ψ hψ ρ => SForm.sig ψ hψ ρ
  size_sigma1 := fun _ _ _ => le_rfl
  sat_sigma1 := fun _ _ _ _ => Iff.rfl
  and := SForm.and
  size_and := fun _ _ => le_rfl
  sat_and := fun _ _ _ => Iff.rfl
  or := SForm.or
  size_or := fun _ _ => le_rfl
  sat_or := fun _ _ _ => Iff.rfl
  ex := SForm.ex
  size_ex := fun _ => le_rfl
  sat_ex := fun _ _ => Iff.rfl
  ball := SForm.ball
  size_ball := fun _ _ => le_rfl
  sat_ball := fun _ _ _ => Iff.rfl

theorem sigmaClosure_naming (ℓ n : ℕ) :
    sigmaClosure.BBΓ ℓ ≤ sigmaClosure.NΓ (6 * ℓ + C₁) ∧
      sigmaClosure.NΓ n ≤ sigmaClosure.BBΓ (2 * n + c₂) :=
  ⟨BBΓ_le_NΓ _ ℓ, NΓ_le_BBΓ _ n⟩

end RayoBoolos.Abstract

#print axioms RayoBoolos.Abstract.Runs.unique
#print axioms RayoBoolos.Abstract.sat_runForm
#print axioms RayoBoolos.Abstract.abstract_naming_theorem
#print axioms RayoBoolos.Abstract.sigmaClosure_naming
