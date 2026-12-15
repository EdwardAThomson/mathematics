/-
`RayoBoolos.ZermeloNumerals`: absolute compact numerals in pure `∈` over
`V_{ω+ω}`, with a variable charge that keeps them linear.

`PureSetNumerals.lean` built `numF n j`, of size `≤ 343·log₂ n + 34`, that
defines `n` *among the von Neumann naturals*, with named variables
`x_{j+1}, x_{j+2}, …`, one new name per binary digit. Two things were
missing before it could serve as the numeral of a `NamingClass`
(`reviews/RAYO-LEAN-DEFINITIONS-CHECK.md`, rows 13 and 14):

1. **A `Nat(x)` guard** (`natF`, `sat_natF`). A bounded formula of `∈, =`
   saying "`x` is a von Neumann natural": `x` is transitive, every element of
   `x` is transitive, and `x` and each of its elements is `∅` or a successor
   `b ∪ {b}`. It is correct in every transitive family of sets (foundation is
   Lean's `ZFSet.mem_wf`). With it, `Nat(x_j) ∧ num n j` is an **absolute**
   definition of `n` (`sat_absNum`): true of a set iff the set is `n`.
2. **A chain whose variable charge stays linear.** Formulas here use
   de Bruijn indices (`BF`). Each binary digit binds one new variable, and the
   recursive call is made at index `0`, so the chain reuses the same index at
   every depth. This is what "alternate two variable names" was for; with de
   Bruijn indices it is automatic. In named form, it is the chain whose
   variables alternate `y, x, y, x, …` .

**Size.** `size φ = sym φ + maxIdx φ`: `sym` is the symbol count of
`ch-naming/ch_formula.py` (atom 3, `¬` 3, `∧` 5, quantifier 4, `∨`, `→`
expanded; the same as `PureSet.SF.size`), and `maxIdx` is the largest
variable index used, i.e. the size of the variable alphabet. Charging the
alphabet once, instead of `j` for every occurrence of `x_j`, keeps the
paper's count per occurrence while still giving finitely many formulas of each
size (`finite_size`), which is all the abstract theorem needs.

**Results.**
* `sym_numB_le`: `sym (numB n j) ≤ 343·log₂ n + 34` (the same 343 as `numF`);
* `size_numB_le`: `size (numB n j) ≤ 343·log₂ n + 39 + j`;
* `sat_numB`: on naturals, `numB n j` holds iff `x_j = n`;
* `sat_natF`: `natF j` (327 symbols, bounded) holds iff `x_j` is a von
  Neumann natural;
* `sat_absNum`, `size_absNum_le`: the guarded numeral is an absolute
  definition of `n` over `V_{ω+ω}`, of size `≤ 343·log₂ n + 371 + j`;
* `numΔ`, `size_numΔ_le`: the same chain with a doubling formula that uses
  bounded quantifiers only (`dblΔ`), so that it is `Σ₁` rather than `Σ₂`;
  it costs 24 more symbols per digit, `D = 367`.

So `D ≤ 343` holds for absolute definitions with the variable alphabet charged.

Truth is in any `Good` family: contains `∅`, closed under adjunction, binary
union, power set and subsets, and transitive. `V_{ω+ω}` is one
(`good_Vωω`), as is every `V_λ` with `λ` a limit `> ω`.
-/

module

public import RayoBoolos.PureSetNumerals

@[expose] public section

namespace RayoBoolos.PureSet

open ZFSet

/-! ### de Bruijn syntax -/

/-- Formulas of `∈, =` with de Bruijn indices: `ex φ` and `all φ` bind index
`0`, and index `i + 1` inside refers to index `i` outside. -/
inductive BF : Type
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | not (φ : BF)
  | and (φ ψ : BF)
  | ex (φ : BF)
  | all (φ : BF)
  deriving DecidableEq

namespace BF

/-- Symbol count, as in `ch-naming/ch_formula.py` and `SF.size`. -/
def sym : BF → ℕ
  | mem _ _ => 3
  | eq _ _ => 3
  | not φ => 3 + sym φ
  | and φ ψ => 5 + sym φ + sym ψ
  | ex φ => 4 + sym φ
  | all φ => 4 + sym φ

/-- The largest variable index used (the size of the variable alphabet). -/
def maxIdx : BF → ℕ
  | mem i j => max i j
  | eq i j => max i j
  | not φ => maxIdx φ
  | and φ ψ => max (maxIdx φ) (maxIdx ψ)
  | ex φ => maxIdx φ
  | all φ => maxIdx φ

/-- Size: symbols plus the variable alphabet. -/
def size (φ : BF) : ℕ := sym φ + maxIdx φ

def or (φ ψ : BF) : BF := not (and (not φ) (not ψ))
def imp (φ ψ : BF) : BF := not (and φ (not ψ))
def iff (φ ψ : BF) : BF := and (imp φ ψ) (imp ψ φ)
/-- `∀y ∈ x_i φ`. -/
def bAll (i : ℕ) (φ : BF) : BF := all (imp (mem 0 (i + 1)) φ)
/-- `∃y ∈ x_i φ`. -/
def bEx (i : ℕ) (φ : BF) : BF := ex (and (mem 0 (i + 1)) φ)

@[simp] lemma sym_or (φ ψ : BF) : sym (or φ ψ) = 14 + sym φ + sym ψ := by simp [or, sym]; omega
@[simp] lemma sym_imp (φ ψ : BF) : sym (imp φ ψ) = 11 + sym φ + sym ψ := by
  simp [imp, sym]; omega
@[simp] lemma maxIdx_or (φ ψ : BF) : maxIdx (or φ ψ) = max (maxIdx φ) (maxIdx ψ) := by
  simp [or, maxIdx]
@[simp] lemma maxIdx_imp (φ ψ : BF) : maxIdx (imp φ ψ) = max (maxIdx φ) (maxIdx ψ) := by
  simp [imp, maxIdx]

/-- Put `a` in front of the assignment (de Bruijn index `0`). -/
def zcons (a : ZFSet) (s : ℕ → ZFSet) : ℕ → ZFSet
  | 0 => a
  | i + 1 => s i

@[simp] lemma zcons_zero (a : ZFSet) (s : ℕ → ZFSet) : zcons a s 0 = a := rfl
@[simp] lemma zcons_succ (a : ZFSet) (s : ℕ → ZFSet) (i : ℕ) : zcons a s (i + 1) = s i := rfl

/-- Truth, with quantifiers over the family `U`. -/
def Sat (U : ZFSet → Prop) : BF → (ℕ → ZFSet) → Prop
  | mem i j, s => s i ∈ s j
  | eq i j, s => s i = s j
  | not φ, s => ¬ Sat U φ s
  | and φ ψ, s => Sat U φ s ∧ Sat U ψ s
  | ex φ, s => ∃ a, U a ∧ Sat U φ (zcons a s)
  | all φ, s => ∀ a, U a → Sat U φ (zcons a s)

variable {U : ZFSet → Prop}

@[simp] lemma sat_mem (i j : ℕ) (s : ℕ → ZFSet) : Sat U (mem i j) s ↔ s i ∈ s j := Iff.rfl
@[simp] lemma sat_eq (i j : ℕ) (s : ℕ → ZFSet) : Sat U (eq i j) s ↔ s i = s j := Iff.rfl
@[simp] lemma sat_not (φ : BF) (s : ℕ → ZFSet) : Sat U (not φ) s ↔ ¬ Sat U φ s := Iff.rfl
@[simp] lemma sat_and (φ ψ : BF) (s : ℕ → ZFSet) :
    Sat U (and φ ψ) s ↔ Sat U φ s ∧ Sat U ψ s := Iff.rfl
@[simp] lemma sat_ex (φ : BF) (s : ℕ → ZFSet) :
    Sat U (ex φ) s ↔ ∃ a, U a ∧ Sat U φ (zcons a s) := Iff.rfl
@[simp] lemma sat_all (φ : BF) (s : ℕ → ZFSet) :
    Sat U (all φ) s ↔ ∀ a, U a → Sat U φ (zcons a s) := Iff.rfl
@[simp] lemma sat_or (φ ψ : BF) (s : ℕ → ZFSet) :
    Sat U (or φ ψ) s ↔ Sat U φ s ∨ Sat U ψ s := by simp [or]; tauto
@[simp] lemma sat_imp (φ ψ : BF) (s : ℕ → ZFSet) :
    Sat U (imp φ ψ) s ↔ (Sat U φ s → Sat U ψ s) := by simp [imp]
@[simp] lemma sat_iff (φ ψ : BF) (s : ℕ → ZFSet) :
    Sat U (iff φ ψ) s ↔ (Sat U φ s ↔ Sat U ψ s) := by simp [iff]; tauto
@[simp] lemma sat_bAll (i : ℕ) (φ : BF) (s : ℕ → ZFSet) :
    Sat U (bAll i φ) s ↔ ∀ a, U a → a ∈ s i → Sat U φ (zcons a s) := by simp [bAll]
@[simp] lemma sat_bEx (i : ℕ) (φ : BF) (s : ℕ → ZFSet) :
    Sat U (bEx i φ) s ↔ ∃ a, U a ∧ a ∈ s i ∧ Sat U φ (zcons a s) := by simp [bEx]

/-! ### Finitely many formulas of each size -/

lemma size_pos (φ : BF) : 3 ≤ sym φ := by
  cases φ <;> simp [sym] <;> omega

theorem finite_size (n : ℕ) : {φ : BF | size φ ≤ n}.Finite := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    let S := {φ : BF | size φ < n}
    have hS : S.Finite := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Set.finite_empty.subset fun φ h => by simp [S] at h
      · exact (ih (n - 1) (by omega)).subset fun φ h => by simp [S] at h ⊢; omega
    let I := Set.Iic n ×ˢ Set.Iic n
    have hI : I.Finite := (Set.finite_Iic n).prod (Set.finite_Iic n)
    have hcover : {φ : BF | size φ ≤ n} ⊆
        ((fun p : ℕ × ℕ => mem p.1 p.2) '' I) ∪ ((fun p : ℕ × ℕ => eq p.1 p.2) '' I) ∪
        (not '' S) ∪ ((fun p : BF × BF => and p.1 p.2) '' (S ×ˢ S)) ∪ (ex '' S) ∪ (all '' S) := by
      intro φ hφ
      simp only [Set.mem_setOf_eq, size] at hφ
      cases φ with
      | mem i j =>
        refine Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl ⟨(i, j), ?_, rfl⟩
        simp [maxIdx] at hφ; simp [I]; omega
      | eq i j =>
        refine Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨(i, j), ?_, rfl⟩
        simp [maxIdx] at hφ; simp [I]; omega
      | not φ =>
        refine Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨φ, ?_, rfl⟩
        simp [sym, maxIdx] at hφ; simp [S, size]; omega
      | and φ ψ =>
        refine Or.inl <| Or.inl <| Or.inr ⟨(φ, ψ), ?_, rfl⟩
        simp [sym, maxIdx] at hφ
        have := size_pos φ; have := size_pos ψ
        simp [S, size]; omega
      | ex φ =>
        refine Or.inl <| Or.inr ⟨φ, ?_, rfl⟩
        simp [sym, maxIdx] at hφ; simp [S, size]; omega
      | all φ =>
        refine Or.inr ⟨φ, ?_, rfl⟩
        simp [sym, maxIdx] at hφ; simp [S, size]; omega
    refine Set.Finite.subset ?_ hcover
    exact ((((hI.image _).union (hI.image _)).union (hS.image _)).union
      ((hS.prod hS).image _)).union (hS.image _) |>.union (hS.image _)

end BF

open BF

/-! ### Good families; `V_{ω+ω}` -/

/-- Families in which the constructions below are correct. -/
structure Good (U : ZFSet → Prop) : Prop extends Closed U where
  trans : ∀ a b, U b → a ∈ b → U a
  sub : ∀ a b, U a → b ⊆ a → U b
  powerset : ∀ a, U a → U (ZFSet.powerset a)
  union : ∀ a b, U a → U b → U (a ∪ b)

/-- `V_{ω+ω}` is good. -/
theorem good_Vωω : Good (fun a : ZFSet => a ∈ V_ (Ordinal.omega0 + Ordinal.omega0)) := by
  have hlim : Order.IsSuccLimit (Ordinal.omega0 + Ordinal.omega0) :=
    Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0
  refine ⟨closed_vonNeumann_omega_add_omega, ?_, ?_, ?_, ?_⟩
  · intro a b hb hab
    exact isTransitive_vonNeumann _ |>.mem_trans hab hb
  · intro a b ha hba
    exact mem_vonNeumann_of_subset hba ha
  · intro a ha
    rw [mem_vonNeumann] at ha ⊢
    rw [rank_powerset]
    exact hlim.succ_lt ha
  · intro a b ha hb
    rw [mem_vonNeumann] at ha hb ⊢
    rw [rank_union]
    exact max_lt ha hb

/-! ### `Nat(x)` -/

/-- `x_i` is transitive: `∀y ∈ x ∀z ∈ y (z ∈ x)`. -/
def transF (i : ℕ) : BF := bAll i (bAll 0 (mem 0 (i + 2)))

/-- `x_i` is `∅` or a successor: `¬∃y ∈ x (y = y) ∨ ∃b ∈ x (∀z ∈ x (z ∈ b ∨ z = b) ∧ ∀z ∈ b (z ∈ x))`. -/
def zsF (i : ℕ) : BF :=
  or (not (bEx i (eq 0 0)))
    (bEx i (and (bAll (i + 1) (or (mem 0 1) (eq 0 1))) (bAll 0 (mem 0 (i + 2)))))

/-- **`Nat(x_i)`**: `x_i` and its elements are transitive, and `x_i` and its
elements are `∅` or successors. A bounded formula. -/
def natF (i : ℕ) : BF := and (and (transF i) (zsF i)) (bAll i (and (transF 0) (zsF 0)))

lemma sym_natF (i : ℕ) : sym (natF i) = 327 := by
  simp [natF, transF, zsF, bAll, bEx, sym]

lemma maxIdx_natF (i : ℕ) : maxIdx (natF i) ≤ i + 2 := by
  simp [natF, transF, zsF, bAll, bEx, maxIdx]

/-- The semantic content of `Nat`. -/
def IsTransS (a : ZFSet) : Prop := ∀ y ∈ a, ∀ z ∈ y, z ∈ a
def ZSS (a : ZFSet) : Prop := a = ∅ ∨ ∃ b ∈ a, (∀ z ∈ a, z ∈ b ∨ z = b) ∧ ∀ z ∈ b, z ∈ a
def NatS (a : ZFSet) : Prop := IsTransS a ∧ ZSS a ∧ ∀ y ∈ a, IsTransS y ∧ ZSS y

lemma natS_iff (a : ZFSet) : NatS a ↔ ∃ k, a = vn k := by
  constructor
  · intro h
    induction a using ZFSet.inductionOn with
    | _ a ih =>
      obtain ⟨ht, hz, hel⟩ := h
      rcases hz with rfl | ⟨b, hb, hcov, hsub⟩
      · exact ⟨0, rfl⟩
      · have hNb : NatS b := by
          refine ⟨(hel b hb).1, (hel b hb).2, fun y hy => hel y (ht b hb y hy)⟩
        obtain ⟨k, rfl⟩ := ih b hb hNb
        refine ⟨k + 1, ?_⟩
        ext z
        simp only [vn, mem_insert_iff]
        constructor
        · intro hz; rcases hcov z hz with h | h
          · exact Or.inr h
          · exact Or.inl h
        · rintro (rfl | h)
          · exact hb
          · exact hsub z h
  · rintro ⟨k, rfl⟩
    have htr : ∀ k, IsTransS (vn k) := by
      intro k y hy z hz
      obtain ⟨i, hi, rfl⟩ := mem_vn.mp hy
      obtain ⟨j, hj, rfl⟩ := mem_vn.mp hz
      exact vn_mem_vn.mpr (by omega)
    have hzs : ∀ k, ZSS (vn k) := by
      intro k
      cases k with
      | zero => exact Or.inl rfl
      | succ k =>
        refine Or.inr ⟨vn k, vn_mem_vn.mpr (by omega), fun z hz => ?_, fun z hz => ?_⟩
        · obtain ⟨i, hi, rfl⟩ := mem_vn.mp hz
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
          · exact Or.inl (vn_mem_vn.mpr h)
          · exact Or.inr rfl
        · obtain ⟨i, hi, rfl⟩ := mem_vn.mp hz
          exact vn_mem_vn.mpr (by omega)
    refine ⟨htr k, hzs k, fun y hy => ?_⟩
    obtain ⟨i, -, rfl⟩ := mem_vn.mp hy
    exact ⟨htr i, hzs i⟩

section Sem

variable {U : ZFSet → Prop}

lemma sat_transF (hU : Good U) (i : ℕ) (s : ℕ → ZFSet) (hs : U (s i)) :
    Sat U (transF i) s ↔ IsTransS (s i) := by
  simp only [transF, sat_bAll, sat_mem, zcons_zero, zcons_succ, IsTransS]
  constructor
  · intro h y hy z hz
    have hyU := hU.trans _ _ hs hy
    exact h y hyU hy z (hU.trans _ _ hyU hz) hz
  · intro h y _ hy z _ hz
    exact h y hy z hz

lemma sat_zsF (hU : Good U) (i : ℕ) (s : ℕ → ZFSet) (hs : U (s i)) :
    Sat U (zsF i) s ↔ ZSS (s i) := by
  simp only [zsF, sat_or, sat_not, sat_bEx, sat_eq, sat_and, sat_bAll, sat_mem, zcons_zero,
    zcons_succ, ZSS]
  have hempty : (¬ ∃ a, U a ∧ a ∈ s i ∧ True) ↔ s i = ∅ := by
    rw [eq_empty]
    constructor
    · intro h y hy
      exact h ⟨y, hU.trans _ _ hs hy, hy, trivial⟩
    · rintro h ⟨y, -, hy, -⟩
      exact h y hy
  simp only [and_true] at hempty
  simp only [and_true, hempty]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨b, -, hb, h1, h2⟩
    have hbU := hU.trans _ _ hs hb
    exact ⟨b, hb, fun z hz => h1 z (hU.trans _ _ hs hz) hz,
      fun z hz => h2 z (hU.trans _ _ hbU hz) hz⟩
  · rintro ⟨b, hb, h1, h2⟩
    exact ⟨b, hU.trans _ _ hs hb, hb, fun z _ hz => h1 z hz, fun z _ hz => h2 z hz⟩

/-- **`Nat(x_i)` is correct**: in a good family it holds iff `x_i` is a
von Neumann natural. -/
theorem sat_natF (hU : Good U) (i : ℕ) (s : ℕ → ZFSet) (hs : U (s i)) :
    Sat U (natF i) s ↔ ∃ k, s i = vn k := by
  rw [← natS_iff]
  simp only [natF, sat_and, sat_bAll, sat_transF hU i s hs, sat_zsF hU i s hs, NatS]
  rw [and_assoc]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · intro h y hy
    have hyU := hU.trans _ _ hs hy
    have := h y hyU hy
    rwa [sat_transF hU 0 _ (by simpa using hyU), sat_zsF hU 0 _ (by simpa using hyU)] at this
  · intro h y hyU hy
    rw [sat_transF hU 0 _ (by simpa using hyU), sat_zsF hU 0 _ (by simpa using hyU)]
    exact h y hy

end Sem

/-! ### Doubling, de Bruijn form -/

/-- `low(v)`: `v ∈ y`. -/
def lowB (y v : ℕ) : BF := mem v y

/-- `high(v)`: `v ∈ x`, `v ∉ y`, and if `b` also `v ≠ y`. -/
def highB (b : Bool) (y x v : ℕ) : BF :=
  if b then and (and (mem v x) (not (mem v y))) (not (eq v y))
  else and (mem v x) (not (mem v y))

/-- `Dbl_b(y, x)`, the formula `dblF` of `PureSetNumerals.lean` with de Bruijn
indices: `y`, `x` are the free indices. -/
def dblB (b : Bool) (y x : ℕ) : BF :=
  ex <| and (and
    -- ∀a (a ∈ x → (b ∧ a = y) ∨ ∃p (p ∈ M ∧ a ∈ p));  a = 0, M = 1
    (all (imp (mem 0 (x + 2))
      (if b then or (eq 0 (y + 2)) (ex (and (mem 0 2) (mem 1 0)))
       else ex (and (mem 0 2) (mem 1 0)))))
    -- ∀p ∀q ∀a ((p ∈ M ∧ q ∈ M) ∧ (a ∈ p ∧ a ∈ q) → p = q);  a = 0, q = 1, p = 2, M = 3
    (all (all (all (imp (and (and (mem 2 3) (mem 1 3)) (and (mem 0 2) (mem 0 1)))
      (eq 2 1))))))
    -- ∀p (p ∈ M → …);  p = 0, M = 1
    (all (imp (mem 0 1)
      (and (and (ex (and (mem 0 1) (lowB (y + 3) 0)))
                (ex (and (mem 0 1) (highB b (y + 3) (x + 3) 0))))
        -- ∀a ∀c;  c = 0, a = 1, p = 2
        (all (all (imp (and (mem 1 2) (mem 0 2))
          (and (imp (and (lowB (y + 4) 1) (lowB (y + 4) 0)) (eq 1 0))
            (imp (and (highB b (y + 4) (x + 4) 1) (highB b (y + 4) (x + 4) 0)) (eq 1 0)))))))))

lemma sym_dblB_false (y x : ℕ) : sym (dblB false y x) = 276 := by
  simp [dblB, highB, lowB, sym]

lemma sym_dblB_true (y x : ℕ) : sym (dblB true y x) = 326 := by
  simp [dblB, highB, lowB, sym]

lemma sym_dblB_le (b : Bool) (y x : ℕ) : sym (dblB b y x) ≤ 326 := by
  cases b
  · rw [sym_dblB_false]; omega
  · rw [sym_dblB_true]

lemma maxIdx_dblB (b : Bool) (y x : ℕ) : maxIdx (dblB b y x) ≤ max y x + 4 := by
  cases b <;> simp [dblB, highB, lowB, maxIdx] <;> omega

lemma sat_dblB_iff (U : ZFSet → Prop) (b : Bool) {y x : ℕ}
    (s : ℕ → ZFSet) {m k : ℕ} (hsy : s y = vn m) (hsx : s x = vn k) :
    Sat U (dblB b y x) s ↔ ∃ M, U M ∧ MatchCond U b m k M := by
  cases b <;> simp [dblB, highB, lowB, MatchCond, Low, High, hsy, hsx, and_assoc]

/-! ### Doubling with bounded quantifiers only

`dblB` has two unbounded universal blocks (`∀p ∀q ∀a (…)` and `∀a ∀c (…)`),
so it is `Σ₂`-shaped, not `Σ₁`. `dblΔ` writes them as bounded quantifiers
`∀p ∈ M ∀q ∈ M ∀a ∈ p` and `∀a ∈ p ∀c ∈ p`, so `∃M (bounded)` is `Σ₁`. This
costs 24 more symbols per binary digit. -/

def dblΔ (b : Bool) (y x : ℕ) : BF :=
  ex <| and (and
    (all (imp (mem 0 (x + 2))
      (if b then or (eq 0 (y + 2)) (ex (and (mem 0 2) (mem 1 0)))
       else ex (and (mem 0 2) (mem 1 0)))))
    -- ∀p ∈ M ∀q ∈ M ∀a ∈ p (a ∈ q → p = q);  a = 0, q = 1, p = 2, M = 3
    (bAll 0 (bAll 1 (bAll 1 (imp (mem 0 1) (eq 2 1))))))
    (bAll 0
      (and (and (ex (and (mem 0 1) (lowB (y + 3) 0)))
                (ex (and (mem 0 1) (highB b (y + 3) (x + 3) 0))))
        -- ∀a ∈ p ∀c ∈ p;  c = 0, a = 1, p = 2
        (bAll 0 (bAll 1
          (and (imp (and (lowB (y + 4) 1) (lowB (y + 4) 0)) (eq 1 0))
            (imp (and (highB b (y + 4) (x + 4) 1) (highB b (y + 4) (x + 4) 0)) (eq 1 0)))))))

lemma sym_dblΔ_false (y x : ℕ) : sym (dblΔ false y x) = 300 := by
  simp [dblΔ, bAll, highB, lowB, sym]

lemma sym_dblΔ_true (y x : ℕ) : sym (dblΔ true y x) = 350 := by
  simp [dblΔ, bAll, highB, lowB, sym]

lemma sym_dblΔ_le (b : Bool) (y x : ℕ) : sym (dblΔ b y x) ≤ 350 := by
  cases b
  · rw [sym_dblΔ_false]; omega
  · rw [sym_dblΔ_true]

lemma maxIdx_dblΔ (b : Bool) (y x : ℕ) : maxIdx (dblΔ b y x) ≤ max y x + 4 := by
  cases b <;> simp [dblΔ, bAll, highB, lowB, maxIdx] <;> omega

lemma sat_dblΔ_iff_dblB (U : ZFSet → Prop) (b : Bool) (y x : ℕ) (s : ℕ → ZFSet) :
    Sat U (dblΔ b y x) s ↔ Sat U (dblB b y x) s := by
  cases b <;>
  · simp only [dblΔ, dblB, sat_ex, sat_and, sat_all, sat_bAll, sat_imp, sat_mem, sat_eq,
      sat_or, sat_not, highB, lowB, zcons_zero, zcons_succ, Bool.false_eq_true, ite_true,
      ite_false]
    constructor
    · rintro ⟨M, hMU, ⟨h1, h2⟩, h3⟩
      refine ⟨M, hMU, ⟨h1, fun p hp q hq a ha hpq => ?_⟩, fun p hp hpM => ?_⟩
      · exact h2 p hp hpq.1.1 q hq hpq.1.2 a ha hpq.2.1 hpq.2.2
      · exact ⟨(h3 p hp hpM).1, fun a ha c hc hac => (h3 p hp hpM).2 a ha hac.1 c hc hac.2⟩
    · rintro ⟨M, hMU, ⟨h1, h2⟩, h3⟩
      refine ⟨M, hMU, ⟨h1, fun p hp hpM q hq hqM a ha hap haq => ?_⟩, fun p hp hpM => ?_⟩
      · exact h2 p hp q hq a ha ⟨⟨hpM, hqM⟩, ⟨hap, haq⟩⟩
      · exact ⟨(h3 p hp hpM).1, fun a ha hap c hc hcp => (h3 p hp hpM).2 a ha c hc ⟨hap, hcp⟩⟩

lemma sat_dblΔ_iff (U : ZFSet → Prop) (b : Bool) {y x : ℕ}
    (s : ℕ → ZFSet) {m k : ℕ} (hsy : s y = vn m) (hsx : s x = vn k) :
    Sat U (dblΔ b y x) s ↔ ∃ M, U M ∧ MatchCond U b m k M := by
  rw [sat_dblΔ_iff_dblB, sat_dblB_iff U b s hsy hsx]

/-! ### Numerals with a bounded variable alphabet -/

/-- The binary chain over a doubling formula `dbl` and base cases `zero`,
`one`: "`x_j = n`" is `∃y ∈ x_j (chain ⌊n/2⌋ at y ∧ Dbl_b(y, x_j))`. The
recursive call is at index `0` again, so the alphabet does not grow. -/
def chain (dbl : Bool → ℕ → ℕ → BF) (zero one : ℕ → BF) : ℕ → ℕ → BF
  | 0, j => zero j
  | 1, j => one j
  | n + 2, j => ex (and (mem 0 (j + 1))
      (and (chain dbl zero one ((n + 2) / 2) 0) (dbl (decide ((n + 2) % 2 = 1)) 0 (j + 1))))
  decreasing_by omega

section Chain

variable {dbl : Bool → ℕ → ℕ → BF} {zero one : ℕ → BF}

/-- **The chain is correct on naturals**, given correct pieces. -/
theorem sat_chain {U : ZFSet → Prop} (hU : Closed U)
    (hdbl : ∀ b y x (s : ℕ → ZFSet) m k, s y = vn m → s x = vn k →
      (Sat U (dbl b y x) s ↔ ∃ M, U M ∧ MatchCond U b m k M))
    (hzero : ∀ j (s : ℕ → ZFSet) k, s j = vn k → (Sat U (zero j) s ↔ k = 0))
    (hone : ∀ j (s : ℕ → ZFSet) k, s j = vn k → (Sat U (one j) s ↔ k = 1)) (n : ℕ) :
    ∀ (j : ℕ) (s : ℕ → ZFSet) (k : ℕ), s j = vn k →
      (Sat U (chain dbl zero one n j) s ↔ k = n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j s k hsj
    match n, ih with
    | 0, _ => rw [chain]; exact hzero j s k hsj
    | 1, _ => rw [chain]; exact hone j s k hsj
    | n + 2, ih =>
      rw [chain]
      simp only [sat_ex, sat_and, sat_mem, zcons_zero, zcons_succ, hsj]
      have hcore : ∀ a, U a → a ∈ vn k →
          ((Sat U (chain dbl zero one ((n + 2) / 2) 0) (zcons a s) ∧
            Sat U (dbl (decide ((n + 2) % 2 = 1)) 0 (j + 1)) (zcons a s)) ↔
              a = vn ((n + 2) / 2) ∧ k = n + 2) := by
        intro a _ ha
        obtain ⟨m, hm, rfl⟩ := mem_vn.mp ha
        have hs1 : zcons (vn m) s 0 = vn m := rfl
        have hs0 : zcons (vn m) s (j + 1) = vn k := by simp [hsj]
        rw [ih _ (by omega) 0 _ m hs1, hdbl _ _ _ _ _ _ hs1 hs0, matchCond_iff hU _ hm,
          toNat_decide_mod]
        constructor
        · rintro ⟨rfl, hk⟩
          exact ⟨rfl, by omega⟩
        · rintro ⟨he, hk⟩
          have := vn_inj he
          omega
      constructor
      · rintro ⟨a, hUa, ha, h⟩
        exact ((hcore a hUa ha).mp h).2
      · rintro rfl
        refine ⟨vn ((n + 2) / 2), hU.vn _, vn_mem_vn.mpr (by omega), ?_⟩
        exact (hcore _ (hU.vn _) (vn_mem_vn.mpr (by omega))).mpr ⟨rfl, rfl⟩

/-- Symbols: `Dd + 17` per binary digit. -/
theorem sym_chain_le {Dd E : ℕ} (hdbl : ∀ b y x, sym (dbl b y x) ≤ Dd)
    (hzero : ∀ j, sym (zero j) ≤ E) (hone : ∀ j, sym (one j) ≤ E) (n j : ℕ) :
    sym (chain dbl zero one n j) ≤ (Dd + 17) * Nat.log2 n + E := by
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [chain]; have := hzero j; omega
    | 1, _ => rw [chain]; have := hone j; omega
    | n + 2, ih =>
      rw [chain]
      have h1 := ih ((n + 2) / 2) (by omega) 0
      have h2 := hdbl (decide ((n + 2) % 2 = 1)) 0 (j + 1)
      have h3 := log2_succ_succ n
      simp only [sym]
      rw [h3, Nat.mul_succ]
      omega

/-- The variable alphabet stays bounded: index `j + 5` at most, for every `n`. -/
theorem maxIdx_chain_le (hdbl : ∀ b y x, maxIdx (dbl b y x) ≤ max y x + 4)
    (hzero : ∀ j, maxIdx (zero j) ≤ j + 5) (hone : ∀ j, maxIdx (one j) ≤ j + 5) (n j : ℕ) :
    maxIdx (chain dbl zero one n j) ≤ j + 5 := by
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [chain]; exact hzero j
    | 1, _ => rw [chain]; exact hone j
    | n + 2, ih =>
      rw [chain]
      have h1 := ih ((n + 2) / 2) (by omega) 0
      have h2 := hdbl (decide ((n + 2) % 2 = 1)) 0 (j + 1)
      simp only [maxIdx]
      omega

end Chain

/-- `x_j = 0`: `∀y ¬(y ∈ x_j)`. -/
def zeroB (j : ℕ) : BF := all (not (mem 0 (j + 1)))
/-- `x_j = 1`: `∃y (y ∈ x_j) ∧ ∀y ∀z ¬(y ∈ x_j ∧ z ∈ y)`. -/
def oneB (j : ℕ) : BF :=
  and (ex (mem 0 (j + 1))) (all (all (not (and (mem 1 (j + 2)) (mem 0 1)))))
/-- `x_j = 0`, bounded: `¬∃y ∈ x_j (y = y)`. -/
def zeroΔ (j : ℕ) : BF := not (bEx j (eq 0 0))
/-- `x_j = 1`, bounded: `∃y ∈ x_j (y = y) ∧ ¬∃y ∈ x_j ∃z ∈ y (z = z)`. -/
def oneΔ (j : ℕ) : BF := and (bEx j (eq 0 0)) (not (bEx j (bEx 0 (eq 0 0))))

section Base

variable {U : ZFSet → Prop}

lemma sat_zeroB (hU : Closed U) (j : ℕ) (s : ℕ → ZFSet) (k : ℕ) (hsj : s j = vn k) :
    Sat U (zeroB j) s ↔ k = 0 := by
  simp only [zeroB, sat_all, sat_not, sat_mem, zcons_zero, zcons_succ, hsj]
  constructor
  · intro h
    by_contra hk
    exact h (vn 0) (hU.vn 0) (vn_mem_vn.mpr (by omega))
  · rintro rfl a _ ha
    simp [vn] at ha

lemma sat_zeroΔ (hU : Closed U) (j : ℕ) (s : ℕ → ZFSet) (k : ℕ) (hsj : s j = vn k) :
    Sat U (zeroΔ j) s ↔ k = 0 := by
  simp only [zeroΔ, sat_not, sat_bEx, sat_eq, zcons_zero, hsj, and_true]
  constructor
  · intro h
    by_contra hk
    exact h ⟨vn 0, hU.vn 0, vn_mem_vn.mpr (by omega)⟩
  · rintro rfl ⟨a, _, ha⟩
    simp [vn] at ha

lemma sat_oneB (hU : Closed U) (j : ℕ) (s : ℕ → ZFSet) (k : ℕ) (hsj : s j = vn k) :
    Sat U (oneB j) s ↔ k = 1 := by
  simp only [oneB, sat_and, sat_ex, sat_all, sat_not, sat_mem, zcons_zero, zcons_succ, hsj]
  constructor
  · rintro ⟨⟨a, _, ha⟩, h⟩
    obtain ⟨i, hi, rfl⟩ := mem_vn.mp ha
    by_contra hk
    exact h (vn 1) (hU.vn 1) (vn 0) (hU.vn 0)
      ⟨vn_mem_vn.mpr (by omega), vn_mem_vn.mpr (by omega)⟩
  · rintro rfl
    refine ⟨⟨vn 0, hU.vn 0, vn_mem_vn.mpr (by omega)⟩, ?_⟩
    rintro a _ c _ ⟨ha, hc⟩
    obtain ⟨i, hi, rfl⟩ := mem_vn.mp ha
    obtain ⟨i', hi', rfl⟩ := mem_vn.mp hc
    omega

lemma sat_oneΔ (hU : Closed U) (j : ℕ) (s : ℕ → ZFSet) (k : ℕ) (hsj : s j = vn k) :
    Sat U (oneΔ j) s ↔ k = 1 := by
  simp only [oneΔ, sat_and, sat_not, sat_bEx, sat_eq, zcons_zero, hsj, and_true]
  constructor
  · rintro ⟨⟨a, _, ha⟩, h⟩
    obtain ⟨i, hi, rfl⟩ := mem_vn.mp ha
    by_contra hk
    exact h ⟨vn 1, hU.vn 1, vn_mem_vn.mpr (by omega), vn 0, hU.vn 0, vn_mem_vn.mpr (by omega)⟩
  · rintro rfl
    refine ⟨⟨vn 0, hU.vn 0, vn_mem_vn.mpr (by omega)⟩, ?_⟩
    rintro ⟨a, _, ha, c, _, hc⟩
    obtain ⟨i, hi, rfl⟩ := mem_vn.mp ha
    obtain ⟨i', hi', rfl⟩ := mem_vn.mp hc
    omega

end Base

/-- **The numerals** `numB n j`, with the unbounded doubling `dblB`. -/
def numB : ℕ → ℕ → BF := chain dblB zeroB oneB

/-- **Bounded-quantifier numerals** `numΔ n j` (`Σ₁`), with `dblΔ`. -/
def numΔ : ℕ → ℕ → BF := chain dblΔ zeroΔ oneΔ

theorem sat_numB {U : ZFSet → Prop} (hU : Closed U) (n j : ℕ) (s : ℕ → ZFSet) (k : ℕ)
    (hsj : s j = vn k) : Sat U (numB n j) s ↔ k = n :=
  sat_chain hU (fun b _ _ s _ _ hy hx => sat_dblB_iff U b s hy hx)
    (sat_zeroB hU) (sat_oneB hU) n j s k hsj

theorem sat_numΔ {U : ZFSet → Prop} (hU : Closed U) (n j : ℕ) (s : ℕ → ZFSet) (k : ℕ)
    (hsj : s j = vn k) : Sat U (numΔ n j) s ↔ k = n :=
  sat_chain hU (fun b _ _ s _ _ hy hx => sat_dblΔ_iff U b s hy hx)
    (sat_zeroΔ hU) (sat_oneΔ hU) n j s k hsj

/-- **The symbol count is the same as `numF`**: `343` per binary digit. -/
theorem sym_numB_le (n j : ℕ) : sym (numB n j) ≤ 343 * Nat.log2 n + 34 :=
  sym_chain_le (Dd := 326) (E := 34) sym_dblB_le (fun j => by simp [zeroB, sym])
    (fun j => by simp [oneB, sym]) n j

theorem sym_numΔ_le (n j : ℕ) : sym (numΔ n j) ≤ 367 * Nat.log2 n + 50 :=
  sym_chain_le (Dd := 350) (E := 50) sym_dblΔ_le (fun j => by simp [zeroΔ, bEx, sym])
    (fun j => by simp [oneΔ, bEx, sym]) n j

theorem maxIdx_numB_le (n j : ℕ) : maxIdx (numB n j) ≤ j + 5 :=
  maxIdx_chain_le maxIdx_dblB (fun j => by simp [zeroB, maxIdx])
    (fun j => by simp [oneB, maxIdx]) n j

theorem maxIdx_numΔ_le (n j : ℕ) : maxIdx (numΔ n j) ≤ j + 5 :=
  maxIdx_chain_le maxIdx_dblΔ (fun j => by simp [zeroΔ, bEx, maxIdx])
    (fun j => by simp [oneΔ, bEx, maxIdx]) n j

/-- **Linear size with the alphabet charged**: `D = 343`. -/
theorem size_numB_le (n j : ℕ) : size (numB n j) ≤ 343 * Nat.log2 n + 39 + j := by
  have := sym_numB_le n j
  have := maxIdx_numB_le n j
  unfold size
  omega

/-- The bounded numerals: `D = 367`. -/
theorem size_numΔ_le (n j : ℕ) : size (numΔ n j) ≤ 367 * Nat.log2 n + 55 + j := by
  have := sym_numΔ_le n j
  have := maxIdx_numΔ_le n j
  unfold size
  omega

/-! ### Absolute numerals -/

/-- `Nat(x_j) ∧ numB n j`. -/
def absNum (n j : ℕ) : BF := and (natF j) (numB n j)

/-- **Absolute definition of `n`.** In a good family (for instance
`V_{ω+ω}`), `absNum n j` is true exactly when `x_j` is the von Neumann
natural `n`, whatever set `x_j` is. -/
theorem sat_absNum {U : ZFSet → Prop} (hU : Good U) (n j : ℕ) (s : ℕ → ZFSet) (hs : U (s j)) :
    Sat U (absNum n j) s ↔ s j = vn n := by
  rw [absNum, sat_and, sat_natF hU j s hs]
  constructor
  · rintro ⟨⟨k, hk⟩, h⟩
    rw [sat_numB hU.toClosed n j s k hk] at h
    rw [hk, h]
  · intro h
    exact ⟨⟨n, h⟩, (sat_numB hU.toClosed n j s n h).mpr rfl⟩

theorem size_absNum_le (n j : ℕ) : size (absNum n j) ≤ 343 * Nat.log2 n + 371 + j := by
  have h1 := sym_numB_le n j
  have h2 := maxIdx_numB_le n j
  have h3 := sym_natF j
  have h4 := maxIdx_natF j
  simp only [absNum, size, sym, maxIdx]
  omega

/-- The same over `V_{ω+ω}`. -/
theorem sat_absNum_Vωω (n j : ℕ) (s : ℕ → ZFSet)
    (hs : s j ∈ V_ (Ordinal.omega0 + Ordinal.omega0)) :
    Sat (fun a => a ∈ V_ (Ordinal.omega0 + Ordinal.omega0)) (absNum n j) s ↔ s j = vn n :=
  sat_absNum good_Vωω n j s hs

end RayoBoolos.PureSet

#print axioms RayoBoolos.PureSet.sat_natF
#print axioms RayoBoolos.PureSet.sat_numB
#print axioms RayoBoolos.PureSet.size_numB_le
#print axioms RayoBoolos.PureSet.sat_absNum_Vωω
#print axioms RayoBoolos.PureSet.size_absNum_le
#print axioms RayoBoolos.PureSet.BF.finite_size
