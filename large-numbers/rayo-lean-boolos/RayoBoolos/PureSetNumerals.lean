/-
`RayoBoolos.PureSetNumerals`: compact numerals in the pure language of set
theory, `∈` and `=` only.

`ZERMELO-UNIVERSE-NAMING.md` §1 leaves unspecified the constant `D` with
"`L₁` has a formula of size at most `D·log₂ n + O(1)` defining the number
`n`". `AbstractNamingLinear.lean` shows the same `D` is the slope `A` of the
Zermelo-level naming theorem (Theorem 5 there). This file gives `D` a value,
for numerals read on a variable that is already a natural number:

* `numF n j`: a formula of `∈, =` with free variable `x_j` (and nothing else
  free) such that, whenever `x_j` is the von Neumann natural `k`, the formula
  is true iff `k = n` (`sat_numF`);
* `size (numF n j) ≤ 343 · log₂ n + 34` (`size_numF_le`), in the symbol count
  of `ch-naming/ch_formula.py` and `rayo-notes/convention-notes.md`: an atom
  costs 3, `¬(A)` costs `3 + |A|`, `Qx(A)` costs `4 + |A|`, `(A)∧(B)` costs
  `5 + |A| + |B|`, and `∨`, `→` are counted expanded.

Truth is in any family `U` of sets that contains `∅` and is closed under
adjunction `a, b ↦ {a} ∪ b`; quantifiers range over `U`. `V_{ω+ω}` is one
(`vonNeumann_omega_add_omega_closed`), so is `V_ω` and any `V_λ` with `λ` a
limit `> ω`. No transitivity, extensionality axiom or Replacement is used.

**Construction.** Write `n` in binary. `numF n x` says
`∃y ∈ x (numF ⌊n/2⌋ y ∧ Dbl_b(y, x))` with `b = n mod 2`, down to
`x = 1`. Since `y ∈ x`, every variable of the chain is a natural number, so
`Dbl_b` only has to be correct on naturals. `Dbl_b(y, x)` says `x = 2y + b`
by exhibiting a perfect matching `M` (a set of pairs `{a, a'}`, no ordered
pairs) between the elements of `x` below `y` and those above `y` (above
`y + 1` if `b = 1`). In a family of finite linear orders, "the point `y` is
the midpoint" is not first-order, so some witness of this kind is needed.

So `D ≤ 343` (per binary digit: `dblF` costs 276 or 326 symbols, the
bounded `∃` around it 17). This is an upper bound from one construction,
not optimised.

**Not done here.** A formula `Nat(x)` saying "`x` is a natural number" in
pure `∈`, which turns these into absolute definitions of `n` (it only adds a
constant, not to `D`); and the translation of `Σ₁` arithmetic into pure `∈`
needed to make the `Σ_n` levels over `V_{ω+ω}` a `NamingClass`. Both are
now in Lean: `ZermeloNumerals.lean` (`natF`, de Bruijn numerals `numB` with
the same 343) and `ZermeloNaming.lean` (`ZLevel`, `zermelo_slope`).
-/

module

public import Mathlib.SetTheory.ZFC.VonNeumann
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace RayoBoolos.PureSet

open ZFSet

/-! ### Syntax and size -/

/-- Formulas of `∈, =` with named variables `x_i`. -/
inductive SF : Type
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | not (φ : SF)
  | and (φ ψ : SF)
  | ex (i : ℕ) (φ : SF)
  | all (i : ℕ) (φ : SF)

namespace SF

/-- Symbol count, as in `ch-naming/ch_formula.py`. -/
def size : SF → ℕ
  | mem _ _ => 3
  | eq _ _ => 3
  | not φ => 3 + size φ
  | and φ ψ => 5 + size φ + size ψ
  | ex _ φ => 4 + size φ
  | all _ φ => 4 + size φ

/-- `∨` and `→`, expanded. -/
def or (φ ψ : SF) : SF := not (and (not φ) (not ψ))
def imp (φ ψ : SF) : SF := not (and φ (not ψ))

/-- Truth, with quantifiers over the family `U`. -/
def Sat (U : ZFSet → Prop) : SF → (ℕ → ZFSet) → Prop
  | mem i j, s => s i ∈ s j
  | eq i j, s => s i = s j
  | not φ, s => ¬ Sat U φ s
  | and φ ψ, s => Sat U φ s ∧ Sat U ψ s
  | ex i φ, s => ∃ a, U a ∧ Sat U φ (Function.update s i a)
  | all i φ, s => ∀ a, U a → Sat U φ (Function.update s i a)

variable {U : ZFSet → Prop}

@[simp] lemma sat_mem (i j : ℕ) (s : ℕ → ZFSet) : Sat U (mem i j) s ↔ s i ∈ s j := Iff.rfl
@[simp] lemma sat_eq (i j : ℕ) (s : ℕ → ZFSet) : Sat U (eq i j) s ↔ s i = s j := Iff.rfl
@[simp] lemma sat_not (φ : SF) (s : ℕ → ZFSet) : Sat U (not φ) s ↔ ¬ Sat U φ s := Iff.rfl
@[simp] lemma sat_and (φ ψ : SF) (s : ℕ → ZFSet) :
    Sat U (and φ ψ) s ↔ Sat U φ s ∧ Sat U ψ s := Iff.rfl
@[simp] lemma sat_ex (i : ℕ) (φ : SF) (s : ℕ → ZFSet) :
    Sat U (ex i φ) s ↔ ∃ a, U a ∧ Sat U φ (Function.update s i a) := Iff.rfl
@[simp] lemma sat_all (i : ℕ) (φ : SF) (s : ℕ → ZFSet) :
    Sat U (all i φ) s ↔ ∀ a, U a → Sat U φ (Function.update s i a) := Iff.rfl
@[simp] lemma sat_or (φ ψ : SF) (s : ℕ → ZFSet) :
    Sat U (or φ ψ) s ↔ Sat U φ s ∨ Sat U ψ s := by simp [or]; tauto
@[simp] lemma sat_imp (φ ψ : SF) (s : ℕ → ZFSet) :
    Sat U (imp φ ψ) s ↔ (Sat U φ s → Sat U ψ s) := by simp [imp]

@[simp] lemma size_or (φ ψ : SF) : size (or φ ψ) = 14 + size φ + size ψ := by
  simp [or, size]; omega
@[simp] lemma size_imp (φ ψ : SF) : size (imp φ ψ) = 11 + size φ + size ψ := by
  simp [imp, size]; omega

end SF

open SF

/-! ### Von Neumann naturals -/

/-- The von Neumann natural `n`. -/
def vn : ℕ → ZFSet
  | 0 => ∅
  | n + 1 => insert (vn n) (vn n)

lemma mem_vn {a : ZFSet} {n : ℕ} : a ∈ vn n ↔ ∃ i < n, a = vn i := by
  induction n with
  | zero => simp [vn]
  | succ n ih =>
    simp only [vn, mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact Or.inr ⟨i, h, rfl⟩
      · exact Or.inl rfl

lemma vn_mem_vn {i n : ℕ} : vn i ∈ vn n ↔ i < n := by
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := mem_vn.mp h
    -- `vn` is injective: compare by induction
    have key : ∀ a b : ℕ, vn a = vn b → a = b := by
      intro a
      induction a using Nat.strong_induction_on with
      | _ a ih =>
        intro b hab
        rcases lt_trichotomy a b with h | h | h
        · exfalso
          have : vn a ∈ vn b := mem_vn.mpr ⟨a, h, rfl⟩
          rw [← hab] at this
          exact (ZFSet.mem_irrefl _) this
        · exact h
        · exfalso
          have : vn b ∈ vn a := mem_vn.mpr ⟨b, h, rfl⟩
          rw [hab] at this
          exact (ZFSet.mem_irrefl _) this
    rw [key _ _ he]; exact hj
  · intro h; exact mem_vn.mpr ⟨i, h, rfl⟩

lemma vn_inj {a b : ℕ} (h : vn a = vn b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    have := (vn_mem_vn (i := a) (n := b)).mpr hab
    rw [h] at this; exact ZFSet.mem_irrefl _ this
  · exact hab
  · exfalso
    have := (vn_mem_vn (i := b) (n := a)).mpr hab
    rw [h] at this; exact ZFSet.mem_irrefl _ this

/-- Families of sets that contain `∅` and are closed under adjunction. -/
structure Closed (U : ZFSet → Prop) : Prop where
  empty : U ∅
  insert : ∀ a b, U a → U b → U (insert a b)

lemma Closed.vn {U : ZFSet → Prop} (hU : Closed U) (n : ℕ) : U (vn n) := by
  induction n with
  | zero => exact hU.empty
  | succ n ih => exact hU.insert _ _ ih ih

lemma Closed.pair {U : ZFSet → Prop} (hU : Closed U) {a b : ZFSet} (ha : U a) (hb : U b) :
    U {a, b} :=
  hU.insert _ _ ha (hU.insert _ _ hb hU.empty)

/-! ### Doubling -/

section Dbl

/-- Variable names used by `dblF` relative to a base `t` (all `> t`). -/
abbrev vM (t : ℕ) : ℕ := t + 1
abbrev vP (t : ℕ) : ℕ := t + 2
abbrev vQ (t : ℕ) : ℕ := t + 3
abbrev vA (t : ℕ) : ℕ := t + 4
abbrev vC (t : ℕ) : ℕ := t + 5

/-- `low(a)`: `a ∈ y`. -/
def lowF (y a : ℕ) : SF := mem a y

/-- `high(a)`: `a ∈ x`, `a ∉ y`, and if `b` also `a ≠ y`. -/
def highF (b : Bool) (y x a : ℕ) : SF :=
  if b then and (and (mem a x) (not (mem a y))) (not (eq a y))
  else and (mem a x) (not (mem a y))

/-- `Dbl_b(y, x)` with bound variables named above `t`:
```
∃M [ ∀a (a ∈ x → (b ∧ a = y) ∨ ∃p (p ∈ M ∧ a ∈ p))
   ∧ ∀p ∀q ∀a ((p ∈ M ∧ q ∈ M) ∧ (a ∈ p ∧ a ∈ q) → p = q)
   ∧ ∀p (p ∈ M → ∃a (a ∈ p ∧ low a) ∧ ∃a (a ∈ p ∧ high a)
        ∧ ∀a ∀c ((a ∈ p ∧ c ∈ p) → ((low a ∧ low c) → a = c) ∧ ((high a ∧ high c) → a = c))) ]
``` -/
def dblF (b : Bool) (y x t : ℕ) : SF :=
  let M := vM t; let p := vP t; let q := vQ t; let a := vA t; let c := vC t
  ex M <| and (and
    (all a (imp (mem a x)
      (if b then or (eq a y) (ex p (and (mem p M) (mem a p)))
       else ex p (and (mem p M) (mem a p)))))
    (all p (all q (all a (imp (and (and (mem p M) (mem q M)) (and (mem a p) (mem a q)))
      (eq p q))))))
    (all p (imp (mem p M)
      (and (and (ex a (and (mem a p) (lowF y a))) (ex a (and (mem a p) (highF b y x a))))
        (all a (all c (imp (and (mem a p) (mem c p))
          (and (imp (and (lowF y a) (lowF y c)) (eq a c))
            (imp (and (highF b y x a) (highF b y x c)) (eq a c)))))))))

lemma size_dblF_false (y x t : ℕ) : size (dblF false y x t) = 276 := by
  simp [dblF, highF, lowF, size]

lemma size_dblF_true (y x t : ℕ) : size (dblF true y x t) = 326 := by
  simp [dblF, highF, lowF, size]

lemma size_dblF_le (b : Bool) (y x t : ℕ) : size (dblF b y x t) ≤ 326 := by
  cases b
  · rw [size_dblF_false]; omega
  · rw [size_dblF_true]

/-- `M` matches the elements of `k` below `m` with those at or above
`m + b`: the semantic content of `dblF`. -/
def Low (m : ℕ) (a : ZFSet) : Prop := a ∈ vn m
def High (b : Bool) (m k : ℕ) (a : ZFSet) : Prop :=
  (a ∈ vn k ∧ a ∉ vn m) ∧ (b = true → a ≠ vn m)

def MatchCond (U : ZFSet → Prop) (b : Bool) (m k : ℕ) (M : ZFSet) : Prop :=
  (∀ a, U a → a ∈ vn k → (b = true ∧ a = vn m) ∨ ∃ p, U p ∧ p ∈ M ∧ a ∈ p) ∧
  (∀ p, U p → ∀ q, U q → ∀ a, U a → (p ∈ M ∧ q ∈ M) ∧ (a ∈ p ∧ a ∈ q) → p = q) ∧
  (∀ p, U p → p ∈ M →
    ((∃ a, U a ∧ a ∈ p ∧ Low m a) ∧ (∃ a, U a ∧ a ∈ p ∧ High b m k a)) ∧
    ∀ a, U a → ∀ c, U c → (a ∈ p ∧ c ∈ p) →
      ((Low m a ∧ Low m c) → a = c) ∧ ((High b m k a ∧ High b m k c) → a = c))

lemma sat_dblF_iff (U : ZFSet → Prop) (b : Bool) {y x t : ℕ} (hy : y ≤ t) (hx : x ≤ t)
    (s : ℕ → ZFSet) {m k : ℕ} (hsy : s y = vn m) (hsx : s x = vn k) :
    Sat U (dblF b y x t) s ↔ ∃ M, U M ∧ MatchCond U b m k M := by
  have h1 : y ≠ t + 1 := by omega
  have h2 : y ≠ t + 2 := by omega
  have h4 : y ≠ t + 4 := by omega
  have h5 : y ≠ t + 5 := by omega
  have g1 : x ≠ t + 1 := by omega
  have g2 : x ≠ t + 2 := by omega
  have g4 : x ≠ t + 4 := by omega
  have g5 : x ≠ t + 5 := by omega
  cases b <;> simp [dblF, highF, lowF, MatchCond, Low, High, h1, h2, h4, h5, g1, g2, g4, g5,
    hsy, hsx, and_assoc]

/-- The standard matching `{{i, off + i} : i < n}`. -/
def pairsSet (off : ℕ) : ℕ → ZFSet
  | 0 => ∅
  | n + 1 => insert {vn n, vn (off + n)} (pairsSet off n)

lemma mem_pairsSet {off n : ℕ} {p : ZFSet} :
    p ∈ pairsSet off n ↔ ∃ i < n, p = {vn i, vn (off + i)} := by
  induction n with
  | zero => simp [pairsSet]
  | succ n ih =>
    simp only [pairsSet, mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact Or.inr ⟨i, h, rfl⟩
      · exact Or.inl rfl

lemma Closed.pairsSet {U : ZFSet → Prop} (hU : Closed U) (off n : ℕ) : U (pairsSet off n) := by
  induction n with
  | zero => exact hU.empty
  | succ n ih => exact hU.insert _ _ (hU.pair (hU.vn _) (hU.vn _)) ih

lemma mem_vn_iff' {a : ZFSet} {n : ℕ} : a ∈ vn n ↔ ∃ i, i < n ∧ a = vn i := mem_vn

/-- **Doubling is correct on naturals.** -/
theorem matchCond_iff {U : ZFSet → Prop} (hU : Closed U) (b : Bool) {m k : ℕ} (hmk : m < k) :
    (∃ M, U M ∧ MatchCond U b m k M) ↔ k = 2 * m + b.toNat := by
  constructor
  · rintro ⟨M, -, hcov, hdisj, hshape⟩
    -- partners of lows and of highs
    have lowP : ∀ i < m, ∃ j, (m + b.toNat ≤ j ∧ j < k) ∧
        ∃ p, U p ∧ p ∈ M ∧ vn i ∈ p ∧ vn j ∈ p := by
      intro i hi
      rcases hcov (vn i) (hU.vn i) (vn_mem_vn.mpr (by omega)) with ⟨-, he⟩ | ⟨p, hp, hpM, hip⟩
      · exact absurd (vn_inj he) (by omega)
      · obtain ⟨-, ⟨a, ha, hap, hah⟩⟩ := (hshape p hp hpM).1
        obtain ⟨⟨hak, ham⟩, hb⟩ := hah
        obtain ⟨j, hj, rfl⟩ := mem_vn.mp hak
        have hjm : ¬ j < m := fun h => ham (vn_mem_vn.mpr h)
        refine ⟨j, ⟨?_, hj⟩, p, hp, hpM, hip, hap⟩
        cases b
        · simp; omega
        · have : j ≠ m := fun h => hb rfl (h ▸ rfl)
          simp; omega
    have highP : ∀ j, m + b.toNat ≤ j → j < k → ∃ i, i < m ∧
        ∃ p, U p ∧ p ∈ M ∧ vn i ∈ p ∧ vn j ∈ p := by
      intro j hj1 hj2
      rcases hcov (vn j) (hU.vn j) (vn_mem_vn.mpr hj2) with ⟨hb, he⟩ | ⟨p, hp, hpM, hjp⟩
      · subst hb; have := vn_inj he; simp at hj1; omega
      · obtain ⟨⟨a, ha, hap, hal⟩, -⟩ := (hshape p hp hpM).1
        obtain ⟨i, hi, rfl⟩ := mem_vn.mp hal
        exact ⟨i, hi, p, hp, hpM, hap, hjp⟩
    -- two naturals in one pair of `M`, both low or both high, are equal
    have sameP : ∀ p q, U p → U q → p ∈ M → q ∈ M → ∀ c, vn c ∈ p → vn c ∈ q → p = q :=
      fun p q hp hq hpM hqM c hcp hcq => hdisj p hp q hq (vn c) (hU.vn c) ⟨⟨hpM, hqM⟩, hcp, hcq⟩
    have highOf : ∀ j, m + b.toNat ≤ j → j < k → High b m k (vn j) := by
      intro j hj1 hj2
      refine ⟨⟨vn_mem_vn.mpr hj2, fun h => by have := vn_mem_vn.mp h; omega⟩, ?_⟩
      intro hb he
      subst hb
      have := vn_inj he; simp at hj1; omega
    let f : ℕ → ℕ := fun i => if h : i < m then Classical.choose (lowP i h) else 0
    let g : ℕ → ℕ := fun j => if h : m + b.toNat ≤ j ∧ j < k then
      Classical.choose (highP j h.1 h.2) else 0
    have hf : ∀ i (h : i < m), (m + b.toNat ≤ f i ∧ f i < k) ∧
        ∃ p, U p ∧ p ∈ M ∧ vn i ∈ p ∧ vn (f i) ∈ p := by
      intro i h
      simp only [f, h, ↓reduceDIte]
      exact Classical.choose_spec (lowP i h)
    have hg : ∀ j (h : m + b.toNat ≤ j ∧ j < k), g j < m ∧
        ∃ p, U p ∧ p ∈ M ∧ vn (g j) ∈ p ∧ vn j ∈ p := by
      intro j h
      simp only [g, h, ↓reduceDIte, and_self]
      exact Classical.choose_spec (highP j h.1 h.2)
    have c1 : (Finset.range m).card ≤ (Finset.Ico (m + b.toNat) k).card := by
      apply Finset.card_le_card_of_injOn f
      · intro i hi
        have hi' : i < m := Finset.mem_range.mp hi
        exact Finset.mem_Ico.mpr (hf i hi').1
      · intro i hi i' hi' hfe
        have hi1 : i < m := Finset.mem_range.mp hi
        have hi2 : i' < m := Finset.mem_range.mp hi'
        obtain ⟨hr, p, hp, hpM, hip, hjp⟩ := hf i hi1
        obtain ⟨hr', p', hp', hpM', hip', hjp'⟩ := hf i' hi2
        have hfe' : f i = f i' := hfe
        rw [hfe'] at hjp
        have := sameP p p' hp hp' hpM hpM' _ hjp hjp'
        subst this
        have hl := ((hshape p hp hpM).2 (vn i) (hU.vn i) (vn i') (hU.vn i') ⟨hip, hip'⟩).1
          ⟨vn_mem_vn.mpr hi1, vn_mem_vn.mpr hi2⟩
        exact vn_inj hl
    have c2 : (Finset.Ico (m + b.toNat) k).card ≤ (Finset.range m).card := by
      apply Finset.card_le_card_of_injOn g
      · intro j hj
        exact Finset.mem_range.mpr (hg j (Finset.mem_Ico.mp hj)).1
      · intro j hj j' hj' hge
        have hj1 := Finset.mem_Ico.mp hj
        have hj2 := Finset.mem_Ico.mp hj'
        obtain ⟨hr, p, hp, hpM, hip, hjp⟩ := hg j hj1
        obtain ⟨hr', p', hp', hpM', hip', hjp'⟩ := hg j' hj2
        have hge' : g j = g j' := hge
        rw [hge'] at hip
        have := sameP p p' hp hp' hpM hpM' _ hip hip'
        subst this
        have hh := ((hshape p hp hpM).2 (vn j) (hU.vn j) (vn j') (hU.vn j') ⟨hjp, hjp'⟩).2
          ⟨highOf j hj1.1 hj1.2, highOf j' hj2.1 hj2.2⟩
        exact vn_inj hh
    have := le_antisymm c1 c2
    simp only [Finset.card_range, Nat.card_Ico] at this
    cases b <;> simp at this ⊢ <;> omega
  · intro hk
    set off := m + b.toNat with hoff
    refine ⟨pairsSet off m, hU.pairsSet off m, ?_, ?_, ?_⟩
    · intro a _ hak
      obtain ⟨j, hj, rfl⟩ := mem_vn.mp hak
      by_cases hjm : j < m
      · exact Or.inr ⟨_, hU.pair (hU.vn j) (hU.vn (off + j)), mem_pairsSet.mpr ⟨j, hjm, rfl⟩,
          mem_pair.mpr (Or.inl rfl)⟩
      · by_cases hjo : off ≤ j
        · refine Or.inr ⟨_, hU.pair (hU.vn (j - off)) (hU.vn j),
            mem_pairsSet.mpr ⟨j - off, by omega, ?_⟩, mem_pair.mpr (Or.inr rfl)⟩
          rw [show off + (j - off) = j by omega]
        · left
          cases b
          · simp [off] at hjo; omega
          · simp [off] at hjo
            exact ⟨rfl, by rw [show j = m by omega]⟩
    · intro p _ q _ a _ ⟨⟨hp, hq⟩, hap, haq⟩
      obtain ⟨i, hi, rfl⟩ := mem_pairsSet.mp hp
      obtain ⟨i', hi', rfl⟩ := mem_pairsSet.mp hq
      rcases mem_pair.mp hap with rfl | rfl <;> rcases mem_pair.mp haq with h | h <;>
        have := vn_inj h
      all_goals rw [show i = i' by omega]
    · intro p _ hp
      obtain ⟨i, hi, rfl⟩ := mem_pairsSet.mp hp
      have hlow : ∀ a, a ∈ ({vn i, vn (off + i)} : ZFSet) → Low m a → a = vn i := by
        intro a ha hl
        rcases mem_pair.mp ha with rfl | rfl
        · rfl
        · exact absurd (vn_mem_vn.mp hl) (by omega)
      have hhigh : ∀ a, a ∈ ({vn i, vn (off + i)} : ZFSet) → High b m k a →
          a = vn (off + i) := by
        intro a ha hh
        rcases mem_pair.mp ha with rfl | rfl
        · exact absurd (vn_mem_vn.mpr hi) hh.1.2
        · rfl
      refine ⟨⟨⟨vn i, hU.vn i, mem_pair.mpr (Or.inl rfl), vn_mem_vn.mpr hi⟩,
        ⟨vn (off + i), hU.vn _, mem_pair.mpr (Or.inr rfl), ?_⟩⟩, ?_⟩
      · refine ⟨⟨vn_mem_vn.mpr (by cases b <;> simp [off] at hk ⊢ <;> omega),
          fun h => by have := vn_mem_vn.mp h; omega⟩, ?_⟩
        intro hb he
        subst hb
        have := vn_inj he
        simp [off] at this; omega
      · intro a _ c _ ⟨ha, hc⟩
        exact ⟨fun ⟨h1, h2⟩ => (hlow a ha h1).trans (hlow c hc h2).symm,
          fun ⟨h1, h2⟩ => (hhigh a ha h1).trans (hhigh c hc h2).symm⟩

end Dbl

/-! ### Numerals -/

/-- `numF n j`: "`x_j = n`", for `x_j` a natural number. Binary: `x_j = 2y + b`
with `y ∈ x_j` and `numF ⌊n/2⌋` at `y`. Bound variables are named above `j`. -/
def numF : ℕ → ℕ → SF
  | 0, j => all (j + 1) (not (mem (j + 1) j))
  | 1, j => and (ex (j + 1) (mem (j + 1) j))
      (all (j + 1) (all (j + 2) (not (and (mem (j + 1) j) (mem (j + 2) (j + 1))))))
  | n + 2, j => ex (j + 1) (and (mem (j + 1) j)
      (and (numF ((n + 2) / 2) (j + 1)) (dblF (decide ((n + 2) % 2 = 1)) (j + 1) j (j + 1))))
  decreasing_by omega

lemma toNat_decide_mod (n : ℕ) : (decide (n % 2 = 1)).toNat = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- **Compact numerals are correct.** If `x_j` is the natural `k`, then
`numF n j` is true iff `k = n`, in every family closed under `∅` and
adjunction. -/
theorem sat_numF {U : ZFSet → Prop} (hU : Closed U) (n : ℕ) :
    ∀ (j : ℕ) (s : ℕ → ZFSet) (k : ℕ), s j = vn k → (Sat U (numF n j) s ↔ k = n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j s k hsj
    match n, ih with
    | 0, _ =>
      simp only [numF, sat_all, sat_not, sat_mem, Function.update_self,
        Function.update_of_ne (show j ≠ j + 1 by omega), hsj]
      constructor
      · intro h
        by_contra hk
        exact h (vn 0) (hU.vn 0) (vn_mem_vn.mpr (by omega))
      · rintro rfl a _ ha
        simp [vn] at ha
    | 1, _ =>
      simp only [numF, sat_and, sat_ex, sat_all, sat_not, sat_mem, Function.update_self,
        Function.update_of_ne (show j ≠ j + 1 by omega),
        Function.update_of_ne (show j ≠ j + 2 by omega),
        Function.update_of_ne (show j + 1 ≠ j + 2 by omega), hsj]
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
    | n + 2, ih =>
      rw [numF]
      simp only [sat_ex, sat_and, sat_mem, Function.update_self,
        Function.update_of_ne (show j ≠ j + 1 by omega), hsj]
      have hcore : ∀ a, U a → a ∈ vn k →
          ((Sat U (numF ((n + 2) / 2) (j + 1)) (Function.update s (j + 1) a) ∧
            Sat U (dblF (decide ((n + 2) % 2 = 1)) (j + 1) j (j + 1))
              (Function.update s (j + 1) a)) ↔ a = vn ((n + 2) / 2) ∧ k = n + 2) := by
        intro a _ ha
        obtain ⟨m, hm, rfl⟩ := mem_vn.mp ha
        have hs1 : Function.update s (j + 1) (vn m) (j + 1) = vn m := Function.update_self ..
        have hs0 : Function.update s (j + 1) (vn m) j = vn k := by
          rw [Function.update_of_ne (show j ≠ j + 1 by omega), hsj]
        rw [ih _ (by omega) (j + 1) _ m hs1,
          sat_dblF_iff U _ (le_refl _) (by omega) _ hs1 hs0, matchCond_iff hU _ hm,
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

lemma log2_succ_succ (n : ℕ) : Nat.log2 (n + 2) = Nat.log2 ((n + 2) / 2) + 1 := by
  rw [Nat.log2_def]; simp

/-- **Size of the numerals.** `|numF n j| ≤ 343·log₂ n + 34`: the constant
`D` of `ZERMELO-UNIVERSE-NAMING.md` §1 is at most `343` in the project's
symbol count. -/
theorem size_numF_le (n j : ℕ) : size (numF n j) ≤ 343 * Nat.log2 n + 34 := by
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [numF, size]
    | 1, _ => simp [numF, size]
    | n + 2, ih =>
      rw [numF]
      have h1 := ih ((n + 2) / 2) (by omega) (j + 1)
      have h2 := size_dblF_le (decide ((n + 2) % 2 = 1)) (j + 1) j (j + 1)
      have h3 := log2_succ_succ n
      simp only [size]
      omega

/-! ### `V_{ω+ω}` -/

/-- `V_{ω+ω}` contains `∅` and is closed under adjunction. -/
theorem closed_vonNeumann_omega_add_omega :
    Closed (fun a : ZFSet => a ∈ V_ (Ordinal.omega0 + Ordinal.omega0)) := by
  have hlim : Order.IsSuccLimit (Ordinal.omega0 + Ordinal.omega0) :=
    Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0
  refine ⟨?_, ?_⟩
  · rw [mem_vonNeumann, rank_empty]
    exact hlim.bot_lt
  · intro a b ha hb
    rw [mem_vonNeumann] at ha hb ⊢
    rw [rank_insert]
    exact max_lt (hlim.succ_lt ha) hb

/-- **Numerals over `V_{ω+ω}`.** -/
theorem sat_numF_Vωω (n j : ℕ) (s : ℕ → ZFSet) (k : ℕ) (hsj : s j = vn k) :
    Sat (fun a => a ∈ V_ (Ordinal.omega0 + Ordinal.omega0)) (numF n j) s ↔ k = n :=
  sat_numF closed_vonNeumann_omega_add_omega n j s k hsj

end RayoBoolos.PureSet

#print axioms RayoBoolos.PureSet.sat_numF
#print axioms RayoBoolos.PureSet.size_numF_le
#print axioms RayoBoolos.PureSet.sat_numF_Vωω
