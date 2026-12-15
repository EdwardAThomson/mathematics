/-!
# The chain name: the combinatorial core of the counterexample to Conjecture 5.2

A dependency-free Lean check of `large-numbers/RIGID-GLOBAL-NAMES.md` §2.1
(Propositions 2.1 and 2.2, Corollary 2.3), Lean target 9 of
`LEAN-COVERAGE-CHECKLIST.md`.

Blocks are indexed by `ℕ`; block `j` takes values in an arbitrary type
`X j` with two bits `α j, β j : X j → Bool` and a null value `null j` with
`α = β = false`. A point of the space is `ζ : ∀ j, X j`. The chain sum over
the blocks `lo ≤ j < lo + n` is

    chain ζ lo n = ⊕_{lo ≤ j < lo+n} α(ζ_j) ∧ β(ζ_{j+1})        (xor over 𝔽₂)

so the note's `Q_k(ζ)` (sum over `σ ≤ j ≤ k−2`) is `chain ζ σ (k−1−σ)`.

Proved here:

* **Prop 2.1(a), global** (`chain_flip`): switching one block `j` from null
  to a value with `(α, β) = (1, 0)` flips every chain sum whose range
  contains `j`, when `β(ζ_{j+1}) = 1`.
* **Prop 2.1(b), structured** (`second_difference`, `not_constant`): for any
  split of the blocks at `a` (left part `≤ a`, right part `> a`), the second
  difference of a chain sum containing `a` is
  `(α z_a ⊕ α z'_a) ∧ (β u_{a+1} ⊕ β u'_{a+1})`; so with full projection the
  name is not constant on any two consecutive groups.
* **Prop 2.1(c), stage-rigid** (`chain_split`, `tail_equiv_iff`): at a cut,
  `Q_k(c⌢h) = Q_{K′}(c) ⊕ α(c_{K′−1})β(h_{K′}) ⊕ (terms in h only)`, and
  two heads give the same name for every tail iff they agree on `Q_{K′}` and
  on `α` at block `K′−1`.
* **Prop 2.2, the name loses at cost 0** (`chain_const_on_tree`,
  `tree_full_projection`): on the tree "no two adjacent non-null blocks
  after a null block", every chain sum is fixed by the stem, and this tree
  has full projection above every node.

Not formalised: the weights `w`, the ideal, positive sets, names as
continuous functions coded in `L`, KL itself and Theorems A, B, D of the
key-lemma note. What is proved is the finite combinatorics those arguments
use; the passage from it to "KL holds" and "the three properties of
Prop 5.1 hold" is the paper's.
-/

set_option autoImplicit false

namespace RigidChainName

universe u

/-! ## Xor-folds of Boolean sequences -/

/-- `fold t lo n = t lo ⊕ t (lo+1) ⊕ ⋯ ⊕ t (lo+n−1)`. -/
def fold (t : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => fold t lo n ^^ t (lo + n)

theorem fold_congr {t t' : Nat → Bool} {lo : Nat} :
    ∀ n, (∀ j, lo ≤ j → j < lo + n → t j = t' j) → fold t lo n = fold t' lo n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [fold]
    rw [fold_congr n (fun j h₁ h₂ => h j h₁ (by omega)), h (lo + n) (by omega) (by omega)]

theorem fold_false {t : Nat → Bool} {lo : Nat} :
    ∀ n, (∀ j, lo ≤ j → j < lo + n → t j = false) → fold t lo n = false
  | 0, _ => rfl
  | n + 1, h => by
    simp only [fold]
    rw [fold_false n (fun j h₁ h₂ => h j h₁ (by omega)), h (lo + n) (by omega) (by omega)]
    rfl

theorem fold_xor (t t' : Nat → Bool) (lo : Nat) :
    ∀ n, fold (fun j => t j ^^ t' j) lo n = (fold t lo n ^^ fold t' lo n)
  | 0 => rfl
  | n + 1 => by
    simp only [fold, fold_xor t t' lo n]
    cases fold t lo n <;> cases fold t' lo n <;> cases t (lo + n) <;> cases t' (lo + n) <;> rfl

/-- A sequence vanishing off `j₀` folds to its value at `j₀` if `j₀` is in
range, and to `false` otherwise. -/
theorem fold_single {t : Nat → Bool} {lo j₀ : Nat} (h : ∀ j, j ≠ j₀ → t j = false) :
    ∀ n, fold t lo n = (decide (lo ≤ j₀ ∧ j₀ < lo + n) && t j₀)
  | 0 => by simp [fold]; omega
  | n + 1 => by
    simp only [fold, fold_single h n]
    by_cases hj : lo + n = j₀
    · subst hj
      have h1 : ¬(lo ≤ lo + n ∧ lo + n < lo + n) := by omega
      have h2 : lo ≤ lo + n ∧ lo + n < lo + (n + 1) := by omega
      simp [h2]
    · rw [h (lo + n) hj]
      by_cases hr : lo ≤ j₀ ∧ j₀ < lo + n
      · have h2 : lo ≤ j₀ ∧ j₀ < lo + (n + 1) := by omega
        simp [hr, h2]
      · have h2 : ¬(lo ≤ j₀ ∧ j₀ < lo + (n + 1)) := by omega
        simp [hr, h2]

theorem fold_append (t : Nat → Bool) (lo n : Nat) :
    ∀ m, fold t lo (n + m) = (fold t lo n ^^ fold t (lo + n) m)
  | 0 => by simp [fold]
  | m + 1 => by
    show (fold t lo (n + m) ^^ t (lo + (n + m))) = _
    rw [fold_append t lo n m]
    simp only [fold, Nat.add_assoc, Bool.xor_assoc]

/-! ## Blocks, values and the chain sum -/

/-- The values of §0: two bits per block and a null value where both are 0. -/
structure Blocks where
  X : Nat → Type u
  α : ∀ j, X j → Bool
  β : ∀ j, X j → Bool
  null : ∀ j, X j
  α_null : ∀ j, α j (null j) = false
  β_null : ∀ j, β j (null j) = false

namespace Blocks

variable (B : Blocks.{u})

abbrev Pt := ∀ j, B.X j

/-- The term `α(ζ_j) β(ζ_{j+1})`. -/
def term (ζ : B.Pt) (j : Nat) : Bool := B.α j (ζ j) && B.β (j + 1) (ζ (j + 1))

/-- `chain ζ lo n = Σ_{lo ≤ j < lo+n} α(ζ_j) β(ζ_{j+1})` mod 2. -/
def chain (ζ : B.Pt) (lo n : Nat) : Bool := fold (B.term ζ) lo n

/-- The note's `Q_k`: the sum over `σ ≤ j ≤ k − 2`. -/
def Q (σ k : Nat) (ζ : B.Pt) : Bool := B.chain ζ σ (k - 1 - σ)

/-! ### Prop 2.1(a): the chain name is global -/

/-- Switching block `j` from null to a value with `(α, β) = (1, 0)`, when
`β(ζ_{j+1}) = 1`, flips every chain sum whose range contains `j`. -/
theorem chain_flip (ζ ζ' : B.Pt) (j : Nat)
    (hsame : ∀ i, i ≠ j → ζ' i = ζ i) (hnull : ζ j = B.null j)
    (hα : B.α j (ζ' j) = true) (hβ : B.β j (ζ' j) = false)
    (hnext : B.β (j + 1) (ζ (j + 1)) = true) (lo n : Nat) :
    B.chain ζ' lo n = (B.chain ζ lo n ^^ decide (lo ≤ j ∧ j < lo + n)) := by
  have hdiff : ∀ i, i ≠ j → (B.term ζ' i ^^ B.term ζ i) = false := by
    intro i hi
    by_cases hij : i + 1 = j
    · subst hij
      simp only [term, hsame i hi, hβ, hnull, B.β_null, Bool.and_false, Bool.xor_self]
    · simp [term, hsame i hi, hsame (i + 1) hij]
  have hj : (B.term ζ' j ^^ B.term ζ j) = true := by
    simp [term, hα, hnull, B.α_null, hsame (j + 1) (by omega), hnext]
  have key := fold_single (t := fun i => B.term ζ' i ^^ B.term ζ i) (lo := lo) (j₀ := j) hdiff n
  rw [fold_xor] at key
  simp only [chain]
  rw [hj, Bool.and_true] at key
  rw [← key]
  cases fold (B.term ζ') lo n <;> cases fold (B.term ζ) lo n <;> rfl

/-! ### Prop 2.1(b): the chain name is structured -/

/-- Blocks `≤ a` from `c₁`, blocks `> a` from `c₂`. -/
def mix (a : Nat) (c₁ c₂ : B.Pt) : B.Pt := fun j => if j ≤ a then c₁ j else c₂ j

/-- **Second difference.** Vary the blocks `≤ a` (z or z′) and the blocks
`> a` (u or u′). The xor of the four chain sums is
`(α z_a ⊕ α z′_a) ∧ (β u_{a+1} ⊕ β u′_{a+1})` if `a` is in range, else 0. -/
theorem second_difference (a : Nat) (z z' u u' : B.Pt) (lo n : Nat) :
    (B.chain (B.mix a z u) lo n ^^ B.chain (B.mix a z' u) lo n ^^
      B.chain (B.mix a z u') lo n ^^ B.chain (B.mix a z' u') lo n) =
    (decide (lo ≤ a ∧ a < lo + n) &&
      ((B.α a (z a) ^^ B.α a (z' a)) && (B.β (a + 1) (u (a + 1)) ^^ B.β (a + 1) (u' (a + 1))))) := by
  let d : Nat → Bool := fun j =>
    B.term (B.mix a z u) j ^^ B.term (B.mix a z' u) j ^^
      B.term (B.mix a z u') j ^^ B.term (B.mix a z' u') j
  have hoff : ∀ j, j ≠ a → d j = false := by
    intro j hj
    by_cases hlt : j < a
    · have h1 : j ≤ a := by omega
      have h2 : j + 1 ≤ a := by omega
      simp only [d, term, mix, if_pos h1, if_pos h2]
      cases B.α j (z j) && B.β (j + 1) (z (j + 1)) <;>
        cases B.α j (z' j) && B.β (j + 1) (z' (j + 1)) <;> rfl
    · have h1 : ¬ j ≤ a := by omega
      have h2 : ¬ j + 1 ≤ a := by omega
      simp only [d, term, mix, if_neg h1, if_neg h2]
      cases B.α j (u j) && B.β (j + 1) (u (j + 1)) <;>
        cases B.α j (u' j) && B.β (j + 1) (u' (j + 1)) <;> rfl
  have hat : d a = ((B.α a (z a) ^^ B.α a (z' a)) &&
      (B.β (a + 1) (u (a + 1)) ^^ B.β (a + 1) (u' (a + 1)))) := by
    have h1 : a ≤ a := Nat.le_refl a
    have h2 : ¬ a + 1 ≤ a := by omega
    simp only [d, term, mix, if_pos h1, if_neg h2]
    cases B.α a (z a) <;> cases B.α a (z' a) <;>
      cases B.β (a + 1) (u (a + 1)) <;> cases B.β (a + 1) (u' (a + 1)) <;> rfl
  have key := fold_single (t := d) (lo := lo) (j₀ := a) hoff n
  rw [hat] at key
  rw [← key]
  simp only [chain, d, fold_xor]

/-- With values of different `α` at block `a` and different `β` at block
`a + 1` (full projection), the chain sum is not constant in the two parts. -/
theorem not_constant (a : Nat) (z z' u u' : B.Pt) (lo n : Nat)
    (hr : lo ≤ a ∧ a < lo + n)
    (hα : B.α a (z a) ≠ B.α a (z' a))
    (hβ : B.β (a + 1) (u (a + 1)) ≠ B.β (a + 1) (u' (a + 1))) :
    ¬ (B.chain (B.mix a z u) lo n = B.chain (B.mix a z' u) lo n ∧
       B.chain (B.mix a z u) lo n = B.chain (B.mix a z u') lo n ∧
       B.chain (B.mix a z u) lo n = B.chain (B.mix a z' u') lo n) := by
  intro ⟨e1, e2, e3⟩
  have h := B.second_difference a z z' u u' lo n
  rw [← e1, ← e2, ← e3] at h
  have hx : (B.α a (z a) ^^ B.α a (z' a)) = true := by
    revert hα; cases B.α a (z a) <;> cases B.α a (z' a) <;> simp
  have hy : (B.β (a + 1) (u (a + 1)) ^^ B.β (a + 1) (u' (a + 1))) = true := by
    revert hβ; cases B.β (a + 1) (u (a + 1)) <;> cases B.β (a + 1) (u' (a + 1)) <;> simp
  rw [hx, hy, decide_eq_true hr] at h
  cases hc : B.chain (B.mix a z u) lo n <;> simp [hc] at h

/-! ### Prop 2.1(c): the chain name is stage-rigid -/

/-- **Split at a cut.** Blocks `≤ lo + n` from the head `c`, the rest from the
tail `h`. Then `Q_k(c⌢h) = Q_{K′}(c) ⊕ α(c_{K′−1}) β(h_{K′}) ⊕ R(h)`, with
`K′ − 1 = lo + n` and `R(h)` a chain sum of the tail alone. -/
theorem chain_split (lo n m : Nat) (c h : B.Pt) :
    B.chain (B.mix (lo + n) c h) lo (n + 1 + m) =
      (B.chain c lo n ^^ (B.α (lo + n) (c (lo + n)) && B.β (lo + n + 1) (h (lo + n + 1))) ^^
        B.chain h (lo + n + 1) m) := by
  simp only [chain]
  rw [fold_append, fold_append]
  have e1 : fold (B.term (B.mix (lo + n) c h)) lo n = fold (B.term c) lo n := by
    apply fold_congr
    intro j _ hj
    have h1 : j ≤ lo + n := by omega
    have h2 : j + 1 ≤ lo + n := by omega
    simp [term, mix, h1, h2]
  have e2 : fold (B.term (B.mix (lo + n) c h)) (lo + n) 1 =
      (B.α (lo + n) (c (lo + n)) && B.β (lo + n + 1) (h (lo + n + 1))) := by
    have h3 : ¬ lo + n + 1 ≤ lo + n := by omega
    simp [fold, term, mix, h3]
  have e3 : fold (B.term (B.mix (lo + n) c h)) (lo + (n + 1)) m = fold (B.term h) (lo + n + 1) m := by
    rw [show lo + (n + 1) = lo + n + 1 by omega]
    apply fold_congr
    intro j hj _
    have h1 : ¬ j ≤ lo + n := by omega
    have h2 : ¬ j + 1 ≤ lo + n := by omega
    simp [term, mix, h1, h2]
  rw [e1, e2, e3]

/-- **Stage rigidity.** Two heads give the same chain sum for every tail iff
they agree on `Q_{K′}` and on `α` at block `K′ − 1`. (So no compensating
group structure: a group with full projection at block `K′ − 1` contains a
head that changes `α` there.) Needs one tail with `β = 1` at block `K′`. -/
theorem tail_equiv_iff (lo n m : Nat) (c c' : B.Pt)
    (hβ : ∃ h₁ : B.Pt, B.β (lo + n + 1) (h₁ (lo + n + 1)) = true) :
    (∀ h : B.Pt, B.chain (B.mix (lo + n) c h) lo (n + 1 + m) =
        B.chain (B.mix (lo + n) c' h) lo (n + 1 + m)) ↔
      (B.chain c lo n = B.chain c' lo n ∧
        B.α (lo + n) (c (lo + n)) = B.α (lo + n) (c' (lo + n))) := by
  constructor
  · intro hall
    obtain ⟨h₁, hb⟩ := hβ
    have e0 := hall B.null
    have e1 := hall h₁
    rw [chain_split, chain_split] at e0 e1
    rw [B.β_null] at e0
    rw [hb] at e1
    simp only [Bool.and_false, Bool.and_true] at e0 e1
    revert e0 e1
    cases B.chain c lo n <;> cases B.chain c' lo n <;>
      cases B.α (lo + n) (c (lo + n)) <;> cases B.α (lo + n) (c' (lo + n)) <;>
      cases B.chain B.null (lo + n + 1) m <;> cases B.chain h₁ (lo + n + 1) m <;> simp
  · intro ⟨e1, e2⟩ h
    rw [chain_split, chain_split, e1, e2]

/-! ### Prop 2.2: the chain name loses, at cost 0 -/

/-- The tree `q`: after block `m`, a non-null block is followed by a null one. -/
def OnTree (m : Nat) (y : B.Pt) : Prop :=
  ∀ j, m ≤ j → y j ≠ B.null j → y (j + 1) = B.null (j + 1)

/-- On the tree, every term at or after `m` vanishes. -/
theorem term_eq_false (m : Nat) (y : B.Pt) (hy : B.OnTree m y) (j : Nat) (hj : m ≤ j) :
    B.term y j = false := by
  by_cases h : y j = B.null j
  · simp [term, h, B.α_null]
  · simp [term, hy j hj h, B.β_null]

/-- **Prop 2.2, the constancy.** Let the stem end with a null block `m`. Two
branches of the tree that agree up to block `m` have the same chain sums,
over every range. So the chain name is constant on `[q]`. -/
theorem chain_const_on_tree (m : Nat) (y y' : B.Pt)
    (hagree : ∀ j, j ≤ m → y j = y' j) (hnull : y m = B.null m)
    (hy : B.OnTree (m + 1) y) (hy' : B.OnTree (m + 1) y') (lo n : Nat) :
    B.chain y lo n = B.chain y' lo n := by
  have hy0 : B.OnTree m y := by
    intro j hj hne
    by_cases e : j = m
    · subst e; exact absurd hnull hne
    · exact hy j (by omega) hne
  have hy0' : B.OnTree m y' := by
    intro j hj hne
    by_cases e : j = m
    · subst e; rw [← hagree j (Nat.le_refl _)] at hne; exact absurd hnull hne
    · exact hy' j (by omega) hne
  apply fold_congr
  intro j _ _
  by_cases hj : j < m
  · simp [term, hagree j (by omega), hagree (j + 1) (by omega)]
  · rw [B.term_eq_false m y hy0 j (by omega), B.term_eq_false m y' hy0' j (by omega)]

/-- Past the stem the chain sum stops changing: `Q` is one fixed bit. -/
theorem chain_stable (m : Nat) (y : B.Pt) (hnull : y m = B.null m)
    (hy : B.OnTree (m + 1) y) (lo n k : Nat) (hk : m ≤ lo + n) :
    B.chain y lo (n + k) = B.chain y lo n := by
  have hy0 : B.OnTree m y := by
    intro j hj hne
    by_cases e : j = m
    · subst e; exact absurd hnull hne
    · exact hy j (by omega) hne
  simp only [chain]
  rw [fold_append, fold_false k (fun j hj _ => B.term_eq_false m y hy0 j (by omega))]
  cases fold (B.term y) lo n <;> rfl

/-- **Prop 2.2, full projection.** Above any node of the tree (a point `u`
obeying the rule on its first `L` blocks), every block `j ≥ L + 1` takes
every value `v` on some branch: `u↾L ⌢ 0 ⋯ 0 ⌢ v ⌢ 0 ⋯`. -/
theorem tree_full_projection (m L j : Nat) (u : B.Pt)
    (hu : ∀ t, m ≤ t → t + 1 < L → u t ≠ B.null t → u (t + 1) = B.null (t + 1))
    (hj : L + 1 ≤ j) (v : B.X j) :
    ∃ y : B.Pt, B.OnTree m y ∧ (∀ t, t < L → y t = u t) ∧ y j = v := by
  let y : B.Pt := fun t =>
    if t < L then u t else if h : t = j then cast (congrArg B.X h.symm) v else B.null t
  refine ⟨y, ?_, ?_, ?_⟩
  · intro t ht hne
    by_cases h1 : t + 1 < L
    · have a1 : y t = u t := by simp [y, show t < L by omega]
      have a2 : y (t + 1) = u (t + 1) := by simp [y, h1]
      rw [a1] at hne
      rw [a2]
      exact hu t ht h1 hne
    · by_cases h2 : t + 1 = L
      · have h3 : ¬ t + 1 = j := by omega
        simp [y, h1, h3]
      · -- t ≥ L, so y t ≠ null forces t = j
        have h4 : ¬ t < L := by omega
        by_cases h5 : t = j
        · have h6 : ¬ t + 1 = j := by omega
          simp [y, h1, h6]
        · exact absurd (by simp [y, h4, h5]) hne
  · intro t ht
    simp [y, ht]
  · have h1 : ¬ j < L := by omega
    simp [y, h1]

end Blocks

/-! ## Non-vacuity: a concrete block system

Every block is `Fin 4` with `(α, β)` = `(0,0), (1,0), (0,1), (1,1)`, as in
§0 (this needs `|X_j| ≥ 4`). The rigidity hypothesis of `tail_equiv_iff`
holds, and the chain name really does flip, so the statements above are
not about an empty situation. -/

def fourBlocks : Blocks.{0} where
  X := fun _ => Fin 4
  α := fun _ x => x.val % 2 == 1
  β := fun _ x => x.val / 2 == 1
  null := fun _ => 0
  α_null := fun _ => rfl
  β_null := fun _ => rfl

theorem fourBlocks_beta_one (k : Nat) : ∃ h₁ : fourBlocks.Pt, fourBlocks.β k (h₁ k) = true :=
  ⟨fun _ => (2 : Fin 4), by simp [fourBlocks]⟩

/-- The point `(1, 2, 0, 0, …)`: block 0 has `(α, β) = (1, 0)`, block 1 has `(0, 1)`. -/
def samplePt : fourBlocks.Pt := fun j => (if j = 0 then 1 else if j = 1 then 2 else 0 : Fin 4)

/-- The chain sum over blocks `0, 1` of `(1, 2, 0, …)`: `α(1)β(2) = 1`. -/
example : fourBlocks.chain samplePt 0 2 = true := by decide

end RigidChainName
