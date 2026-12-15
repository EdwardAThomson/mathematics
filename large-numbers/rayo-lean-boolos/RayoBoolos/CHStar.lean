/-
`RayoBoolos.CHStar`: the continuum hypothesis in 535 symbols of `∈, =`.

`CH-AND-NAMING.md` §1 writes CH as a sentence `CH*` of the pure language of
set theory, with symbols counted as in `ch-naming/ch_formula.py`, and argues on
paper (Lemma 1) that ZFC proves `CH* ↔ CH`. This file machine-checks both
halves of that claim, in the `SF` syntax and the `Sat` semantics of
`PureSetNumerals.lean`:

* `size_CHstar : size CHstar = 535`, by computation; and the building blocks
  have the sizes of the table in §1 (`⊆` 21, chain 92, `Fin` 149, `Ctbl` 306,
  `Inf` 45);
* `sat_CHstar_iff : Sat U CHstar s ↔ 𝔠 = ℵ₁` for every family `U` of sets that
  is transitive, closed under power set and contains `ω` (`Good U`);
* the same for the 1,147-symbol formula that names 1 if CH holds and 0
  otherwise (`size_nameF`, `sat_nameF_iff`);
* `Good` holds for the whole universe of `ZFSet` and for every `V_λ` with `λ`
  a limit above `ω`, in particular `V_{ω+ω}` (`sat_CHstar_Vωω`).

Here `ZFSet` is Mathlib's model of ZFC inside Lean, `𝔠 = 2^ℵ₀` is Mathlib's
`Cardinal.continuum`, and the cardinalities of sets in the model are computed
in Lean. So the theorem says: the sentence `CH*` is true in the model exactly
when CH is true. Lean proves neither CH nor its negation; the equivalence is
what is proved.

**The sentence** (as in the script, every operand parenthesised):

```
Fin(S)  : every nonempty family of subsets of S has a ⊆-maximal member
Ctbl(C) : C is covered by a ⊆-chain of finite sets
Inf(X)  : X is nonempty and every element of X belongs to an element of X
CH*     : ∃X [ Inf(X) ∧ ∃K ( K is a ⊆-chain ∧ every member of K is Ctbl
                           ∧ every subset of X is a member of a member of K ) ]
```

**Proof outline.** `Fin` is Tarski finiteness (`tarski_iff_finite`). A chain
of finite sets has at most one member of each size, so `Ctbl` is
countability (`ctbl_iff_countable`). `Inf(X)` forces `X` infinite (an
element of maximal rank would belong to nothing in `X`) and holds of `ω`.
The one real step is `chain_union_le`: the union of a `⊆`-chain of countable
sets has at most `ℵ₁` elements. (Take `ℵ₁` points of the union and a member
of the chain through each; these members cover at most `ℵ₁` points, so if the
union were bigger some member of the chain would contain a point outside all
of them, and that member must then contain all `ℵ₁` points.) For the
converse, under CH a well-order of `P(ω)` of type `ω₁` gives the chain of its
initial segments.
-/

module

public import RayoBoolos.PureSetNumerals
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section

namespace RayoBoolos.CHStar

open ZFSet Cardinal RayoBoolos.PureSet RayoBoolos.PureSet.SF

universe u

/-! ### The formulas -/

/-- `a ⊆ b`, with bound variable `t`. -/
def subF (a b t : ℕ) : SF := all t (imp (mem t a) (mem t b))

/-- `∀ v ∈ x_s, φ`. -/
def allIn (s v : ℕ) (φ : SF) : SF := all v (imp (mem v s) φ)

/-- `∃ v ∈ x_s, φ`. -/
def exIn (s v : ℕ) (φ : SF) : SF := ex v (and (mem v s) φ)

/-- `x_K` is a `⊆`-chain. Bound variables `t, t+1, t+2`. -/
def chainF (K t : ℕ) : SF :=
  allIn K t (allIn K (t + 1) (or (subF t (t + 1) (t + 2)) (subF (t + 1) t (t + 2))))

/-- Tarski: every nonempty family of subsets of `x_S` has a `⊆`-maximal member. -/
def finF (S t : ℕ) : SF :=
  all t (imp (and (ex (t + 1) (mem (t + 1) t)) (allIn t (t + 1) (subF (t + 1) S (t + 2))))
    (exIn t (t + 1) (allIn t (t + 2)
      (imp (subF (t + 1) (t + 2) (t + 3)) (subF (t + 2) (t + 1) (t + 3))))))

/-- `x_C` is covered by a chain of finite sets. -/
def ctblF (C t : ℕ) : SF :=
  ex t (and (and (chainF t (t + 1)) (allIn t (t + 1) (finF (t + 1) (t + 2))))
    (allIn C (t + 1) (exIn t (t + 2) (mem (t + 1) (t + 2)))))

/-- `x_X` is nonempty and every element of `x_X` belongs to an element of `x_X`. -/
def infF (X t : ℕ) : SF :=
  and (ex t (mem t X)) (allIn X t (exIn X (t + 1) (mem t (t + 1))))

/-- Every subset of `x_X` is a member of a member of a chain of countable sets. -/
def coverF (X t : ℕ) : SF :=
  ex t (and (and (chainF t (t + 1)) (allIn t (t + 1) (ctblF (t + 1) (t + 2))))
    (all (t + 1) (imp (subF (t + 1) X (t + 2)) (exIn t (t + 2) (mem (t + 1) (t + 2))))))

/-- `CH*` with all bound variables `≥ t`. -/
def chF (t : ℕ) : SF := ex t (and (infF t (t + 1)) (coverF t (t + 1)))

/-- **The sentence `CH*`** of `CH-AND-NAMING.md` §1. -/
def CHstar : SF := chF 0

/-- `x_y = ∅`, bound variable `t`. -/
def emptyF (y t : ℕ) : SF := not (ex t (mem t y))

/-- The naming formula of §1: `x_0 = 1` if CH holds, `x_0 = 0` otherwise.
As in the script, `(CH* ∧ x = {∅}) ∨ (¬CH* ∧ x = ∅)`, with two copies of `CH*`. -/
def nameF : SF :=
  or (and (chF 1) (and (ex 1 (mem 1 0)) (allIn 0 1 (emptyF 1 2))))
    (and (not (chF 1)) (emptyF 0 1))

/-! ### Sizes (the table of `CH-AND-NAMING.md` §1) -/

theorem size_subF (a b t : ℕ) : size (subF a b t) = 21 := by
  simp [subF, size]
theorem size_chainF (K t : ℕ) : size (chainF K t) = 92 := by
  simp [chainF, allIn, subF, size]
theorem size_finF (S t : ℕ) : size (finF S t) = 149 := by
  simp [finF, allIn, exIn, subF, size]
theorem size_ctblF (C t : ℕ) : size (ctblF C t) = 306 := by
  simp [ctblF, chainF, finF, allIn, exIn, subF, size]
theorem size_infF (X t : ℕ) : size (infF X t) = 45 := by
  simp [infF, allIn, exIn, size]

/-- **`CH*` has 535 symbols.** -/
theorem size_CHstar : size CHstar = 535 := rfl

/-- The CH-dependent naming formula has 1,147 symbols. -/
theorem size_nameF : size nameF = 1147 := rfl

/-! ### Good universes -/

/-- A family of sets in which `CH*` means CH: transitive, closed under power
set, and containing `ω`. -/
structure Good (U : ZFSet.{u} → Prop) : Prop where
  trans : ∀ {a b : ZFSet.{u}}, U b → a ∈ b → U a
  powerset : ∀ {a : ZFSet.{u}}, U a → U (ZFSet.powerset a)
  omega : U ZFSet.omega

variable {U : ZFSet.{u} → Prop}

lemma Good.sub (hU : Good U) {a b : ZFSet.{u}} (ha : U a) (h : b ⊆ a) : U b :=
  hU.trans (hU.powerset ha) (mem_powerset.2 h)

/-- The elements of a set, as a `Set`. -/
def els (x : ZFSet.{u}) : Set ZFSet.{u} := {z | z ∈ x}

@[simp] lemma mem_els {x z : ZFSet.{u}} : z ∈ els x ↔ z ∈ x := Iff.rfl

lemma els_subset {x y : ZFSet.{u}} : els x ⊆ els y ↔ x ⊆ y :=
  ⟨fun h => subset_def.2 fun _ hz => h hz, fun h _ hz => subset_def.1 h hz⟩

lemma els_injective : Function.Injective (els : ZFSet.{u} → Set ZFSet.{u}) := by
  intro x y h
  ext z
  change z ∈ els x ↔ z ∈ els y
  rw [h]

/-- `x_K` is a `⊆`-chain (meaning). -/
def ZChain (k : ZFSet.{u}) : Prop := ∀ x ∈ k, ∀ y ∈ k, x ⊆ y ∨ y ⊆ x

lemma subU (hU : Good U) {x y : ZFSet.{u}} (hx : U x) :
    (∀ z, U z → z ∈ x → z ∈ y) ↔ x ⊆ y :=
  ⟨fun h => subset_def.2 fun z hz => h z (hU.trans hx hz) hz,
   fun h _ _ hz => subset_def.1 h hz⟩

/-! ### Unfolding lemmas -/

section Unfold

variable (U)

lemma sat_subF {a b t : ℕ} (hat : a < t) (hbt : b < t) (s : ℕ → ZFSet.{u}) :
    Sat U (subF a b t) s ↔ ∀ z, U z → z ∈ s a → z ∈ s b := by
  simp (disch := omega) only [subF, sat_all, sat_imp, sat_mem, Function.update_of_ne,
    Function.update_self]

lemma sat_allIn {x v : ℕ} (h : x ≠ v) (φ : SF) (s : ℕ → ZFSet.{u}) :
    Sat U (allIn x v φ) s ↔ ∀ a, U a → a ∈ s x → Sat U φ (Function.update s v a) := by
  simp only [allIn, sat_all, sat_imp, sat_mem, Function.update_self,
    Function.update_of_ne h]

lemma sat_exIn {x v : ℕ} (h : x ≠ v) (φ : SF) (s : ℕ → ZFSet.{u}) :
    Sat U (exIn x v φ) s ↔ ∃ a, U a ∧ a ∈ s x ∧ Sat U φ (Function.update s v a) := by
  simp only [exIn, sat_ex, sat_and, sat_mem, Function.update_self,
    Function.update_of_ne h]

end Unfold

/-! ### `⊆`-chains -/

theorem sat_chainF (hU : Good U) {K t : ℕ} (hKt : K < t) (s : ℕ → ZFSet.{u})
    (hK : U (s K)) : Sat U (chainF K t) s ↔ ZChain (s K) := by
  rw [chainF, sat_allIn U (by omega)]
  constructor
  · intro h x hx y hy
    have hxU := hU.trans hK hx
    have hyU := hU.trans hK hy
    have h1 := h x hxU hx
    rw [sat_allIn U (by omega)] at h1
    have h2 := h1 y hyU (by simp (disch := omega) only [Function.update_of_ne]; exact hy)
    rw [sat_or, sat_subF U (by omega) (by omega), sat_subF U (by omega) (by omega)] at h2
    simp (disch := omega) only [Function.update_of_ne, Function.update_self] at h2
    rwa [subU hU hxU, subU hU hyU] at h2
  · intro h x hxU hx
    rw [sat_allIn U (by omega)]
    intro y hyU hy
    simp (disch := omega) only [Function.update_of_ne] at hy
    rw [sat_or, sat_subF U (by omega) (by omega), sat_subF U (by omega) (by omega)]
    simp (disch := omega) only [Function.update_of_ne, Function.update_self]
    rw [subU hU hxU, subU hU hyU]
    exact h x hx y hy

/-! ### Tarski finiteness -/

/-- A finite set satisfies Tarski's condition. -/
lemma tarski_of_finite {S : ZFSet.{u}} (hS : (els S).Finite) (A : ZFSet.{u})
    (hne : ∃ a, a ∈ A) (hsub : ∀ a ∈ A, a ⊆ S) :
    ∃ m ∈ A, ∀ a ∈ A, m ⊆ a → a ⊆ m := by
  have hAfin : (els A).Finite := by
    refine Set.Finite.of_finite_image (f := els) ?_ (els_injective.injOn)
    refine hS.powerset.subset ?_
    rintro _ ⟨a, ha, rfl⟩
    exact els_subset.2 (hsub a ha)
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image (els A) (fun a => (els a).ncard) hAfin ⟨a₀, ha₀⟩
  refine ⟨m, hm, fun a ha hma => ?_⟩
  have hafin : (els a).Finite := hS.subset (els_subset.2 (hsub a ha))
  have := Set.eq_of_subset_of_ncard_le (els_subset.2 hma) (hmax a ha) hafin
  rw [← els_subset, ← this]

/-- An infinite set fails Tarski's condition, with a witness family in `U`. -/
lemma not_tarski_of_infinite (hU : Good U) {S : ZFSet.{u}} (hSU : U S)
    (hS : (els S).Infinite) :
    ∃ A, U A ∧ (∃ a, a ∈ A) ∧ (∀ a ∈ A, a ⊆ S) ∧ ∀ m ∈ A, ∃ a ∈ A, m ⊆ a ∧ ¬ a ⊆ m := by
  refine ⟨(ZFSet.powerset S).sep (fun a => (els a).Finite), ?_, ?_, ?_, ?_⟩
  · exact hU.sub (hU.powerset hSU) sep_subset
  · refine ⟨∅, mem_sep.2 ⟨mem_powerset.2 (empty_subset _), ?_⟩⟩
    convert Set.finite_empty
    ext z; simp [notMem_empty]
  · intro a ha
    exact mem_powerset.1 (mem_sep.1 ha).1
  · intro m hm
    obtain ⟨hmS, hmfin⟩ := mem_sep.1 hm
    obtain ⟨x, hxS, hxm⟩ := (hS.sdiff hmfin).nonempty
    refine ⟨insert x m, mem_sep.2 ⟨mem_powerset.2 ?_, ?_⟩, ?_, ?_⟩
    · refine subset_def.2 fun z hz => ?_
      rcases mem_insert_iff.1 hz with rfl | hz
      · exact hxS
      · exact subset_def.1 (mem_powerset.1 hmS) hz
    · refine (hmfin.insert x).subset fun z hz => ?_
      rcases mem_insert_iff.1 hz with rfl | hz
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ hz
    · exact subset_def.2 fun z hz => mem_insert_iff.2 (Or.inr hz)
    · intro h
      exact hxm (subset_def.1 h (mem_insert x m))

theorem sat_finF (hU : Good U) {S t : ℕ} (hSt : S < t) (s : ℕ → ZFSet.{u})
    (hS : U (s S)) : Sat U (finF S t) s ↔ (els (s S)).Finite := by
  rw [finF, sat_all]
  simp only [sat_imp, sat_and, sat_ex, sat_mem]
  simp (disch := omega) only [Function.update_of_ne, Function.update_self]
  constructor
  · intro h
    by_contra hinf
    obtain ⟨A, hAU, ⟨a₀, ha₀⟩, hsub, hnomax⟩ := not_tarski_of_infinite hU hS hinf
    have h1 := h A hAU
    rw [sat_allIn U (by omega), sat_exIn U (by omega)] at h1
    simp only [Function.update_self] at h1
    obtain ⟨m, hmU, hm, hmax⟩ := h1 ⟨⟨a₀, hU.trans hAU ha₀, ha₀⟩, fun a haU ha => by
      rw [sat_subF U (by omega) (by omega)]
      simp (disch := omega) only [Function.update_of_ne, Function.update_self]
      rw [subU hU haU]; exact hsub a ha⟩
    rw [sat_allIn U (by omega)] at hmax
    obtain ⟨a, ha, hma, hnot⟩ := hnomax m hm
    have := hmax a (hU.trans hAU ha) (by
      simp (disch := omega) only [Function.update_of_ne, Function.update_self]; exact ha)
    rw [sat_imp, sat_subF U (by omega) (by omega), sat_subF U (by omega) (by omega)] at this
    simp (disch := omega) only [Function.update_of_ne, Function.update_self] at this
    rw [subU hU hmU, subU hU (hU.trans hAU ha)] at this
    exact hnot (this hma)
  · intro hfin A hAU ⟨⟨a₀, _, ha₀⟩, hsub⟩
    rw [sat_allIn U (by omega)] at hsub
    rw [sat_exIn U (by omega)]
    simp only [Function.update_self]
    have hsub' : ∀ a ∈ A, a ⊆ s S := by
      intro a ha
      have := hsub a (hU.trans hAU ha) (by
        simp (disch := omega) only [Function.update_self]; exact ha)
      rw [sat_subF U (by omega) (by omega)] at this
      simp (disch := omega) only [Function.update_of_ne, Function.update_self] at this
      rwa [subU hU (hU.trans hAU ha)] at this
    obtain ⟨m, hm, hmax⟩ := tarski_of_finite hfin A ⟨a₀, ha₀⟩ hsub'
    refine ⟨m, hU.trans hAU hm, hm, ?_⟩
    rw [sat_allIn U (by omega)]
    intro a haU ha
    simp (disch := omega) only [Function.update_of_ne, Function.update_self] at ha
    rw [sat_imp, sat_subF U (by omega) (by omega), sat_subF U (by omega) (by omega)]
    simp (disch := omega) only [Function.update_of_ne, Function.update_self]
    rw [subU hU (hU.trans hAU hm), subU hU haU]
    exact hmax a ha

/-! ### Countability -/

/-- A set covered by a chain of finite sets is countable: the chain has at
most one member of each size. -/
lemma countable_of_cover {C D : ZFSet.{u}} (hD : ZChain D)
    (hfin : ∀ d ∈ D, (els d).Finite) (hcov : ∀ c ∈ C, ∃ d ∈ D, c ∈ d) :
    (els C).Countable := by
  have hDc : (els D).Countable := by
    have hinj : Set.InjOn (fun d => (els d).ncard) (els D) := by
      intro d₁ h₁ d₂ h₂ heq
      rcases hD d₁ h₁ d₂ h₂ with h | h
      · exact els_injective
          (Set.eq_of_subset_of_ncard_le (els_subset.2 h) (le_of_eq heq.symm) (hfin d₂ h₂))
      · exact (els_injective
          (Set.eq_of_subset_of_ncard_le (els_subset.2 h) (le_of_eq heq) (hfin d₁ h₁))).symm
    exact Set.countable_iff_exists_injOn.2 ⟨_, hinj⟩
  refine (hDc.biUnion fun d hd => (hfin d hd).countable).mono ?_
  intro c hc
  obtain ⟨d, hd, hcd⟩ := hcov c hc
  exact Set.mem_biUnion hd hcd

/-- Conversely, a countable set is covered by a chain of finite sets in `U`:
the initial segments of an enumeration. -/
lemma cover_of_countable (hU : Good U) {C : ZFSet.{u}} (hC : U C) (hc : (els C).Countable) :
    ∃ D, U D ∧ ZChain D ∧ (∀ d ∈ D, (els d).Finite) ∧ ∀ c ∈ C, ∃ d ∈ D, c ∈ d := by
  rcases (els C).eq_empty_or_nonempty with he | hne
  · refine ⟨∅, hU.sub hC (empty_subset _), fun x hx => absurd hx (notMem_empty x),
      fun d hd => absurd hd (notMem_empty d), fun c hc' => ?_⟩
    have : c ∈ els C := hc'
    rw [he] at this
    exact absurd this (Set.notMem_empty c)
  · obtain ⟨f, hf⟩ := hc.exists_eq_range hne
    let seg : ℕ → ZFSet.{u} := fun n => C.sep (fun x => ∃ i < n, x = f i)
    have seg_sub : ∀ n, seg n ⊆ C := fun n => sep_subset
    have seg_mono : ∀ {n m : ℕ}, n ≤ m → seg n ⊆ seg m := by
      intro n m h
      refine subset_def.2 fun z hz => ?_
      obtain ⟨hzC, i, hi, rfl⟩ := mem_sep.1 hz
      exact mem_sep.2 ⟨hzC, i, by omega, rfl⟩
    refine ⟨(ZFSet.powerset C).sep (fun d => ∃ n, d = seg n),
      hU.sub (hU.powerset hC) sep_subset, ?_, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨_, n, rfl⟩ := mem_sep.1 hx
      obtain ⟨_, m, rfl⟩ := mem_sep.1 hy
      rcases le_total n m with h | h
      · exact Or.inl (seg_mono h)
      · exact Or.inr (seg_mono h)
    · intro d hd
      obtain ⟨_, n, rfl⟩ := mem_sep.1 hd
      refine ((Set.finite_Iio n).image f).subset ?_
      intro z hz
      obtain ⟨_, i, hi, rfl⟩ := mem_sep.1 hz
      exact ⟨i, hi, rfl⟩
    · intro c hc'
      have : c ∈ Set.range f := by rw [← hf]; exact hc'
      obtain ⟨i, rfl⟩ := this
      exact ⟨seg (i + 1), mem_sep.2 ⟨mem_powerset.2 (seg_sub _), i + 1, rfl⟩,
        mem_sep.2 ⟨hc', i, by omega, rfl⟩⟩

theorem sat_ctblF (hU : Good U) {C t : ℕ} (hCt : C < t) (s : ℕ → ZFSet.{u})
    (hC : U (s C)) : Sat U (ctblF C t) s ↔ (els (s C)).Countable := by
  rw [ctblF, sat_ex]
  simp only [sat_and]
  constructor
  · rintro ⟨D, hDU, ⟨hch, hfin⟩, hcov⟩
    rw [sat_chainF hU (by omega) _ (by simp only [Function.update_self]; exact hDU)] at hch
    simp only [Function.update_self] at hch
    rw [sat_allIn U (by omega)] at hfin hcov
    apply countable_of_cover hch
    · intro d hd
      have := hfin d (hU.trans hDU hd) (by simp only [Function.update_self]; exact hd)
      rwa [sat_finF hU (by omega) _
        (by simp only [Function.update_self]; exact hU.trans hDU hd),
        Function.update_self] at this
    · intro c hc
      have := hcov c (hU.trans hC hc)
        (by simp (disch := omega) only [Function.update_of_ne]; exact hc)
      rw [sat_exIn U (by omega)] at this
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, sat_mem] at this
      obtain ⟨d, _, hd, hcd⟩ := this
      exact ⟨d, hd, hcd⟩
  · intro hc
    obtain ⟨D, hDU, hch, hfin, hcov⟩ := cover_of_countable hU hC hc
    refine ⟨D, hDU, ⟨?_, ?_⟩, ?_⟩
    · rw [sat_chainF hU (by omega) _ (by simp only [Function.update_self]; exact hDU)]
      simpa only [Function.update_self] using hch
    · rw [sat_allIn U (by omega)]
      intro d hdU hd
      simp only [Function.update_self] at hd
      rw [sat_finF hU (by omega) _ (by simp only [Function.update_self]; exact hdU)]
      simp only [Function.update_self]
      exact hfin d hd
    · rw [sat_allIn U (by omega)]
      intro c hcU hc'
      simp (disch := omega) only [Function.update_of_ne] at hc'
      rw [sat_exIn U (by omega)]
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, sat_mem]
      obtain ⟨d, hd, hcd⟩ := hcov c hc'
      exact ⟨d, hU.trans hDU hd, hd, hcd⟩

/-! ### `Inf` -/

/-- `x` is nonempty and every element of `x` belongs to an element of `x` (meaning). -/
def InfM (x : ZFSet.{u}) : Prop := (∃ y, y ∈ x) ∧ ∀ y ∈ x, ∃ z ∈ x, y ∈ z

theorem sat_infF (hU : Good U) {X t : ℕ} (hXt : X < t) (s : ℕ → ZFSet.{u})
    (hX : U (s X)) : Sat U (infF X t) s ↔ InfM (s X) := by
  rw [infF, sat_and, sat_ex, sat_allIn U (by omega)]
  simp (disch := omega) only [sat_mem, Function.update_of_ne, Function.update_self]
  constructor
  · rintro ⟨⟨y, _, hy⟩, h⟩
    refine ⟨⟨y, hy⟩, fun y hy => ?_⟩
    have := h y (hU.trans hX hy) hy
    rw [sat_exIn U (by omega)] at this
    simp (disch := omega) only [sat_mem, Function.update_of_ne, Function.update_self] at this
    obtain ⟨z, _, hz, hyz⟩ := this
    exact ⟨z, hz, hyz⟩
  · rintro ⟨⟨y, hy⟩, h⟩
    refine ⟨⟨y, hU.trans hX hy, hy⟩, fun y _ hy => ?_⟩
    rw [sat_exIn U (by omega)]
    simp (disch := omega) only [sat_mem, Function.update_of_ne, Function.update_self]
    obtain ⟨z, hz, hyz⟩ := h y hy
    exact ⟨z, hU.trans hX hz, hz, hyz⟩

/-- `Inf(X)` forces `X` to be infinite: an element of maximal rank would belong
to no element of `X`. -/
theorem infinite_of_infM {X : ZFSet.{u}} (h : InfM X) : (els X).Infinite := by
  obtain ⟨⟨y₀, hy₀⟩, h⟩ := h
  intro hfin
  obtain ⟨y, hy, hmax⟩ := Set.exists_max_image (els X) ZFSet.rank hfin ⟨y₀, hy₀⟩
  obtain ⟨z, hz, hyz⟩ := h y hy
  exact absurd (hmax z hz) (not_le.2 (rank_lt_of_mem hyz))

theorem infM_omega : InfM ZFSet.omega.{u} :=
  ⟨⟨∅, omega_zero⟩, fun y hy => ⟨insert y y, omega_succ hy, mem_insert y y⟩⟩

lemma mem_omega_iff {x : ZFSet.{u}} : x ∈ ZFSet.omega ↔ ∃ n : ℕ, x = ZFSet.mk (PSet.ofNat n) := by
  obtain ⟨y, rfl⟩ := Quotient.exists_rep x
  rw [mk_eq]
  change ZFSet.mk y ∈ ZFSet.mk PSet.omega ↔ _
  rw [mk_mem_iff, PSet.mem_def]
  constructor
  · rintro ⟨⟨n⟩, h⟩
    exact ⟨n, sound h⟩
  · rintro ⟨n, h⟩
    exact ⟨⟨n⟩, ZFSet.exact h⟩

/-! ### The key cardinal bound -/

/-- **The union of a `⊆`-chain of countable sets has at most `ℵ₁` elements.** -/
theorem chain_union_le {α : Type u} (K : Set (Set α))
    (hK : ∀ c ∈ K, ∀ d ∈ K, c ⊆ d ∨ d ⊆ c) (hc : ∀ c ∈ K, c.Countable) :
    #(⋃₀ K : Set α) ≤ ℵ₁ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨A, hAW, hA⟩ := le_mk_iff_exists_subset.1 hlt.le
  have hpick : ∀ a : A, ∃ c ∈ K, (a : α) ∈ c := fun a => Set.mem_sUnion.1 (hAW a.2)
  choose g hgK hga using hpick
  have hV : #(⋃ a : A, g a) ≤ ℵ₁ := by
    refine (mk_iUnion_le _).trans ?_
    calc #A * ⨆ a, #(g a) ≤ ℵ₁ * ℵ₁ := by
          refine mul_le_mul' hA.le (ciSup_le' fun a => ?_)
          exact (le_aleph0_iff_set_countable.2 (hc _ (hgK a))).trans aleph0_lt_aleph_one.le
      _ = ℵ₁ := mul_eq_self aleph0_lt_aleph_one.le
  have hnot : ¬ (⋃₀ K ⊆ ⋃ a : A, g a) := fun hsub =>
    (lt_irrefl _) (hlt.trans_le ((mk_le_mk_of_subset hsub).trans hV))
  obtain ⟨x, hxW, hxV⟩ := Set.not_subset.1 hnot
  obtain ⟨c, hcK, hxc⟩ := Set.mem_sUnion.1 hxW
  have hAc : A ⊆ c := by
    intro a ha
    rcases hK c hcK (g ⟨a, ha⟩) (hgK ⟨a, ha⟩) with h | h
    · exact absurd (Set.mem_iUnion.2 ⟨⟨a, ha⟩, h hxc⟩) hxV
    · exact h (hga ⟨a, ha⟩)
  have h1 : #A ≤ ℵ₀ :=
    (mk_le_mk_of_subset hAc).trans (le_aleph0_iff_set_countable.2 (hc c hcK))
  rw [hA] at h1
  exact absurd h1 (not_le.2 aleph0_lt_aleph_one)

/-! ### The cover clause and `CH*` -/

/-- Meaning of the second conjunct of `CH*`. -/
def CoverM (U : ZFSet.{u} → Prop) (x : ZFSet.{u}) : Prop :=
  ∃ K, U K ∧ ZChain K ∧ (∀ c ∈ K, (els c).Countable) ∧ ∀ r, r ⊆ x → ∃ c ∈ K, r ∈ c

theorem sat_coverF (hU : Good U) {X t : ℕ} (hXt : X < t) (s : ℕ → ZFSet.{u})
    (hX : U (s X)) : Sat U (coverF X t) s ↔ CoverM U (s X) := by
  rw [coverF, sat_ex]
  simp only [sat_and]
  apply exists_congr
  intro K
  constructor
  · rintro ⟨hKU, ⟨hch, hct⟩, hcov⟩
    refine ⟨hKU, ?_, ?_, ?_⟩
    · rw [sat_chainF hU (by omega) _ (by simp only [Function.update_self]; exact hKU)] at hch
      simpa only [Function.update_self] using hch
    · intro c hc
      rw [sat_allIn U (by omega)] at hct
      have := hct c (hU.trans hKU hc) (by simp only [Function.update_self]; exact hc)
      rwa [sat_ctblF hU (by omega) _
        (by simp only [Function.update_self]; exact hU.trans hKU hc),
        Function.update_self] at this
    · intro r hr
      rw [sat_all] at hcov
      have := hcov r (hU.sub hX hr)
      rw [sat_imp, sat_subF U (by omega) (by omega), sat_exIn U (by omega)] at this
      simp (disch := omega) only [sat_mem, Function.update_of_ne, Function.update_self] at this
      obtain ⟨c, _, hc, hrc⟩ := this ((subU hU (hU.sub hX hr)).2 hr)
      exact ⟨c, hc, hrc⟩
  · rintro ⟨hKU, hch, hct, hcov⟩
    refine ⟨hKU, ⟨?_, ?_⟩, ?_⟩
    · rw [sat_chainF hU (by omega) _ (by simp only [Function.update_self]; exact hKU)]
      simpa only [Function.update_self] using hch
    · rw [sat_allIn U (by omega)]
      intro c hcU hc
      simp only [Function.update_self] at hc
      rw [sat_ctblF hU (by omega) _ (by simp only [Function.update_self]; exact hcU)]
      simp only [Function.update_self]
      exact hct c hc
    · rw [sat_all]
      intro r hrU
      rw [sat_imp, sat_subF U (by omega) (by omega), sat_exIn U (by omega)]
      simp (disch := omega) only [sat_mem, Function.update_of_ne, Function.update_self]
      intro hr
      rw [subU hU hrU] at hr
      obtain ⟨c, hc, hrc⟩ := hcov r hr
      exact ⟨c, hU.trans hKU hc, hc, hrc⟩

theorem sat_chF_iff (hU : Good U) (t : ℕ) (s : ℕ → ZFSet.{u}) :
    Sat U (chF t) s ↔ ∃ X, U X ∧ InfM X ∧ CoverM U X := by
  rw [chF, sat_ex]
  simp only [sat_and]
  apply exists_congr
  intro X
  apply and_congr_right
  intro hXU
  have hX : U (Function.update s t X t) := by simp only [Function.update_self]; exact hXU
  rw [sat_infF hU (by omega) _ hX, sat_coverF hU (by omega) _ hX, Function.update_self]

/-- The continuum hypothesis, `2^ℵ₀ = ℵ₁`. -/
def CH : Prop := Cardinal.continuum.{0} = ℵ₁

/-- **Lemma 1 of `CH-AND-NAMING.md`, in meaning form.** -/
theorem exists_iff_CH (hU : Good U) : (∃ X, U X ∧ InfM X ∧ CoverM U X) ↔ CH := by
  constructor
  · rintro ⟨X, _, hInf, K, _, hch, hct, hcov⟩
    have hXinf := infinite_of_infM hInf
    let KK : Set (Set ZFSet.{u}) := els '' els K
    have hW : #(⋃₀ KK) ≤ ℵ₁ := by
      refine chain_union_le KK ?_ ?_
      · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
        rcases hch c hc d hd with h | h
        · exact Or.inl (els_subset.2 h)
        · exact Or.inr (els_subset.2 h)
      · rintro _ ⟨c, hc, rfl⟩
        exact hct c hc
    let e := hXinf.natEmbedding
    let φ : Set ℕ → ZFSet.{u} := fun S => X.sep (fun x => ∃ n ∈ S, x = (e n).1)
    have hφW : ∀ S, φ S ∈ ⋃₀ KK := by
      intro S
      obtain ⟨c, hc, h⟩ := hcov (φ S) sep_subset
      exact Set.mem_sUnion.2 ⟨els c, ⟨c, hc, rfl⟩, h⟩
    have key : ∀ {S T : Set ℕ} (n : ℕ), φ S = φ T → n ∈ S → n ∈ T := by
      intro S T n h hn
      have h1 : (e n).1 ∈ φ T := by
        rw [← h]
        exact mem_sep.2 ⟨(e n).2, n, hn, rfl⟩
      obtain ⟨_, m, hm, hnm⟩ := mem_sep.1 h1
      have : n = m := e.injective (Subtype.ext hnm)
      exact this ▸ hm
    have hinj : Function.Injective (fun S => (⟨φ S, hφW S⟩ : ⋃₀ KK)) := by
      intro S T h
      have h' : φ S = φ T := congrArg Subtype.val h
      ext n
      exact ⟨key n h', key n h'.symm⟩
    have h1 := lift_mk_le_lift_mk_of_injective hinj
    rw [mk_set_nat, lift_continuum, lift_uzero] at h1
    have h2 : lift.{u + 1} Cardinal.continuum.{0} ≤ ℵ₁ := by
      rw [lift_continuum]; exact h1.trans hW
    exact le_antisymm (lift_le_aleph_one.1 h2) aleph_one_le_continuum
  · intro hCH
    refine ⟨ZFSet.omega, hU.omega, infM_omega, ?_⟩
    have hPU : U (ZFSet.powerset ZFSet.omega) := hU.powerset hU.omega
    have hcard : #(els (ZFSet.powerset ZFSet.omega.{u})) ≤ ℵ₁ := by
      have hinj : Function.Injective
          (fun r : els (ZFSet.powerset ZFSet.omega.{u}) =>
            {n : ℕ | ZFSet.mk (PSet.ofNat n) ∈ r.1}) := by
        have key : ∀ {r₁ r₂ : els (ZFSet.powerset ZFSet.omega.{u})},
            {n : ℕ | ZFSet.mk (PSet.ofNat n) ∈ r₁.1} =
              {n : ℕ | ZFSet.mk (PSet.ofNat n) ∈ r₂.1} → ∀ z, z ∈ r₁.1 → z ∈ r₂.1 := by
          intro r₁ r₂ h z hz
          have hzω : z ∈ ZFSet.omega := subset_def.1 (mem_powerset.1 r₁.2) hz
          obtain ⟨n, rfl⟩ := mem_omega_iff.1 hzω
          have : n ∈ {n : ℕ | ZFSet.mk (PSet.ofNat n) ∈ r₁.1} := hz
          rw [h] at this
          exact this
        intro r₁ r₂ h
        apply Subtype.ext
        apply ZFSet.ext
        intro z
        exact ⟨key h z, key h.symm z⟩
      have h1 := lift_mk_le_lift_mk_of_injective hinj
      have hl : lift.{u + 1} (ℵ₁ : Cardinal.{0}) = ℵ₁ := lift_eq_aleph_one.2 rfl
      rw [mk_set_nat, hCH, lift_uzero, hl] at h1
      exact h1
    obtain ⟨r, wo, hr⟩ := Cardinal.exists_ord_eq (els (ZFSet.powerset ZFSet.omega.{u}))
    have hseg : ∀ x, {y | r y x}.Countable := by
      intro x
      have h1 := card_typein_lt x hr
      rw [Ordinal.card_typein] at h1
      exact le_aleph0_iff_set_countable.1 (lt_aleph_one_iff.1 (h1.trans_le hcard))
    let P := ZFSet.powerset ZFSet.omega.{u}
    let seg : els P → ZFSet.{u} := fun x => P.sep (fun z => ∃ hz : z ∈ P, r ⟨z, hz⟩ x ∨ z = x.1)
    have mono : ∀ {x y : els P}, (r x y ∨ x = y) → seg x ⊆ seg y := by
      intro x y hxy
      refine subset_def.2 fun z hz => ?_
      obtain ⟨hzP, hz', h⟩ := mem_sep.1 hz
      refine mem_sep.2 ⟨hzP, hz', ?_⟩
      rcases hxy with hxy | rfl
      · left
        rcases h with h | h
        · exact _root_.trans h hxy
        · have : (⟨z, hz'⟩ : els P) = x := Subtype.ext h
          rw [this]
          exact hxy
      · exact h
    refine ⟨(ZFSet.powerset P).sep (fun c => ∃ x : els P, c = seg x),
      hU.sub (hU.powerset hPU) sep_subset, ?_, ?_, ?_⟩
    · intro c hc d hd
      obtain ⟨_, x, rfl⟩ := mem_sep.1 hc
      obtain ⟨_, y, rfl⟩ := mem_sep.1 hd
      rcases trichotomous_of r x y with h | h | h
      · exact Or.inl (mono (Or.inl h))
      · exact Or.inl (mono (Or.inr h))
      · exact Or.inr (mono (Or.inl h))
    · intro c hc
      obtain ⟨_, x, rfl⟩ := mem_sep.1 hc
      refine (((hseg x).image Subtype.val).union (Set.countable_singleton x.1)).mono ?_
      intro z hz
      obtain ⟨_, hz', h⟩ := mem_sep.1 hz
      rcases h with h | h
      · exact Or.inl ⟨⟨z, hz'⟩, h, rfl⟩
      · exact Or.inr h
    · intro q hq
      exact ⟨seg ⟨q, mem_powerset.2 hq⟩, mem_sep.2 ⟨mem_powerset.2 sep_subset, _, rfl⟩,
        mem_sep.2 ⟨mem_powerset.2 hq, mem_powerset.2 hq, Or.inr rfl⟩⟩

/-- **`CH*` holds in a good universe iff CH holds.** -/
theorem sat_CHstar_iff (hU : Good U) (s : ℕ → ZFSet.{u}) : Sat U CHstar s ↔ CH :=
  (sat_chF_iff hU 0 s).trans (exists_iff_CH hU)

/-! ### The naming formula -/

lemma emptyU (hU : Good U) {x : ZFSet.{u}} (hx : U x) : (¬ ∃ z, U z ∧ z ∈ x) ↔ x = ∅ := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    refine ⟨fun hz => absurd ⟨z, hU.trans hx hz, hz⟩ h, fun hz => absurd hz (notMem_empty z)⟩
  · rintro rfl ⟨z, _, hz⟩
    exact notMem_empty z hz

lemma oneU (hU : Good U) {x : ZFSet.{u}} (hx : U x) :
    ((∃ y, U y ∧ y ∈ x) ∧ ∀ y, U y → y ∈ x → ¬ ∃ z, U z ∧ z ∈ y) ↔ x = {∅} := by
  constructor
  · rintro ⟨⟨y, _, hy⟩, h⟩
    apply ZFSet.ext
    intro z
    rw [mem_singleton]
    constructor
    · intro hz
      exact (emptyU hU (hU.trans hx hz)).1 (h z (hU.trans hx hz) hz)
    · rintro rfl
      have := (emptyU hU (hU.trans hx hy)).1 (h y (hU.trans hx hy) hy)
      exact this ▸ hy
  · rintro rfl
    refine ⟨⟨∅, hU.trans hx (mem_singleton.2 rfl), mem_singleton.2 rfl⟩, fun y _ hy => ?_⟩
    rw [mem_singleton] at hy
    subst hy
    rintro ⟨z, _, hz⟩
    exact notMem_empty z hz

/-- **The naming formula names 1 if CH holds and 0 otherwise.** -/
theorem sat_nameF_iff (hU : Good U) (s : ℕ → ZFSet.{u}) (hx : U (s 0)) :
    Sat U nameF s ↔ (CH ∧ s 0 = {∅}) ∨ (¬ CH ∧ s 0 = ∅) := by
  simp (disch := omega) only [nameF, emptyF, sat_or, sat_and, sat_not, sat_ex, sat_mem,
    sat_chF_iff hU, exists_iff_CH hU, sat_allIn U (show (0 : ℕ) ≠ 1 by omega),
    Function.update_of_ne, Function.update_self]
  rw [oneU hU hx, emptyU hU hx]

/-! ### Good universes -/

/-- The whole universe of `ZFSet`. -/
theorem good_univ : Good (fun _ : ZFSet.{u} => True) :=
  ⟨fun _ _ => trivial, fun _ => trivial, trivial⟩

lemma rank_ofNat (n : ℕ) : PSet.rank (PSet.ofNat.{u} n) = n := by
  induction n with
  | zero => exact PSet.rank_empty
  | succ n ih =>
    change PSet.rank (insert (PSet.ofNat n) (PSet.ofNat n)) = _
    rw [PSet.rank_insert, ih]
    simp [Order.succ_eq_add_one]

lemma rank_omega_le : ZFSet.rank ZFSet.omega.{u} ≤ Ordinal.omega0 := by
  rw [rank_le_iff]
  intro y hy
  obtain ⟨n, rfl⟩ := mem_omega_iff.1 hy
  rw [rank_mk, rank_ofNat]
  exact Ordinal.natCast_lt_omega0 n

/-- `V_λ` for a limit `λ > ω`. -/
theorem good_vonNeumann {o : Ordinal.{u}} (ho : Order.IsSuccLimit o)
    (hω : Ordinal.omega0 < o) : Good (fun a : ZFSet.{u} => a ∈ V_ o) where
  trans := fun hb hab => by
    rw [mem_vonNeumann] at hb ⊢
    exact (rank_lt_of_mem hab).trans hb
  powerset := fun ha => by
    rw [mem_vonNeumann] at ha ⊢
    rw [rank_powerset]
    exact ho.succ_lt ha
  omega := by
    rw [mem_vonNeumann]
    exact rank_omega_le.trans_lt hω

/-- **`CH*` over the whole `ZFSet` universe.** -/
theorem sat_CHstar_univ (s : ℕ → ZFSet.{u}) : Sat (fun _ => True) CHstar s ↔ CH :=
  sat_CHstar_iff good_univ s

/-- **`CH*` over `V_{ω+ω}`**, the universe of `ZERMELO-UNIVERSE-NAMING.md`. -/
theorem sat_CHstar_Vωω (s : ℕ → ZFSet.{u}) :
    Sat (fun a => a ∈ V_ (Ordinal.omega0 + Ordinal.omega0)) CHstar s ↔ CH := by
  refine sat_CHstar_iff (good_vonNeumann
    (Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0) ?_) s
  simpa only [add_zero] using (add_lt_add_iff_left Ordinal.omega0).2 Ordinal.omega0_pos

end RayoBoolos.CHStar

#print axioms RayoBoolos.CHStar.size_CHstar
#print axioms RayoBoolos.CHStar.size_nameF
#print axioms RayoBoolos.CHStar.sat_CHstar_iff
#print axioms RayoBoolos.CHStar.sat_nameF_iff
#print axioms RayoBoolos.CHStar.sat_CHstar_univ
#print axioms RayoBoolos.CHStar.sat_CHstar_Vωω
