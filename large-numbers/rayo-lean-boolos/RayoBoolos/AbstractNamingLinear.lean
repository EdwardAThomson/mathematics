/-
`RayoBoolos.AbstractNamingLinear`: the abstract naming theorem for languages
without built-in arithmetic.

`AbstractNaming.lean` asks that every `Σ₁` formula of arithmetic belong to the
class *at its own size*. That fails for pure `∈` (Rayo's language, naming over
`V_{ω+ω}`): there `+`, `·` and numerals have to be defined, which costs a
constant factor (independent check `reviews/ZERMELO-CH-PROOF-CHECK.md`, Z3).
The proof only needs much less, and this file asks only for that:

* every `Σ₁` formula of arithmetic is expressed by *some* formula of the class
  (no size bound; only a few fixed ones are used, so their sizes become a
  constant);
* **compact numerals**: a formula `num e j` saying `x_j = e`, of size at most
  `D·log₂ e + D₀ + j`;
* `∧`, `∨`, `∃` over numbers and `∀ y < x_j` cost at most `κ` extra symbols
  (`∀ y < x_j` also `j`);
* finitely many formulas of each size.

**Theorem** (`linear_naming_theorem`). For every such class there are `C, c`
(depending on the class) with

```
BB_Γ ℓ ≤ N_Γ (A·ℓ + C),        N_Γ n ≤ BB_Γ (2n + c),        A = max D 1.
```

This is the form of `ZERMELO-UNIVERSE-NAMING.md` Theorem 5. The slope `A` is
the numeral constant `D`, and nothing else: the cost of writing arithmetic in
the class goes into the additive constants only. So the Zermelo constant `A`
is the `D` of compact numerals in pure `∈`. `PureSetNumerals.lean` gives
numerals in pure `∈` over `V_{ω+ω}` with `D ≤ 343` in the project's symbol
count (variables not charged; with the `+ j` charge used here, the chain
variables would have to alternate between two names to stay linear).

The instance for the Zermelo levels is `ZLevel` in `ZermeloNaming.lean`
(`zermelo_slope`: `A = 343` at levels `Σ_n`, `n ≥ 2`; `367` at `Σ₁`).
-/

module

public import RayoBoolos.AbstractNaming

@[expose] public section

namespace RayoBoolos.Abstract

open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open Nat.Partrec (Code)

/-- A class of formulas over number variables that can express `Σ₁`
arithmetic (at some size) and has compact numerals. -/
structure NamingClass where
  Form : Type
  size : Form → ℕ
  Sat : Form → (ℕ → ℕ) → Prop
  finite_size : ∀ n, {φ : Form | size φ ≤ n}.Finite
  /-- Connective overhead. -/
  κ : ℕ
  /-- Every `Σ₁` formula of arithmetic, read on the variables `ρ`, at some size. -/
  sigma1 : ∀ {k : ℕ} (ψ : ArithmeticSemisentence k), Hierarchy 𝚺 1 ψ → (Fin k → ℕ) → Form
  sat_sigma1 : ∀ {k : ℕ} (ψ : ArithmeticSemisentence k) (hψ : Hierarchy 𝚺 1 ψ) (ρ : Fin k → ℕ)
    (v : ℕ → ℕ), Sat (sigma1 ψ hψ ρ) v ↔ ψ.Evalb (M := ℕ) (fun i => v (ρ i))
  /-- Numeral constants. -/
  D : ℕ
  D₀ : ℕ
  /-- `num e j`: `x_j = e`. -/
  num : ℕ → ℕ → Form
  sat_num : ∀ e j v, Sat (num e j) v ↔ v j = e
  size_num : ∀ e j, size (num e j) ≤ D * Nat.log2 e + D₀ + j
  and : Form → Form → Form
  size_and : ∀ φ ψ, size (and φ ψ) ≤ size φ + size ψ + κ
  sat_and : ∀ φ ψ v, Sat (and φ ψ) v ↔ Sat φ v ∧ Sat ψ v
  or : Form → Form → Form
  size_or : ∀ φ ψ, size (or φ ψ) ≤ size φ + size ψ + κ
  sat_or : ∀ φ ψ v, Sat (or φ ψ) v ↔ Sat φ v ∨ Sat ψ v
  ex : Form → Form
  size_ex : ∀ φ, size (ex φ) ≤ size φ + κ
  sat_ex : ∀ φ v, Sat (ex φ) v ↔ ∃ y, Sat φ (scons y v)
  ball : ℕ → Form → Form
  size_ball : ∀ j φ, size (ball j φ) ≤ size φ + j + κ
  sat_ball : ∀ j φ v, Sat (ball j φ) v ↔ ∀ y < v j, Sat φ (scons y v)

namespace NamingClass

variable (Γ : NamingClass)

def Names (φ : Γ.Form) (m : ℕ) : Prop := ∀ v, Γ.Sat φ v ↔ v 0 = m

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

def namedSet (n : ℕ) : Set ℕ := {m | ∃ φ : Γ.Form, Γ.size φ ≤ n ∧ Γ.Names φ m}

theorem namedSet_finite (n : ℕ) : (Γ.namedSet n).Finite := by
  have hcover : Γ.namedSet n ⊆ ⋃ φ ∈ {φ : Γ.Form | Γ.size φ ≤ n}, {m | Γ.Names φ m} := by
    rintro m ⟨φ, hφ, hm⟩
    exact Set.mem_biUnion hφ hm
  refine Set.Finite.subset (Set.Finite.biUnion (Γ.finite_size n) fun φ _ => ?_) hcover
  exact Set.Subsingleton.finite fun a ha b hb => Names.unique ha hb

/-- Truth naming `N_Γ`. -/
noncomputable def NΓ (n : ℕ) : ℕ := (Γ.namedSet_finite n).toFinset.sup id

def bbSet (ℓ : ℕ) : Set ℕ :=
  {t | ∃ (θp θm : Γ.Form) (e : ℕ) (Y : Set ℕ),
    Γ.size θp + Γ.size θm + Nat.log2 e ≤ ℓ ∧ Γ.Describes θp θm Y ∧ Runs Y (prog e) t}

theorem bbSet_finite (ℓ : ℕ) : (Γ.bbSet ℓ).Finite := by
  let S := {φ : Γ.Form | Γ.size φ ≤ ℓ}
  have hcover : Γ.bbSet ℓ ⊆ ⋃ θp ∈ S, ⋃ θm ∈ S, ⋃ e ∈ Set.Iio (2 ^ (ℓ + 1)),
      {t | ∃ Y, Γ.Describes θp θm Y ∧ Runs Y (prog e) t} := by
    rintro t ⟨θp, θm, e, Y, hs, hd, hr⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_Iio, exists_prop, S]
    exact ⟨θp, by omega, θm, by omega, e,
      AdmissibleClass.lt_two_pow_of_log2_le (by omega), Y, hd, hr⟩
  refine Set.Finite.subset ?_ hcover
  refine Set.Finite.biUnion (Γ.finite_size ℓ) fun θp _ => ?_
  refine Set.Finite.biUnion (Γ.finite_size ℓ) fun θm _ => ?_
  refine Set.Finite.biUnion (Set.finite_Iio _) fun e _ => ?_
  refine Set.Subsingleton.finite ?_
  rintro a ⟨Y, hY, ha⟩ b ⟨Z, hZ, hb⟩
  rw [Describes.unique hY hZ] at ha
  exact Runs.unique ha hb

/-- Busy Beaver over the `Γ`-describable oracles, `BB_Γ`. -/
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

variable (Γ)

/-! ### First inequality -/

/-- The fixed test formulas, as the class expresses them. -/
noncomputable def haltG : Γ.Form := Γ.sigma1 haltF (testForm_sigma1 _) ![3, 2, 4, 1, 0]
noncomputable def stepG (a : Bool) : Γ.Form :=
  Γ.sigma1 (stepF a) (testForm_sigma1 _) ![5, 4, 2, 1, 0]

noncomputable def queryOK (θp θm : Γ.Form) : Γ.Form :=
  Γ.or (Γ.and (Γ.stepG true) θp) (Γ.and (Γ.stepG false) θm)

/-- The oracle-run formula, with the numeral `num e 3` for `z = e`. -/
noncomputable def runForm (θp θm : Γ.Form) (e : ℕ) : Γ.Form :=
  Γ.ex <| Γ.ex <| Γ.ex <| Γ.ex <|
    Γ.and (Γ.and (Γ.num e 3) Γ.haltG) (Γ.ball 1 (Γ.ex (Γ.queryOK θp θm)))

/-- The additive constant of the first inequality. -/
noncomputable def C₁ : ℕ :=
  Γ.size Γ.haltG + Γ.size (Γ.stepG true) + Γ.size (Γ.stepG false) + Γ.D₀ + 12 * Γ.κ + 4

lemma size_runForm (θp θm : Γ.Form) (e : ℕ) :
    Γ.size (Γ.runForm θp θm e) ≤ Γ.size θp + Γ.size θm + Γ.D * Nat.log2 e + Γ.C₁ := by
  have hq : Γ.size (Γ.queryOK θp θm) ≤ Γ.size θp + Γ.size θm + Γ.size (Γ.stepG true) +
      Γ.size (Γ.stepG false) + 3 * Γ.κ := by
    have q := Γ.size_or (Γ.and (Γ.stepG true) θp) (Γ.and (Γ.stepG false) θm)
    have q1 := Γ.size_and (Γ.stepG true) θp
    have q2 := Γ.size_and (Γ.stepG false) θm
    unfold queryOK
    omega
  have a1 := Γ.size_num e 3
  have b1 := Γ.size_ex (Γ.queryOK θp θm)
  have b2 := Γ.size_ball 1 (Γ.ex (Γ.queryOK θp θm))
  have c1 := Γ.size_and (Γ.num e 3) Γ.haltG
  have c2 := Γ.size_and (Γ.and (Γ.num e 3) Γ.haltG) (Γ.ball 1 (Γ.ex (Γ.queryOK θp θm)))
  have d1 := Γ.size_ex (Γ.and (Γ.and (Γ.num e 3) Γ.haltG) (Γ.ball 1 (Γ.ex (Γ.queryOK θp θm))))
  have d2 := Γ.size_ex (Γ.ex
    (Γ.and (Γ.and (Γ.num e 3) Γ.haltG) (Γ.ball 1 (Γ.ex (Γ.queryOK θp θm)))))
  have d3 := Γ.size_ex (Γ.ex (Γ.ex
    (Γ.and (Γ.and (Γ.num e 3) Γ.haltG) (Γ.ball 1 (Γ.ex (Γ.queryOK θp θm))))))
  have d4 := Γ.size_ex (Γ.ex (Γ.ex (Γ.ex
    (Γ.and (Γ.and (Γ.num e 3) Γ.haltG) (Γ.ball 1 (Γ.ex (Γ.queryOK θp θm)))))))
  rw [runForm, C₁]
  omega

theorem sat_runForm {θp θm : Γ.Form} {Y : Set ℕ} (hd : Γ.Describes θp θm Y) (e : ℕ)
    (v : ℕ → ℕ) : Γ.Sat (Γ.runForm θp θm e) v ↔ Runs Y (prog e) (v 0) := by
  have hθp : ∀ u : ℕ → ℕ, Γ.Sat θp u ↔ u 0 ∈ Y := fun u => (hd u).1
  have hθm : ∀ u : ℕ → ℕ, Γ.Sat θm u ↔ u 0 ∉ Y := fun u => (hd u).2
  rw [← runs_iff]
  simp only [runForm, queryOK, haltG, stepG, Γ.sat_ex, Γ.sat_and, Γ.sat_or, Γ.sat_ball,
    Γ.sat_sigma1, Γ.sat_num, hθp, hθm, haltF_spec, stepF_spec]
  simp [and_assoc]

/-- The slope of the first inequality: the numeral constant. -/
def A (Γ : NamingClass) : ℕ := max Γ.D 1

theorem BBΓ_le_NΓ (ℓ : ℕ) : Γ.BBΓ ℓ ≤ Γ.NΓ (Γ.A * ℓ + Γ.C₁) := by
  apply BBΓ_le
  rintro t ⟨θp, θm, e, Y, hs, hd, hr⟩
  refine le_NΓ (φ := Γ.runForm θp θm e) ?_ fun v => ?_
  · have h1 := Γ.size_runForm θp θm e
    have hA1 : 1 ≤ Γ.A := le_max_right _ _
    have hAD : Γ.D ≤ Γ.A := le_max_left _ _
    have h2 : Γ.size θp + Γ.size θm + Γ.D * Nat.log2 e ≤ Γ.A * ℓ := by
      calc Γ.size θp + Γ.size θm + Γ.D * Nat.log2 e
          ≤ Γ.A * Γ.size θp + Γ.A * Γ.size θm + Γ.A * Nat.log2 e := by
            gcongr
            · exact Nat.le_mul_of_pos_left _ hA1
            · exact Nat.le_mul_of_pos_left _ hA1
        _ = Γ.A * (Γ.size θp + Γ.size θm + Nat.log2 e) := by ring
        _ ≤ Γ.A * ℓ := Nat.mul_le_mul_left _ hs
    omega
  · rw [Γ.sat_runForm hd]
    exact ⟨fun h => Runs.unique h hr, fun h => h ▸ hr⟩

/-! ### Second inequality -/

noncomputable def compForm (φ : Γ.Form) : Γ.Form :=
  Γ.ex (Γ.and (Γ.sigma1 neqF neqF_sigma1 ![0, 1]) φ)

noncomputable def c₂ : ℕ := Γ.size (Γ.sigma1 neqF neqF_sigma1 ![0, 1]) + 2 * Γ.κ + Nat.log2 e₀

theorem NΓ_le_BBΓ (n : ℕ) : Γ.NΓ n ≤ Γ.BBΓ (2 * n + Γ.c₂) := by
  apply NΓ_le
  rintro m ⟨φ, hs, hm⟩
  apply le_BBΓ
  refine ⟨φ, Γ.compForm φ, e₀, {m}, ?_, fun v => ⟨?_, ?_⟩, runs_search m⟩
  · have h1 := Γ.size_ex (Γ.and (Γ.sigma1 neqF neqF_sigma1 ![0, 1]) φ)
    have h2 := Γ.size_and (Γ.sigma1 neqF neqF_sigma1 ![0, 1]) φ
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

end NamingClass

/-- **The abstract naming theorem without built-in arithmetic.** For every
class that expresses `Σ₁` arithmetic at some size and has numerals of size
`D·log₂ e + O(1)`, naming and Busy Beaver over the describable oracles bound
each other with slope `A = max D 1` and slope `2`. -/
theorem linear_naming_theorem (Γ : NamingClass) :
    ∃ C c : ℕ, ∀ ℓ n : ℕ,
      Γ.BBΓ ℓ ≤ Γ.NΓ (max Γ.D 1 * ℓ + C) ∧ Γ.NΓ n ≤ Γ.BBΓ (2 * n + c) :=
  ⟨Γ.C₁, Γ.c₂, fun ℓ n => ⟨Γ.BBΓ_le_NΓ ℓ, Γ.NΓ_le_BBΓ n⟩⟩

/-! ### Every admissible class is a naming class with `D = 6` -/

/-- An `AdmissibleClass` (built-in arithmetic) is a `NamingClass` with
numerals `x_j = bin(e)` of size `6·log₂ e + 5 + j`. -/
noncomputable def AdmissibleClass.toNamingClass (Γ : AdmissibleClass) : NamingClass where
  Form := Γ.Form
  size := Γ.size
  Sat := Γ.Sat
  finite_size := Γ.finite_size
  κ := 5
  sigma1 := Γ.sigma1
  sat_sigma1 := Γ.sat_sigma1
  D := 6
  D₀ := 5
  num := fun e j => Γ.sigma1 (binEq e) (binEq_sigma1 e) ![j]
  sat_num := fun e j v => by rw [Γ.sat_sigma1, binEq_spec]; rfl
  size_num := fun e j => by
    have h1 := Γ.size_sigma1 (binEq e) (binEq_sigma1 e) ![j]
    have h2 := fSize_binEq e
    simp at h1
    omega
  and := Γ.and
  size_and := fun φ ψ => by have := Γ.size_and φ ψ; omega
  sat_and := Γ.sat_and
  or := Γ.or
  size_or := fun φ ψ => by have := Γ.size_or φ ψ; omega
  sat_or := Γ.sat_or
  ex := Γ.ex
  size_ex := fun φ => by have := Γ.size_ex φ; omega
  sat_ex := Γ.sat_ex
  ball := Γ.ball
  size_ball := Γ.size_ball
  sat_ball := Γ.sat_ball

end RayoBoolos.Abstract

#print axioms RayoBoolos.Abstract.linear_naming_theorem
#print axioms RayoBoolos.Abstract.AdmissibleClass.toNamingClass
