/-
`RayoBoolos.ZermeloNaming`: the `Σ_n` levels of naming over `V_{ω+ω}` are
`NamingClass`es, so `linear_naming_theorem` applies to them with slope
`A = D`, and `D = 343` (`D = 367` at level 1).

This is `ZERMELO-UNIVERSE-NAMING.md` Theorem 5 with the constant `A`
computed: for every `n ≥ 2`,

```
BB_{Σ_n}(ℓ) ≤ Z_n(343·ℓ + C),        Z_n(m) ≤ BB_{Σ_n}(2m + c),
```

and at `n = 1` the same with `367` in place of `343` (`zermelo_slope`,
`zermelo_slope_one`).

**The classes (`Bdd`, `Lev`).** Pure `∈, =` formulas with de Bruijn indices
(`BF`), read as in §5a of the note:

* `Σ_0 = Π_0` (`Bdd`): atoms closed under `¬`, `∧` and the bounded quantifiers
  `∀y ∈ x`, `∃y ∈ x`, `∀y ⊆ x`, `∃y ⊆ x` (Takahashi's `Δ₀^P`);
* `Σ_{n+1}`, `Π_{n+1}` (`Lev true (n+1)`, `Lev false (n+1)`): contain `Σ_n`
  and `Π_n`, are each other's negations, are closed under `∧` (so under `∨`),
  `Σ_{n+1}` under `∃y` and under quantifiers bounded by a natural number,
  written `Nat(x) ∧ ∀y ∈ x`, and `Π_{n+1}` under `∀y`.

**The naming class (`ZLevel n`, the level `Σ_{n+1}`).** Formulas: `Σ_{n+1}`
formulas. Number variables are read as von Neumann naturals; a number
quantifier `∃y` is `∃y (Nat(y) ∧ …)`, and `∀y < x_j` is
`Nat(x_j) ∧ ∀y ∈ x_j …`. Truth is in `V_{ω+ω}` (Mathlib's
`V_ (ω + ω)`). Size is the symbol count of `ch-naming/ch_formula.py` plus the
variable alphabet (`ZermeloNumerals.lean`). `Σ₁` arithmetic is expressed by
`trF` (`ZermeloArith.lean`), the numerals are `numB` (`D = 343`, `Σ₂`) at
levels `≥ 2` and the bounded `numΔ` (`D = 367`, `Σ₁`) at level 1.

`absolute_name`: a name in `ZLevel n` with a `Nat(x₀)` conjunct names the
same number as a set, absolutely, over `V_{ω+ω}`.
-/

module

public import RayoBoolos.ZermeloArith
public import RayoBoolos.AbstractNamingLinear

@[expose] public section

namespace RayoBoolos.PureSet

open ZFSet BF
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

/-! ### The hierarchy -/

/-- `x_0 ⊆ x_{i+1}` inside one binder: `∀z ∈ x_0 (z ∈ x_{i+1})`. -/
def subF (i : ℕ) : BF := bAll 0 (mem 0 (i + 2))

/-- Bounded formulas (`Δ₀^P`): bounds `∈` and `⊆`. -/
inductive Bdd : BF → Prop
  | mem (i j : ℕ) : Bdd (mem i j)
  | eq (i j : ℕ) : Bdd (eq i j)
  | not {φ} : Bdd φ → Bdd (not φ)
  | and {φ ψ} : Bdd φ → Bdd ψ → Bdd (and φ ψ)
  | bAll {φ} (i : ℕ) : Bdd φ → Bdd (bAll i φ)
  | bEx {φ} (i : ℕ) : Bdd φ → Bdd (bEx i φ)
  | sAll {φ} (i : ℕ) : Bdd φ → Bdd (all (imp (subF i) φ))
  | sEx {φ} (i : ℕ) : Bdd φ → Bdd (ex (and (subF i) φ))

/-- The levels: `Lev true n` is `Σ_n`, `Lev false n` is `Π_n`. -/
inductive Lev : Bool → ℕ → BF → Prop
  | bdd {b n φ} : Bdd φ → Lev b n φ
  | up {b n φ} : Lev b n φ → Lev b (n + 1) φ
  | swap {b n φ} : Lev b n φ → Lev (!b) (n + 1) φ
  | neg {b n φ} : Lev b n φ → Lev (!b) n (not φ)
  | and {b n φ ψ} : Lev b n φ → Lev b n ψ → Lev b n (and φ ψ)
  | ex {n φ} : Lev true (n + 1) φ → Lev true (n + 1) (ex φ)
  | all {n φ} : Lev false (n + 1) φ → Lev false (n + 1) (all φ)
  /-- A quantifier bounded by a natural number. -/
  | nball {n φ} (i : ℕ) : Lev true (n + 1) φ → Lev true (n + 1) (and (natF i) (bAll i φ))

namespace Bdd

lemma or {φ ψ : BF} (h1 : Bdd φ) (h2 : Bdd ψ) : Bdd (BF.or φ ψ) :=
  .not (.and (.not h1) (.not h2))

lemma imp {φ ψ : BF} (h1 : Bdd φ) (h2 : Bdd ψ) : Bdd (BF.imp φ ψ) :=
  .not (.and h1 (.not h2))

end Bdd

namespace Lev

lemma not' {b : Bool} {n : ℕ} {φ : BF} (h : Lev (!b) n φ) : Lev b n (BF.not φ) := by
  simpa using h.neg

lemma or {b : Bool} {n : ℕ} {φ ψ : BF} (h1 : Lev b n φ) (h2 : Lev b n ψ) :
    Lev b n (BF.or φ ψ) :=
  not' (.and h1.neg h2.neg)

lemma mono {b : Bool} {n m : ℕ} {φ : BF} (h : Lev b n φ) (hnm : n ≤ m) : Lev b m φ := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.up

/-- `Σ_n ∪ Π_n ⊆ Σ_{n+1}`. -/
lemma of_pi {n : ℕ} {φ : BF} (h : Lev false n φ) : Lev true (n + 1) φ := by
  simpa using h.swap

lemma imp_sigma {n : ℕ} {φ ψ : BF} (h1 : Bdd φ) (h2 : Lev false n ψ) :
    Lev false n (BF.imp φ ψ) :=
  not' (.and (.bdd h1) (not' (by simpa using h2)))

/-- `∀y ∈ x φ` for `φ ∈ Π_{n+1}` is `Π_{n+1}`. -/
lemma bAll_pi {n : ℕ} {φ : BF} (i : ℕ) (h : Lev false (n + 1) φ) :
    Lev false (n + 1) (BF.bAll i φ) :=
  .all (imp_sigma (.mem _ _) h)

/-- `∃y ∈ x φ` for `φ ∈ Σ_{n+1}` is `Σ_{n+1}`. -/
lemma bEx_sigma {n : ℕ} {φ : BF} (i : ℕ) (h : Lev true (n + 1) φ) :
    Lev true (n + 1) (BF.bEx i φ) :=
  .ex (.and (.bdd (.mem _ _)) h)

end Lev

/-! ### Membership of the building blocks -/

lemma bdd_natF (i : ℕ) : Bdd (natF i) := by
  unfold natF transF zsF
  exact .and (.and (.bAll _ (.bAll _ (.mem _ _)))
    (.or (.not (.bEx _ (.eq _ _)))
      (.bEx _ (.and (.bAll _ (.or (.mem _ _) (.eq _ _))) (.bAll _ (.mem _ _))))))
    (.bAll _ (.and (.bAll _ (.bAll _ (.mem _ _)))
      (.or (.not (.bEx _ (.eq _ _)))
        (.bEx _ (.and (.bAll _ (.or (.mem _ _) (.eq _ _))) (.bAll _ (.mem _ _)))))))

lemma bdd_singF (s u : ℕ) : Bdd (singF s u) := .and (.mem _ _) (.bAll _ (.eq _ _))

lemma bdd_doubF (d u w : ℕ) : Bdd (doubF d u w) :=
  .and (.and (.mem _ _) (.mem _ _)) (.bAll _ (.or (.eq _ _) (.eq _ _)))

lemma bdd_opF (p u w : ℕ) : Bdd (opF p u w) :=
  .and (.and (.bEx _ (bdd_singF _ _)) (.bEx _ (bdd_doubF _ _ _)))
    (.bAll _ (.or (bdd_singF _ _) (bdd_doubF _ _ _)))

lemma bdd_bijF (F X Y : ℕ) : Bdd (bijF F X Y) :=
  .and (.and (.and (.bAll _ (.bEx _ (.bEx _ (bdd_opF _ _ _))))
    (.bAll _ (.bEx _ (.bEx _ (bdd_opF _ _ _)))))
    (.bAll _ (.bEx _ (.bEx _ (bdd_opF _ _ _)))))
    (.bAll _ (.bAll _ (.bAll _ (.bAll _ (.bAll _ (.bAll _
      (.imp (.and (.and (bdd_opF _ _ _) (bdd_opF _ _ _)) (.or (.eq _ _) (.eq _ _)))
        (.eq _ _))))))))

lemma bdd_diffF (D c a : ℕ) : Bdd (diffF D c a) :=
  .and (.bAll _ (.and (.mem _ _) (.not (.mem _ _))))
    (.bAll _ (.imp (.not (.mem _ _)) (.mem _ _)))

lemma bdd_prodF (P a b : ℕ) : Bdd (prodF P a b) :=
  .and (.bAll _ (.bEx _ (.bEx _ (bdd_opF _ _ _))))
    (.bAll _ (.bAll _ (.bEx _ (bdd_opF _ _ _))))

lemma lev_eqCardF (X Y : ℕ) : Lev true 1 (eqCardF X Y) := .ex (.bdd (bdd_bijF _ _ _))

lemma lev_addF (a b c : ℕ) : Lev true 1 (addF a b c) :=
  .and (.bdd (.bAll _ (.mem _ _))) (.ex (.and (.bdd (bdd_diffF _ _ _)) (lev_eqCardF _ _)))

lemma lev_mulF (a b c : ℕ) : Lev true 1 (mulF a b c) :=
  .ex (.and (.bdd (bdd_prodF _ _ _)) (lev_eqCardF _ _))

lemma bdd_zeroΔ (j : ℕ) : Bdd (zeroΔ j) := .not (.bEx _ (.eq _ _))

lemma bdd_oneΔ (j : ℕ) : Bdd (oneΔ j) := .and (.bEx _ (.eq _ _)) (.not (.bEx _ (.bEx _ (.eq _ _))))

lemma bdd_highB (b : Bool) (y x v : ℕ) : Bdd (highB b y x v) := by
  cases b
  · exact .and (.mem _ _) (.not (.mem _ _))
  · exact .and (.and (.mem _ _) (.not (.mem _ _))) (.not (.eq _ _))

lemma bdd_dblΔ_body (b : Bool) (y x : ℕ) :
    Bdd (all (imp (mem 0 (x + 2))
      (if b then or (eq 0 (y + 2)) (ex (and (mem 0 2) (mem 1 0)))
       else ex (and (mem 0 2) (mem 1 0))))) := by
  have h : Bdd (ex (and (mem 0 2) (mem 1 0))) := Bdd.bEx 1 (.mem _ _)
  apply Bdd.bAll (x + 1)
  cases b
  · exact h
  · exact .or (.eq _ _) h

lemma lev_dblΔ (b : Bool) (y x : ℕ) : Lev true 1 (dblΔ b y x) := by
  unfold dblΔ
  refine .ex (.bdd (.and (.and (bdd_dblΔ_body b y x) ?_) ?_))
  · exact .bAll _ (.bAll _ (.bAll _ (.imp (.mem _ _) (.eq _ _))))
  · exact .bAll _ (.and (.and (.bEx _ (.mem _ _)) (.bEx _ (bdd_highB _ _ _ _)))
      (.bAll _ (.bAll _ (.and (.imp (.and (.mem _ _) (.mem _ _)) (.eq _ _))
        (.imp (.and (bdd_highB _ _ _ _) (bdd_highB _ _ _ _)) (.eq _ _))))))

lemma lev_dblB (b : Bool) (y x : ℕ) : Lev true 2 (dblB b y x) := by
  unfold dblB
  have hP2 : Lev false 1 (all (all (all (imp (and (and (mem 2 3) (mem 1 3))
      (and (mem 0 2) (mem 0 1))) (eq 2 1))))) :=
    .all (.all (.all (.bdd (.imp (.and (.and (.mem _ _) (.mem _ _)) (.and (.mem _ _)
      (.mem _ _))) (.eq _ _)))))
  have hR : Lev false 1 (all (all (imp (and (mem 1 2) (mem 0 2))
      (and (imp (and (lowB (y + 4) 1) (lowB (y + 4) 0)) (eq 1 0))
        (imp (and (highB b (y + 4) (x + 4) 1) (highB b (y + 4) (x + 4) 0)) (eq 1 0)))))) :=
    .all (.all (.bdd (.imp (.and (.mem _ _) (.mem _ _))
      (.and (.imp (.and (.mem _ _) (.mem _ _)) (.eq _ _))
        (.imp (.and (bdd_highB _ _ _ _) (bdd_highB _ _ _ _)) (.eq _ _))))))
  exact .ex (Lev.of_pi (.and (.and (.bdd (bdd_dblΔ_body b y x)) hP2)
    (Lev.bAll_pi (n := 0) 0 (.and (.bdd (.and (.bEx 0 (.mem _ _))
      (.bEx 0 (bdd_highB _ _ _ _)))) hR))))

lemma lev_chain {dbl : Bool → ℕ → ℕ → BF} {zero one : ℕ → BF} {n : ℕ}
    (hdbl : ∀ b y x, Lev true (n + 1) (dbl b y x)) (hz : ∀ j, Lev true (n + 1) (zero j))
    (ho : ∀ j, Lev true (n + 1) (one j)) (e j : ℕ) : Lev true (n + 1) (chain dbl zero one e j) := by
  induction e using Nat.strong_induction_on generalizing j with
  | _ e ih =>
    match e, ih with
    | 0, _ => rw [chain]; exact hz j
    | 1, _ => rw [chain]; exact ho j
    | e + 2, ih =>
      rw [chain]
      exact .ex (.and (.bdd (.mem _ _)) (.and (ih _ (by omega) 0) (hdbl _ _ _)))

lemma lev_numΔ (e j : ℕ) : Lev true 1 (numΔ e j) :=
  lev_chain lev_dblΔ (fun _ => .bdd (bdd_zeroΔ _)) (fun _ => .bdd (bdd_oneΔ _)) e j

lemma lev_numB (e j : ℕ) : Lev true 2 (numB e j) :=
  lev_chain lev_dblB (fun _ => Lev.of_pi (.all (.bdd (.not (.mem _ _)))))
    (fun _ => .and (Lev.up (.ex (.bdd (.mem _ _))))
      (Lev.of_pi (.all (.all (.bdd (.not (.and (.mem _ _) (.mem _ _)))))))) e j

/-! ### `Σ₁` arithmetic lands in `Σ₁` -/

lemma lev_valF {n : ℕ} (t : Semiterm ℒₒᵣ Empty n) (env : Fin n → ℕ) (z : ℕ) :
    Lev true 1 (valF t env z) := by
  induction t generalizing z env with
  | bvar x => exact .bdd (.eq _ _)
  | fvar x => exact x.elim
  | func f v ih =>
    cases f with
    | zero => exact .bdd (bdd_zeroΔ _)
    | one => exact .bdd (bdd_oneΔ _)
    | add => exact .ex (.ex (.and (.and (.bdd (.and (bdd_natF _) (bdd_natF _)))
        (.and (ih 0 _ _) (ih 1 _ _))) (lev_addF _ _ _)))
    | mul => exact .ex (.ex (.and (.and (.bdd (.and (bdd_natF _) (bdd_natF _)))
        (.and (ih 0 _ _) (ih 1 _ _))) (lev_mulF _ _ _)))

lemma lev_twoF {n : ℕ} (t₁ t₂ : Semiterm ℒₒᵣ Empty n) (env : Fin n → ℕ) {R : BF} (hR : Bdd R) :
    Lev true 1 (twoF t₁ t₂ env R) :=
  .ex (.ex (.and (.and (.bdd (.and (bdd_natF _) (bdd_natF _)))
    (.and (lev_valF _ _ _) (lev_valF _ _ _))) (.bdd hR)))

/-- **`Σ₁` (and `Δ₀`) arithmetic translates into `Σ₁`.** -/
theorem lev_trF {Γ : Polarity} {s n : ℕ} {φ : ArithmeticSemisentence n}
    (h : Hierarchy Γ s φ) : (s = 0 ∨ (Γ = 𝚺 ∧ s = 1)) → ∀ env, Lev true 1 (trF φ env) := by
  induction h with
  | verum => intro _ _; exact .bdd (.eq _ _)
  | falsum => intro _ _; exact .bdd (.not (.eq _ _))
  | rel _ _ r v =>
    intro _ env
    cases r with
    | eq => exact lev_twoF _ _ _ (.eq _ _)
    | lt => exact lev_twoF _ _ _ (.mem _ _)
  | nrel _ _ r v =>
    intro _ env
    cases r with
    | eq => exact lev_twoF _ _ _ (.not (.eq _ _))
    | lt => exact lev_twoF _ _ _ (.not (.mem _ _))
  | and _ _ ih1 ih2 => intro hs env; exact .and (ih1 hs env) (ih2 hs env)
  | or _ _ ih1 ih2 => intro hs env; exact .or (ih1 hs env) (ih2 hs env)
  | @ball Γ s n φ t ht _ ih =>
    intro hs env
    rw [show (∀¹[“x. x < !!t”] φ) = Semiformula.all ((“x. x < !!t”) 🡒 φ) from rfl,
      trF_ball_def, dif_pos ⟨t, φ, ht, rfl⟩]
    have hin : Lev true 1 (trF ((“x. x < !!t”) 🡒 φ) (consE env 2)) :=
      show Lev true 1 (BF.or (twoF #0 t (consE env 2) (BF.not (BF.mem 1 0)))
        (trF φ (consE env 2))) from .or (lev_twoF _ _ _ (.not (.mem _ _))) (ih hs _)
    exact .ex (.and (lev_valF _ _ _) (.nball 0 hin))
  | @bexs Γ s n φ t ht _ ih =>
    intro hs env
    have hin : Lev true 1 (trF ((“x. x < !!t”) ⋏ φ) (consE env 1)) :=
      show Lev true 1 (BF.and (twoF #0 t (consE env 1) (BF.mem 1 0))
        (trF φ (consE env 1))) from .and (lev_twoF _ _ _ (.mem _ _)) (ih hs _)
    exact .ex (.and (.bdd (bdd_natF _)) hin)
  | exs _ ih =>
    intro hs env
    rcases hs with h | ⟨-, h⟩
    · omega
    · exact .ex (.and (.bdd (bdd_natF _)) (ih (Or.inr ⟨rfl, h⟩) _))
  | all _ _ =>
    intro hs; rcases hs with h | ⟨h, -⟩
    · omega
    · cases h
  | @sigma s' n' φ' _ ih =>
    intro hs env
    rcases hs with h | ⟨-, h⟩
    · omega
    · have h0 : s' = 0 := by omega
      subst h0
      exact .ex (.and (.bdd (bdd_natF _)) (ih (Or.inl rfl) _))
  | pi _ _ =>
    intro hs; rcases hs with h | ⟨h, -⟩
    · omega
    · cases h
  | dummy_sigma _ _ => intro hs; omega
  | dummy_pi _ _ => intro hs; omega

/-! ### The naming classes -/

/-- `V_{ω+ω}`. -/
abbrev Vωω : ZFSet.{0} → Prop := fun a => a ∈ V_ (Ordinal.omega0 + Ordinal.omega0)

lemma goodV : Good Vωω := good_Vωω

lemma zcons_vn (y : ℕ) (v : ℕ → ℕ) :
    zcons (vn y) (fun i => vn (v i)) = fun i => vn (Abstract.scons y v i) := by
  funext i; cases i <;> rfl

/-- The `Σ_{n+1}` level over `V_{ω+ω}` as a `NamingClass`, given numerals. -/
noncomputable def zClass (n : ℕ) (num : ℕ → ℕ → BF) (D D₀ : ℕ)
    (lev_num : ∀ e j, Lev true (n + 1) (num e j))
    (sat_num : ∀ e j (s : ℕ → ZFSet.{0}) k, s j = vn k → (Sat Vωω (num e j) s ↔ k = e))
    (size_num : ∀ e j, size (num e j) ≤ D * Nat.log2 e + D₀ + j) : Abstract.NamingClass where
  Form := {φ : BF // Lev true (n + 1) φ}
  size φ := BF.size φ.1
  Sat φ v := BF.Sat Vωω φ.1 (fun i => vn (v i))
  finite_size m := (BF.finite_size m).preimage Subtype.val_injective.injOn
  κ := 360
  sigma1 ψ hψ ρ := ⟨trF ψ ρ, (lev_trF hψ (Or.inr ⟨rfl, rfl⟩) ρ).mono (by omega)⟩
  sat_sigma1 ψ hψ ρ v := sat_trF goodV ψ ρ _ (fun i => v (ρ i)) (fun _ => rfl)
  D := D
  D₀ := D₀
  num e j := ⟨num e j, lev_num e j⟩
  sat_num e j v := sat_num e j _ (v j) rfl
  size_num e j := size_num e j
  and φ ψ := ⟨BF.and φ.1 ψ.1, .and φ.2 ψ.2⟩
  size_and φ ψ := by
    simp only [BF.size, sym, maxIdx]
    omega
  sat_and φ ψ v := Iff.rfl
  or φ ψ := ⟨BF.or φ.1 ψ.1, .or φ.2 ψ.2⟩
  size_or φ ψ := by
    simp only [BF.size, sym_or, maxIdx_or]
    omega
  sat_or φ ψ v := sat_or _ _ _
  ex φ := ⟨BF.ex (BF.and (natF 0) φ.1), .ex (.and (.bdd (bdd_natF 0)) φ.2)⟩
  size_ex φ := by
    have h1 := sym_natF 0
    have h2 := maxIdx_natF 0
    simp only [BF.size, sym, maxIdx]
    omega
  sat_ex φ v := by
    simp only [sat_ex, sat_and]
    constructor
    · rintro ⟨a, ha, hn, h⟩
      obtain ⟨y, rfl⟩ := (sat_natF goodV 0 _ (by simpa [Vωω] using ha)).mp hn
      exact ⟨y, by rwa [zcons_vn] at h⟩
    · rintro ⟨y, h⟩
      refine ⟨vn y, goodV.toClosed.vn y,
        (sat_natF goodV 0 _ (by simpa using goodV.toClosed.vn y)).mpr ⟨y, rfl⟩, ?_⟩
      rwa [zcons_vn]
  ball j φ := ⟨BF.and (natF j) (BF.bAll j φ.1), .nball j φ.2⟩
  size_ball j φ := by
    have h1 := sym_natF j
    have h2 := maxIdx_natF j
    simp only [BF.size, sym, maxIdx, bAll, sym_imp, maxIdx_imp]
    omega
  sat_ball j φ v := by
    simp only [sat_and, sat_bAll]
    rw [sat_natF goodV j (fun i => vn (v i)) (goodV.toClosed.vn (v j))]
    constructor
    · rintro ⟨-, h⟩ y hy
      have := h (vn y) (goodV.toClosed.vn y) (vn_mem_vn.mpr hy)
      rwa [zcons_vn] at this
    · intro h
      refine ⟨⟨v j, rfl⟩, fun a _ ha => ?_⟩
      obtain ⟨y, hy, rfl⟩ := mem_vn.mp ha
      rw [zcons_vn]
      exact h y hy

/-- **The level `Σ_{n+1}` of naming over `V_{ω+ω}`.** Level 1 uses the bounded
numerals (`D = 367`), levels `≥ 2` use `numB` (`D = 343`). -/
noncomputable def ZLevel : ℕ → Abstract.NamingClass
  | 0 => zClass 0 numΔ 367 55 lev_numΔ (fun e j s k h => sat_numΔ goodV.toClosed e j s k h)
      size_numΔ_le
  | n + 1 => zClass (n + 1) numB 343 39 (fun e j => (lev_numB e j).mono (by omega))
      (fun e j s k h => sat_numB goodV.toClosed e j s k h) size_numB_le

lemma ZLevel_D_succ (n : ℕ) : (ZLevel (n + 1)).D = 343 := rfl
lemma ZLevel_D_zero : (ZLevel 0).D = 367 := rfl

/-- The underlying pure-`∈` formula of a formula of `ZLevel n`. -/
def formOf : (n : ℕ) → (ZLevel n).Form → BF
  | 0, φ => φ.1
  | _ + 1, φ => φ.1

lemma sat_formOf (n : ℕ) (φ : (ZLevel n).Form) (v : ℕ → ℕ) :
    (ZLevel n).Sat φ v ↔ Sat Vωω (formOf n φ) (fun i => vn (v i)) := by
  cases n <;> rfl

/-- **`ZERMELO-UNIVERSE-NAMING.md` Theorem 5 with `A = 343`.** For every level
`Σ_{n+2}` of naming over `V_{ω+ω}` there are `C, c` with
`BB_Σ(ℓ) ≤ Z(343·ℓ + C)` and `Z(m) ≤ BB_Σ(2m + c)`. -/
theorem zermelo_slope (n : ℕ) : ∃ C c : ℕ, ∀ ℓ m : ℕ,
    (ZLevel (n + 1)).BBΓ ℓ ≤ (ZLevel (n + 1)).NΓ (343 * ℓ + C) ∧
      (ZLevel (n + 1)).NΓ m ≤ (ZLevel (n + 1)).BBΓ (2 * m + c) := by
  simpa [ZLevel_D_succ] using Abstract.linear_naming_theorem (ZLevel (n + 1))

/-- Level `Σ₁`: slope `367`. -/
theorem zermelo_slope_one : ∃ C c : ℕ, ∀ ℓ m : ℕ,
    (ZLevel 0).BBΓ ℓ ≤ (ZLevel 0).NΓ (367 * ℓ + C) ∧
      (ZLevel 0).NΓ m ≤ (ZLevel 0).BBΓ (2 * m + c) := by
  simpa [ZLevel_D_zero] using Abstract.linear_naming_theorem (ZLevel 0)

/-- **Names are absolute.** If `φ` names `m` in `ZLevel n` (read on number
variables), then `Nat(x₀) ∧ φ` is true of a set of `V_{ω+ω}` exactly when that
set is the von Neumann natural `m`, whatever naturals the other variables are. -/
theorem absolute_name (n : ℕ) {φ : (ZLevel n).Form} {m : ℕ} (h : (ZLevel n).Names φ m)
    (a : ZFSet) (ha : Vωω a) (v : ℕ → ℕ) :
    Sat Vωω (BF.and (natF 0) (formOf n φ)) (zcons a (fun i => vn (v i))) ↔ a = vn m := by
  rw [sat_and, sat_natF goodV 0 _ (by simpa using ha)]
  simp only [zcons_zero]
  constructor
  · rintro ⟨⟨k, rfl⟩, hφ⟩
    rw [zcons_vn] at hφ
    have := (h (Abstract.scons k v)).mp (by rw [sat_formOf]; exact hφ)
    simp at this
    rw [this]
  · rintro rfl
    refine ⟨⟨m, rfl⟩, ?_⟩
    rw [zcons_vn, ← sat_formOf]
    exact (h (Abstract.scons m v)).mpr rfl

end RayoBoolos.PureSet

#print axioms RayoBoolos.PureSet.zermelo_slope
#print axioms RayoBoolos.PureSet.zermelo_slope_one
#print axioms RayoBoolos.PureSet.absolute_name
