/-
`RayoBoolos.ZermeloLevels`: every level `V_{ω+k}` is named inside `V_{ω+ω}`,
so naming over `V_{ω+k}` costs at most `5n + 88k + 404` symbols over `V_{ω+ω}`.

This is stage 1 of Lean target 10 (`LEAN-COVERAGE-CHECKLIST.md` §5,
`ZERMELO-UNIVERSE-NAMING.md` Theorems 1–2). It formalises the step both
theorems start from, and that §2 of the note uses to put `V_{ω+ω}` naming
above every finite order: inside `V_{ω+ω}` one can say "`w = V_{ω+k}`" in a
formula whose size is linear in `k`, and relativise any formula to `w`.

* `vOmegaF W t` says `x_W = V_ω` by `∀x (x ∈ W ↔ Fin(x) ∧ x ⊆ W)`, with the
  Tarski finiteness formula `finF` of `CHStar.lean` (`sat_vOmegaF`; the proof
  is `∈`-induction, using that `V_ω` is the set of hereditarily finite sets,
  `mem_vOmega_iff`).
* `powF P Q t` says `x_P = 𝒫(x_Q)` (`sat_powF`).
* `levF k w t` says `x_w = V_{ω+k}`, of size `387 + 88k` (`sat_levF`,
  `size_levF`).
* `rel w φ` bounds every quantifier of `φ` by `x_w` (`sat_rel`,
  `size_rel_le`: at most `5·size φ`).
* `nameUp k φ` is `∃w (levF k ∧ x₀ ∈ w ∧ rel w φ)`. If `φ` names `m` over
  `V_{ω+k}` then `nameUp k φ` names `m` over `V_{ω+ω}` (`names_nameUp`,
  `zermelo_levels`).

All of this holds in any `Good` family (transitive, power-set closed,
containing `ω`) that contains every `V_{ω+j}`; `V_{ω+ω}` and the whole
universe are the two instances used.

**Not formalised here.** The Berry step of Theorem 1 and the iterated-truth
construction of Theorem 2 both need a truth definition for `V_{ω+k}` coded as
a set; no such coding is in the repository yet.

Symbols are counted as in `PureSetNumerals.lean` (`SF.size`, the count of
`ch-naming/ch_formula.py`; variable names are free).
-/

module

public import RayoBoolos.CHStar

@[expose] public section

namespace RayoBoolos.ZermeloLevels

open ZFSet RayoBoolos.PureSet RayoBoolos.PureSet.SF RayoBoolos.CHStar

universe u

/-! ### `↔` -/

/-- `φ ↔ ψ`, expanded. -/
def iffF (φ ψ : SF) : SF := and (imp φ ψ) (imp ψ φ)

@[simp] lemma sat_iffF (U : ZFSet.{u} → Prop) (φ ψ : SF) (s : ℕ → ZFSet.{u}) :
    Sat U (iffF φ ψ) s ↔ (Sat U φ s ↔ Sat U ψ s) := by
  simp only [iffF, sat_and, sat_imp]; tauto

@[simp] lemma size_iffF (φ ψ : SF) : size (iffF φ ψ) = 27 + 2 * size φ + 2 * size ψ := by
  simp only [iffF, size, size_imp]; omega

/-! ### The levels -/

/-- `V_{ω+k}`. -/
noncomputable abbrev lev (k : ℕ) : ZFSet.{u} := V_ (Ordinal.omega0.{u} + (k : Ordinal.{u}))

lemma lev_zero : lev.{u} 0 = V_ Ordinal.omega0.{u} := by simp [lev]

lemma lev_succ (k : ℕ) : lev.{u} (k + 1) = ZFSet.powerset (lev.{u} k) := by
  rw [lev, lev, ← vonNeumann_add_one, Nat.cast_succ, add_assoc]

/-! ### `V_ω` is the set of hereditarily finite sets -/

lemma finite_vonNeumann_nat (n : ℕ) : (els (V_ (n : Ordinal.{u}))).Finite := by
  induction n with
  | zero => simp [vonNeumann_zero, els]
  | succ n ih =>
    rw [Nat.cast_succ, vonNeumann_add_one]
    refine Set.Finite.of_injOn (f := els) (t := {b | b ⊆ els (V_ (n : Ordinal.{u}))})
      (fun z hz => ?_) (fun a _ b _ h => els_injective h) ih.finite_subsets
    exact els_subset.2 (mem_powerset.1 hz)

lemma mem_vOmega_iff {x : ZFSet.{u}} :
    x ∈ V_ Ordinal.omega0.{u} ↔ (els x).Finite ∧ x ⊆ V_ Ordinal.omega0.{u} := by
  constructor
  · intro hx
    refine ⟨?_, (isTransitive_vonNeumann _).subset_of_mem hx⟩
    rw [mem_vonNeumann, Ordinal.lt_omega0] at hx
    obtain ⟨n, hn⟩ := hx
    refine (finite_vonNeumann_nat.{u} n).subset fun y hy => ?_
    rw [mem_els, mem_vonNeumann, ← hn]
    exact rank_lt_of_mem hy
  · rintro ⟨hfin, hsub⟩
    rw [mem_vonNeumann]
    rcases (els x).eq_empty_or_nonempty with he | hne
    · have : rank x ≤ 0 := rank_le_iff.2 fun y hy => by
        have : y ∈ els x := hy
        rw [he] at this; exact absurd this (Set.notMem_empty y)
      exact this.trans_lt Ordinal.omega0_pos
    · obtain ⟨y₀, hy₀, hmax⟩ := Set.exists_max_image (els x) rank hfin hne
      have hy₀ω : rank y₀ < Ordinal.omega0 := mem_vonNeumann.1 (subset_def.1 hsub hy₀)
      have : rank x ≤ Order.succ (rank y₀) :=
        rank_le_iff.2 fun y hy => Order.lt_succ_iff.2 (hmax y hy)
      exact this.trans_lt (Ordinal.isSuccLimit_omega0.succ_lt hy₀ω)

/-! ### `x_W = V_ω` -/

/-- `∀x (x ∈ W ↔ Fin(x) ∧ x ⊆ W)`, bound variables `≥ t`. -/
def vOmegaF (W t : ℕ) : SF :=
  all t (iffF (mem t W) (and (finF t (t + 1)) (subF t W (t + 1))))

theorem size_vOmegaF (W t : ℕ) : size (vOmegaF W t) = 387 := by
  simp only [vOmegaF, size_iffF, size_finF, size_subF, size]

variable {U : ZFSet.{u} → Prop}

lemma sat_vOmegaF_iff (hU : Good U) {W t : ℕ} (hWt : W < t) (s : ℕ → ZFSet.{u}) :
    Sat U (vOmegaF W t) s ↔ ∀ x, U x → (x ∈ s W ↔ (els x).Finite ∧ x ⊆ s W) := by
  rw [vOmegaF, sat_all]
  refine forall_congr' fun x => imp_congr_right fun hx => ?_
  rw [sat_iffF, sat_and, sat_mem, sat_finF hU (by omega) _ (by simpa using hx),
    sat_subF U (by omega) (by omega)]
  simp only [Function.update_self, Function.update_of_ne (Nat.ne_of_lt hWt)]
  rw [subU hU hx]

/-- **`vOmegaF` defines `V_ω`** in any good family containing `V_ω`. -/
theorem sat_vOmegaF (hU : Good U) (hV : U (V_ Ordinal.omega0.{u})) {W t : ℕ} (hWt : W < t)
    (s : ℕ → ZFSet.{u}) (hW : U (s W)) :
    Sat U (vOmegaF W t) s ↔ s W = V_ Ordinal.omega0.{u} := by
  rw [sat_vOmegaF_iff hU hWt s]
  constructor
  · intro h
    have key : ∀ x, U x → (x ∈ s W ↔ x ∈ V_ Ordinal.omega0.{u}) := by
      intro x
      induction x using ZFSet.inductionOn with
      | h x ih =>
        intro hx
        rw [h x hx, mem_vOmega_iff]
        refine and_congr_right fun _ => ?_
        simp only [subset_def]
        exact forall₂_congr fun y hy => ih y hy (hU.trans hx hy)
    ext z
    constructor
    · intro hz; exact (key z (hU.trans hW hz)).1 hz
    · intro hz; exact (key z (hU.trans hV hz)).2 hz
  · intro h x _
    rw [h]; exact mem_vOmega_iff

/-! ### `x_P = 𝒫(x_Q)` -/

/-- `∀x (x ∈ P ↔ x ⊆ Q)`, bound variables `≥ t`. -/
def powF (P Q t : ℕ) : SF := all t (iffF (mem t P) (subF t Q (t + 1)))

theorem size_powF (P Q t : ℕ) : size (powF P Q t) = 79 := by
  simp only [powF, size_iffF, size_subF, size]

theorem sat_powF (hU : Good U) {P Q t : ℕ} (hPt : P < t) (hQt : Q < t) (s : ℕ → ZFSet.{u})
    (hP : U (s P)) (hQ : U (s Q)) :
    Sat U (powF P Q t) s ↔ s P = ZFSet.powerset (s Q) := by
  rw [powF, sat_all]
  have step : ∀ x, U x → (Sat U (iffF (mem t P) (subF t Q (t + 1))) (Function.update s t x) ↔
      (x ∈ s P ↔ x ⊆ s Q)) := by
    intro x hx
    rw [sat_iffF, sat_mem, sat_subF U (by omega) (by omega)]
    simp only [Function.update_self, Function.update_of_ne (Nat.ne_of_lt hPt),
      Function.update_of_ne (Nat.ne_of_lt hQt)]
    rw [subU hU hx]
  constructor
  · intro h
    ext z
    rw [mem_powerset]
    constructor
    · intro hz; exact ((step z (hU.trans hP hz)).1 (h z (hU.trans hP hz))).1 hz
    · intro hz; exact ((step z (hU.sub hQ hz)).1 (h z (hU.sub hQ hz))).2 hz
  · intro h x hx
    rw [step x hx, h, mem_powerset]

/-! ### `x_w = V_{ω+k}` -/

/-- `levF k w t` says `x_w = V_{ω+k}`; bound variables `≥ t`. -/
def levF : ℕ → ℕ → ℕ → SF
  | 0, w, t => vOmegaF w t
  | k + 1, w, t => ex t (and (levF k t (t + 1)) (powF w t (t + 1)))

theorem size_levF (k w t : ℕ) : size (levF k w t) = 387 + 88 * k := by
  induction k generalizing w t with
  | zero => simp [levF, size_vOmegaF]
  | succ k ih => simp only [levF, size, ih, size_powF]; omega

/-- **`levF` defines `V_{ω+k}`** in any good family containing every `V_{ω+j}`. -/
theorem sat_levF (hU : Good U) (hV : ∀ j, U (lev.{u} j)) (k : ℕ) {w t : ℕ} (hwt : w < t)
    (s : ℕ → ZFSet.{u}) (hw : U (s w)) :
    Sat U (levF k w t) s ↔ s w = lev.{u} k := by
  induction k generalizing w t s with
  | zero =>
    rw [levF, lev_zero]
    exact sat_vOmegaF hU (by simpa [lev_zero] using hV 0) hwt s hw
  | succ k ih =>
    rw [levF, sat_ex, lev_succ]
    have hwt' : w ≠ t := Nat.ne_of_lt hwt
    have hP : ∀ a : ZFSet.{u}, U ((Function.update s t a) w) := fun a => by
      rw [Function.update_of_ne hwt']; exact hw
    have hQ : ∀ a : ZFSet.{u}, U a → U ((Function.update s t a) t) := fun a ha => by
      rw [Function.update_self]; exact ha
    constructor
    · rintro ⟨a, ha, h1, h2⟩
      rw [ih (by omega) _ (hQ a ha), Function.update_self] at h1
      rw [sat_powF hU (by omega) (by omega) _ (hP a) (hQ a ha), Function.update_self,
        Function.update_of_ne hwt'] at h2
      rw [h2, h1]
    · intro h
      refine ⟨lev k, hV k, ?_, ?_⟩
      · rw [ih (by omega) _ (hQ _ (hV k)), Function.update_self]
      · rw [sat_powF hU (by omega) (by omega) _ (hP _) (hQ _ (hV k)), Function.update_self,
          Function.update_of_ne hwt']
        exact h

/-! ### Relativisation -/

/-- The largest variable index in `φ`. -/
def vmax : SF → ℕ
  | SF.mem i j => max i j
  | SF.eq i j => max i j
  | SF.not φ => vmax φ
  | SF.and φ ψ => max (vmax φ) (vmax ψ)
  | SF.ex i φ => max i (vmax φ)
  | SF.all i φ => max i (vmax φ)

/-- Bound every quantifier of `φ` by `x_w`. -/
def rel (w : ℕ) : SF → SF
  | SF.mem i j => SF.mem i j
  | SF.eq i j => SF.eq i j
  | SF.not φ => SF.not (rel w φ)
  | SF.and φ ψ => SF.and (rel w φ) (rel w ψ)
  | SF.ex i φ => SF.ex i (SF.and (SF.mem i w) (rel w φ))
  | SF.all i φ => SF.all i (SF.imp (SF.mem i w) (rel w φ))

theorem size_rel_le (w : ℕ) (φ : SF) : size (rel w φ) ≤ 5 * size φ := by
  induction φ with
  | mem => simp [rel, size]
  | «eq» => simp [rel, size]
  | not φ ih => simp only [rel, size]; omega
  | and φ ψ ih₁ ih₂ => simp only [rel, size]; omega
  | ex i φ ih => simp only [rel, size]; omega
  | all i φ ih => simp only [rel, size, size_imp]; omega

/-- Changing a variable above `vmax φ` does not change `φ`. -/
theorem sat_update_of_vmax_lt (V : ZFSet.{u} → Prop) {φ : SF} {w : ℕ} (hw : vmax φ < w)
    (s : ℕ → ZFSet.{u}) (a : ZFSet.{u}) :
    Sat V φ (Function.update s w a) ↔ Sat V φ s := by
  induction φ generalizing s with
  | mem i j =>
    simp only [vmax] at hw
    simp [Function.update_of_ne (show i ≠ w by omega), Function.update_of_ne (show j ≠ w by omega)]
  | «eq» i j =>
    simp only [vmax] at hw
    simp [Function.update_of_ne (show i ≠ w by omega), Function.update_of_ne (show j ≠ w by omega)]
  | not φ ih => simp only [vmax] at hw; simp [ih hw]
  | and φ ψ ih₁ ih₂ =>
    simp only [vmax] at hw
    simp [ih₁ (by omega), ih₂ (by omega)]
  | ex i φ ih =>
    simp only [vmax] at hw
    simp only [sat_ex]
    refine exists_congr fun b => and_congr_right fun _ => ?_
    rw [Function.update_comm (show w ≠ i by omega), ih (by omega)]
  | all i φ ih =>
    simp only [vmax] at hw
    simp only [sat_all]
    refine forall_congr' fun b => imp_congr_right fun _ => ?_
    rw [Function.update_comm (show w ≠ i by omega), ih (by omega)]

/-- **Relativisation.** In a transitive family, `rel w φ` says that `φ` holds in
the set `x_w`. -/
theorem sat_rel (hT : ∀ {a b : ZFSet.{u}}, U b → a ∈ b → U a) {W : ZFSet.{u}} (hW : U W)
    {φ : SF} {w : ℕ} (hw : vmax φ < w) (s : ℕ → ZFSet.{u}) (hsw : s w = W) :
    Sat U (rel w φ) s ↔ Sat (fun a => a ∈ W) φ s := by
  induction φ generalizing s with
  | mem i j => simp [rel]
  | «eq» i j => simp [rel]
  | not φ ih => simp only [vmax] at hw; simp [rel, ih hw s hsw]
  | and φ ψ ih₁ ih₂ =>
    simp only [vmax] at hw
    simp [rel, ih₁ (by omega) s hsw, ih₂ (by omega) s hsw]
  | ex i φ ih =>
    simp only [vmax] at hw
    have hiw : w ≠ i := by omega
    simp only [rel, sat_ex, sat_and, sat_mem, Function.update_self,
      Function.update_of_ne hiw, hsw]
    constructor
    · rintro ⟨a, _, haW, h⟩
      exact ⟨a, haW, (ih (by omega) _ (by rw [Function.update_of_ne hiw, hsw])).1 h⟩
    · rintro ⟨a, haW, h⟩
      exact ⟨a, hT hW haW, haW, (ih (by omega) _ (by rw [Function.update_of_ne hiw, hsw])).2 h⟩
  | all i φ ih =>
    simp only [vmax] at hw
    have hiw : w ≠ i := by omega
    simp only [rel, sat_all, sat_imp, sat_mem, Function.update_self,
      Function.update_of_ne hiw, hsw]
    constructor
    · intro h a haW
      exact (ih (by omega) _ (by rw [Function.update_of_ne hiw, hsw])).1 (h a (hT hW haW) haW)
    · intro h a _ haW
      exact (ih (by omega) _ (by rw [Function.update_of_ne hiw, hsw])).2 (h a haW)

/-! ### Naming -/

/-- The assignment `x₀ = a`, every other variable `∅`. -/
def asg (a : ZFSet.{u}) : ℕ → ZFSet.{u} := Function.update (fun _ => ∅) 0 a

/-- `φ` names `m` over `U`: for `a` in `U`, `φ(x₀ := a)` holds iff `a` is the
von Neumann natural `m`. -/
def Names (U : ZFSet.{u} → Prop) (φ : SF) (m : ℕ) : Prop :=
  ∀ a, U a → (Sat U φ (asg a) ↔ a = vn m)

/-- `m` has a name of size at most `n` over `U`. -/
def Nameable (U : ZFSet.{u} → Prop) (n m : ℕ) : Prop :=
  ∃ φ, size φ ≤ n ∧ Names U φ m

/-- `∃w (x_w = V_{ω+k} ∧ x₀ ∈ x_w ∧ φ relativised to x_w)`. -/
def nameUp (k : ℕ) (φ : SF) : SF :=
  ex (vmax φ + 1)
    (and (and (levF k (vmax φ + 1) (vmax φ + 2)) (mem 0 (vmax φ + 1))) (rel (vmax φ + 1) φ))

theorem size_nameUp_le (k : ℕ) (φ : SF) : size (nameUp k φ) ≤ 5 * size φ + 88 * k + 404 := by
  have := size_rel_le (vmax φ + 1) φ
  simp only [nameUp, size, size_levF]; omega

lemma rank_vn (m : ℕ) : rank (vn.{u} m) = m := by
  induction m with
  | zero => simp [vn, rank_empty]
  | succ m ih =>
    rw [vn, rank_insert, ih, max_eq_left (Order.le_succ _), Order.succ_eq_add_one, Nat.cast_succ]

lemma vn_mem_lev (m k : ℕ) : vn.{u} m ∈ lev.{u} k := by
  rw [lev, mem_vonNeumann, rank_vn]
  exact (Ordinal.natCast_lt_omega0 m).trans_le (le_self_add)

/-- **Names over `V_{ω+k}` lift to `V_{ω+ω}`** (any good family containing
every `V_{ω+j}`). -/
theorem names_nameUp (hU : Good U) (hV : ∀ j, U (lev.{u} j)) {k : ℕ} {φ : SF} {m : ℕ}
    (h : Names (fun a => a ∈ lev.{u} k) φ m) : Names U (nameUp k φ) m := by
  intro a ha
  set w := vmax φ + 1 with hw
  have hw0 : w ≠ 0 := by omega
  rw [nameUp, sat_ex]
  constructor
  · rintro ⟨W, hWU, ⟨h1, h2⟩, h3⟩
    rw [sat_levF hU hV k (by omega) _ (by simpa using hWU), Function.update_self] at h1
    subst h1
    rw [sat_mem, Function.update_self, Function.update_of_ne hw0.symm, asg,
      Function.update_self] at h2
    rw [sat_rel hU.trans hWU (by omega) _ (Function.update_self _ _ _),
      sat_update_of_vmax_lt _ (by omega)] at h3
    exact (h a h2).1 h3
  · rintro rfl
    refine ⟨lev k, hV k, ⟨?_, ?_⟩, ?_⟩
    · rw [sat_levF hU hV k (by omega) _ (by simpa using hV k), Function.update_self]
    · rw [sat_mem, Function.update_self, Function.update_of_ne hw0.symm, asg,
        Function.update_self]
      exact vn_mem_lev m k
    · rw [sat_rel hU.trans (hV k) (by omega) _ (Function.update_self _ _ _),
        sat_update_of_vmax_lt _ (by omega)]
      exact (h _ (vn_mem_lev m k)).2 rfl

/-! ### `V_{ω+ω}` -/

/-- `V_{ω+ω}`. -/
abbrev Vωω : ZFSet.{u} → Prop := fun a => a ∈ V_ (Ordinal.omega0.{u} + Ordinal.omega0.{u})

theorem good_Vωω : Good Vωω.{u} := by
  refine good_vonNeumann (Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0) ?_
  simpa only [add_zero] using (add_lt_add_iff_left Ordinal.omega0).2 Ordinal.omega0_pos

theorem lev_mem_Vωω (j : ℕ) : Vωω.{u} (lev.{u} j) := by
  show V_ _ ∈ V_ _
  rw [vonNeumann_mem_vonNeumann_iff]
  exact (add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 j)

/-- **Stage 1 of target 10.** A name of size `n` for `m` over `V_{ω+k}` gives
a name of size at most `5n + 88k + 404` for `m` over `V_{ω+ω}`. In terms of the
naming functions: `Z_{ω+ω}(5n + 88k + 404) ≥ Z_{ω+k}(n)`. -/
theorem zermelo_levels (k n m : ℕ) (h : Nameable (fun a => a ∈ lev.{u} k) n m) :
    Nameable Vωω.{u} (5 * n + 88 * k + 404) m := by
  obtain ⟨φ, hφ, hn⟩ := h
  exact ⟨nameUp k φ, (size_nameUp_le k φ).trans (by omega),
    names_nameUp good_Vωω lev_mem_Vωω hn⟩

/-- The same in the whole universe of sets. -/
theorem zermelo_levels_univ (k n m : ℕ) (h : Nameable (fun a => a ∈ lev.{u} k) n m) :
    Nameable (fun _ : ZFSet.{u} => True) (5 * n + 88 * k + 404) m := by
  obtain ⟨φ, hφ, hn⟩ := h
  exact ⟨nameUp k φ, (size_nameUp_le k φ).trans (by omega),
    names_nameUp good_univ (fun _ => trivial) hn⟩

/-! ### Non-vacuity -/

/-- `∀y ¬ y ∈ x₀` names `0` over every transitive family containing `∅`. -/
theorem names_zero (hT : ∀ {a b : ZFSet.{u}}, U b → a ∈ b → U a) :
    Names U (all 1 (not (mem 1 0))) 0 := by
  intro a ha
  simp only [sat_all, sat_not, sat_mem, Function.update_self, asg,
    Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega)]
  constructor
  · intro h
    ext z
    simp only [vn, notMem_empty, iff_false]
    exact fun hz => h z (hT ha hz) hz
  · rintro rfl b _ hb
    simp [vn] at hb

example : Nameable Vωω.{u} (5 * 10 + 88 * 3 + 404) 0 :=
  zermelo_levels 3 10 0 ⟨_, le_refl _, names_zero fun hb hab => by
    rw [mem_vonNeumann] at hb ⊢; exact (rank_lt_of_mem hab).trans hb⟩

end RayoBoolos.ZermeloLevels

#print axioms RayoBoolos.ZermeloLevels.sat_vOmegaF
#print axioms RayoBoolos.ZermeloLevels.sat_levF
#print axioms RayoBoolos.ZermeloLevels.sat_rel
#print axioms RayoBoolos.ZermeloLevels.names_nameUp
#print axioms RayoBoolos.ZermeloLevels.zermelo_levels
#print axioms RayoBoolos.ZermeloLevels.zermelo_levels_univ
