/-
`RayoBoolos.ZermeloRelNumerals`: cheaper numerals over `V_{ω+ω}` by naming
the doubling graph once.

`ZermeloNumerals.lean` pays for a full doubling formula (`dblB`, 326 symbols;
`dblΔ`, 350 bounded) at **every** binary digit. Here the numeral first says,
once,

```
∃R₀ ∃R₁ ∃W [ ∀p ∈ R_b ∀u ∈ p ∀v ∈ p (u ∈ v → ∃M ∈ W Dbl_b(u, v; M)) ]   (b = 0, 1)
```

("every pair in `R_b` with `u ∈ v` is `{u, 2u + b}`", checked with the old
matching formula, `dblBody`), and then each binary digit only asks that the
two consecutive values form a pair of `R_b`:

```
x = 2y + b   ⇝   ∃y ∈ x ( chain(y) ∧ ∃p ∈ R_b (y ∈ p ∧ x ∈ p) ).
```

That is `40` symbols per digit, and one more for the variable alphabet
(the index of `R_b` grows by one per digit). The checking clause is a
constant. The whole numeral is `∃R₀ ∃R₁ ∃W` followed by a bounded formula,
so it is `Σ₁`: the same numeral serves every level, including `Σ₁`.

**Results.**
* `sat_numR`: on naturals, `numR n j` holds iff `x_j = n` (in any `Good`
  family, so in `V_{ω+ω}`);
* `lev_numR`: `numR n j` is `Σ₁` (`∃∃∃` + `Δ₀`);
* `size_numR_le`: `size (numR n j) ≤ 41·log₂ n + 882 + j`.

`ZermeloNaming.lean`'s `zClass` then gives every level `Σ_{n+1}` slope
`A = 41` (`zermelo_slope_41`), against `343` (`Σ_{≥2}`) and `367` (`Σ₁`).
-/

module

public import RayoBoolos.ZermeloNaming

@[expose] public section

namespace RayoBoolos.PureSet

open ZFSet BF

/-! ### The matching condition with the witness `M` free -/

/-- The body of `dblΔ`: `dblΔ b y x = ex (dblBody b y x)`. Index `0` is the
matching `M`; `y`, `x` are indices outside the `∃M`. -/
def dblBody (b : Bool) (y x : ℕ) : BF :=
  and (and
    (all (imp (mem 0 (x + 2))
      (if b then or (eq 0 (y + 2)) (ex (and (mem 0 2) (mem 1 0)))
       else ex (and (mem 0 2) (mem 1 0)))))
    (bAll 0 (bAll 1 (bAll 1 (imp (mem 0 1) (eq 2 1))))))
    (bAll 0
      (and (and (ex (and (mem 0 1) (lowB (y + 3) 0)))
                (ex (and (mem 0 1) (highB b (y + 3) (x + 3) 0))))
        (bAll 0 (bAll 1
          (and (imp (and (lowB (y + 4) 1) (lowB (y + 4) 0)) (eq 1 0))
            (imp (and (highB b (y + 4) (x + 4) 1) (highB b (y + 4) (x + 4) 0)) (eq 1 0)))))))

lemma dblΔ_eq (b : Bool) (y x : ℕ) : dblΔ b y x = ex (dblBody b y x) := rfl

/-- **Per-witness correctness of the matching body**: with `x_y = m`,
`x_x = k`, the body holds of `M` iff `M` is a matching as in `MatchCond`. -/
lemma sat_dblBody_iff {U : ZFSet → Prop} (b : Bool) {y x : ℕ} (s : ℕ → ZFSet) {m k : ℕ}
    (hsy : s y = vn m) (hsx : s x = vn k) (M : ZFSet) :
    Sat U (dblBody b y x) (zcons M s) ↔ MatchCond U b m k M := by
  cases b <;>
  · simp only [dblBody, MatchCond, Low, High, sat_and, sat_all, sat_bAll, sat_imp, sat_mem,
      sat_eq, sat_or, sat_not, sat_ex, highB, lowB, zcons_zero, zcons_succ, hsy, hsx,
      Bool.false_eq_true, ite_true, ite_false, true_and, false_and, false_or, 
      IsEmpty.forall_iff, and_true, ne_eq, forall_const]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun p hp q hq a ha hpq => ?_, fun p hp hpM => ?_⟩
      · exact h2 p hp hpq.1.1 q hq hpq.1.2 a ha hpq.2.1 hpq.2.2
      · exact ⟨(h3 p hp hpM).1, fun a ha c hc hac => (h3 p hp hpM).2 a ha hac.1 c hc hac.2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, fun p hp hpM q hq hqM a ha hap haq => ?_⟩, fun p hp hpM => ?_⟩
      · exact h2 p hp q hq a ha ⟨⟨hpM, hqM⟩, ⟨hap, haq⟩⟩
      · exact ⟨(h3 p hp hpM).1, fun a ha hap c hc hcp => (h3 p hp hpM).2 a ha c hc ⟨hap, hcp⟩⟩

/-! ### The checking clause -/

/-- `∀p ∈ x_r ∀u ∈ p ∀v ∈ p (u ∈ v → ∃M ∈ x_w Dbl_b(u, v; M))`. -/
def corrF (b : Bool) (r w : ℕ) : BF :=
  bAll r (bAll 0 (bAll 1 (imp (mem 1 0) (bEx (w + 3) (dblBody b 1 0)))))

/-- What the checking clause guarantees about `R`. -/
def SoundR (b : Bool) (R : ZFSet) : Prop :=
  ∀ p ∈ R, ∀ m k : ℕ, vn m ∈ p → vn k ∈ p → m < k → k = 2 * m + b.toNat

/-- What the chain needs from `R` to be satisfiable up to `E`. -/
def CompleteR (b : Bool) (R : ZFSet) (E : ℕ) : Prop :=
  ∀ m : ℕ, 2 * m + b.toNat ≤ E → ∃ p ∈ R, vn m ∈ p ∧ vn (2 * m + b.toNat) ∈ p

section Sem

variable {U : ZFSet → Prop}

lemma soundR_of_sat (hU : Good U) (b : Bool) (r w : ℕ) (s : ℕ → ZFSet) (hR : U (s r))
    (h : Sat U (corrF b r w) s) : SoundR b (s r) := by
  intro p hp m k hm hk hmk
  have hpU : U p := hU.trans _ _ hR hp
  simp only [corrF, sat_bAll, sat_imp, sat_mem, sat_bEx, zcons_zero, zcons_succ] at h
  obtain ⟨M, hMU, -, hM⟩ := h p hpU hp (vn m) (hU.toClosed.vn m) hm (vn k)
    (hU.toClosed.vn k) hk (vn_mem_vn.mpr hmk)
  rw [sat_dblBody_iff (U := U) (y := 1) (x := 0) b
    (zcons (vn k) (zcons (vn m) (zcons p s))) (m := m) (k := k) rfl rfl] at hM
  exact (matchCond_iff hU.toClosed b hmk).mp ⟨M, hMU, hM⟩

end Sem

/-! ### The chain -/

/-- The binary chain over the named graphs: index `r₀` holds `R₀`, `r₁`
holds `R₁`. "`x_j = n`" is `∃y ∈ x_j (chain ⌊n/2⌋ at y ∧ ∃p ∈ R_b (y ∈ p ∧ x_j ∈ p))`. -/
def chainR : ℕ → ℕ → ℕ → ℕ → BF
  | 0, j, _, _ => zeroΔ j
  | 1, j, _, _ => oneΔ j
  | n + 2, j, r₀, r₁ => bEx j (and (chainR ((n + 2) / 2) 0 (r₀ + 1) (r₁ + 1))
      (bEx ((if (n + 2) % 2 = 1 then r₁ else r₀) + 1) (and (mem 1 0) (mem (j + 2) 0))))
  decreasing_by all_goals omega

section ChainSem

variable {U : ZFSet → Prop}

theorem chainR_sound (hU : Good U) (n : ℕ) :
    ∀ (j r₀ r₁ : ℕ) (s : ℕ → ZFSet) (k : ℕ), s j = vn k → SoundR false (s r₀) →
      SoundR true (s r₁) → Sat U (chainR n j r₀ r₁) s → k = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j r₀ r₁ s k hsj h0 h1 h
    match n, ih with
    | 0, _ => rw [chainR] at h; exact (sat_zeroΔ hU.toClosed j s k hsj).mp h
    | 1, _ => rw [chainR] at h; exact (sat_oneΔ hU.toClosed j s k hsj).mp h
    | n + 2, ih =>
      rw [chainR] at h
      simp only [sat_bEx, sat_and, sat_mem, zcons_zero, zcons_succ, hsj] at h
      obtain ⟨a, -, ha, hc, p, -, hp, hap, hkp⟩ := h
      obtain ⟨m, hm, rfl⟩ := mem_vn.mp ha
      have hm' : m = (n + 2) / 2 :=
        ih _ (by omega) 0 (r₀ + 1) (r₁ + 1) (zcons (vn m) s) m rfl h0 h1 hc
      subst hm'
      have key : k = 2 * ((n + 2) / 2) + (n + 2) % 2 := by
        by_cases hb : (n + 2) % 2 = 1
        · simp only [hb, ite_true] at hp
          have := h1 p hp _ _ hap hkp hm
          simp at this; omega
        · simp only [hb, ite_false] at hp
          have := h0 p hp _ _ hap hkp hm
          simp at this; omega
      omega

theorem chainR_complete (hU : Good U) {E : ℕ} (n : ℕ) :
    ∀ (j r₀ r₁ : ℕ) (s : ℕ → ZFSet), n ≤ E → s j = vn n → U (s r₀) → U (s r₁) →
      CompleteR false (s r₀) E → CompleteR true (s r₁) E → Sat U (chainR n j r₀ r₁) s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j r₀ r₁ s hE hsj hU0 hU1 h0 h1
    match n, ih with
    | 0, _ => rw [chainR]; exact (sat_zeroΔ hU.toClosed j s 0 hsj).mpr rfl
    | 1, _ => rw [chainR]; exact (sat_oneΔ hU.toClosed j s 1 hsj).mpr rfl
    | n + 2, ih =>
      rw [chainR]
      simp only [sat_bEx, sat_and, sat_mem, zcons_zero, zcons_succ, hsj]
      refine ⟨vn ((n + 2) / 2), hU.toClosed.vn _, vn_mem_vn.mpr (by omega),
        ih _ (by omega) 0 (r₀ + 1) (r₁ + 1) _ (by omega) rfl hU0 hU1 h0 h1, ?_⟩
      by_cases hb : (n + 2) % 2 = 1
      · simp only [hb, ite_true]
        obtain ⟨p, hp, hmp, hkp⟩ := h1 ((n + 2) / 2) (by simp; omega)
        have e : 2 * ((n + 2) / 2) + true.toNat = n + 2 := by simp; omega
        rw [e] at hkp
        exact ⟨p, hU.trans _ _ hU1 hp, hp, hmp, hkp⟩
      · simp only [hb, ite_false]
        obtain ⟨p, hp, hmp, hkp⟩ := h0 ((n + 2) / 2) (by simp; omega)
        have e : 2 * ((n + 2) / 2) + false.toNat = n + 2 := by simp; omega
        rw [e] at hkp
        exact ⟨p, hU.trans _ _ hU0 hp, hp, hmp, hkp⟩

end ChainSem

lemma sym_chainR_le (n : ℕ) : ∀ j r₀ r₁, sym (chainR n j r₀ r₁) ≤ 40 * Nat.log2 n + 50 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j r₀ r₁
    match n, ih with
    | 0, _ => rw [chainR]; simp [zeroΔ, bEx, sym]
    | 1, _ => rw [chainR]; simp [oneΔ, bEx, sym]
    | n + 2, ih =>
      rw [chainR]
      have h1 := ih ((n + 2) / 2) (by omega) 0 (r₀ + 1) (r₁ + 1)
      have h3 := log2_succ_succ n
      simp only [bEx, sym]
      rw [h3, Nat.mul_succ]
      omega

lemma maxIdx_chainR_le (n : ℕ) : ∀ j r₀ r₁,
    maxIdx (chainR n j r₀ r₁) ≤ max (j + 2) (max r₀ r₁ + 2) + Nat.log2 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j r₀ r₁
    match n, ih with
    | 0, _ => rw [chainR]; simp [zeroΔ, bEx, maxIdx]; omega
    | 1, _ => rw [chainR]; simp [oneΔ, bEx, maxIdx]; omega
    | n + 2, ih =>
      rw [chainR]
      have h1 := ih ((n + 2) / 2) (by omega) 0 (r₀ + 1) (r₁ + 1)
      have h3 := log2_succ_succ n
      simp only [bEx, maxIdx]
      rw [h3]
      split <;> omega

lemma bdd_dblBody (b : Bool) (y x : ℕ) : Bdd (dblBody b y x) := by
  unfold dblBody
  refine .and (.and (bdd_dblΔ_body b y x) ?_) ?_
  · exact .bAll _ (.bAll _ (.bAll _ (.imp (.mem _ _) (.eq _ _))))
  · exact .bAll _ (.and (.and (.bEx _ (.mem _ _)) (.bEx _ (bdd_highB _ _ _ _)))
      (.bAll _ (.bAll _ (.and (.imp (.and (.mem _ _) (.mem _ _)) (.eq _ _))
        (.imp (.and (bdd_highB _ _ _ _) (bdd_highB _ _ _ _)) (.eq _ _))))))

lemma bdd_corrF (b : Bool) (r w : ℕ) : Bdd (corrF b r w) :=
  .bAll _ (.bAll _ (.bAll _ (.imp (.mem _ _) (.bEx _ (bdd_dblBody _ _ _)))))

lemma bdd_chainR (n : ℕ) : ∀ j r₀ r₁, Bdd (chainR n j r₀ r₁) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j r₀ r₁
    match n, ih with
    | 0, _ => rw [chainR]; exact bdd_zeroΔ j
    | 1, _ => rw [chainR]; exact bdd_oneΔ j
    | n + 2, ih =>
      rw [chainR]
      exact .bEx _ (.and (ih _ (by omega) _ _ _) (.bEx _ (.and (.mem _ _) (.mem _ _))))

/-! ### The numerals -/

/-- **Relation numerals**: `∃R₀ ∃R₁ ∃W (check R₀ ∧ check R₁ ∧ chain)`.
Inside the three binders `W = 0`, `R₁ = 1`, `R₀ = 2`, `x_j = j + 3`. -/
def numR (n j : ℕ) : BF :=
  ex (ex (ex (and (and (corrF false 2 0) (corrF true 1 0)) (chainR n (j + 3) 2 1))))

lemma lev_numR (k n j : ℕ) : Lev true (k + 1) (numR n j) :=
  .ex (.ex (.ex (.bdd (.and (.and (bdd_corrF _ _ _) (bdd_corrF _ _ _)) (bdd_chainR _ _ _ _)))))

lemma sym_corrF_false : sym (corrF false 2 0) = 376 := by
  simp [corrF, dblBody, bAll, bEx, highB, lowB, sym]

lemma sym_corrF_true : sym (corrF true 1 0) = 426 := by
  simp [corrF, dblBody, bAll, bEx, highB, lowB, sym]

lemma maxIdx_corrF (b : Bool) (r : ℕ) (hr : r ≤ 2) : maxIdx (corrF b r 0) ≤ 8 := by
  cases b <;> simp [corrF, dblBody, bAll, bEx, highB, lowB, maxIdx] <;> omega

theorem sym_numR_le (n j : ℕ) : sym (numR n j) ≤ 40 * Nat.log2 n + 874 := by
  have := sym_chainR_le n (j + 3) 2 1
  simp only [numR, sym, sym_corrF_false, sym_corrF_true]
  omega

theorem maxIdx_numR_le (n j : ℕ) : maxIdx (numR n j) ≤ Nat.log2 n + 8 + j := by
  have h1 := maxIdx_chainR_le n (j + 3) 2 1
  have h2 := maxIdx_corrF false 2 (by omega)
  have h3 := maxIdx_corrF true 1 (by omega)
  simp only [numR, maxIdx]
  omega

/-- **Size: slope `41`.** -/
theorem size_numR_le (n j : ℕ) : size (numR n j) ≤ 41 * Nat.log2 n + 882 + j := by
  have := sym_numR_le n j
  have := maxIdx_numR_le n j
  unfold size
  omega

/-! ### Correctness -/

/-- A finite set `{f 0, …, f (N - 1)}`. -/
def finSet (f : ℕ → ZFSet) : ℕ → ZFSet
  | 0 => ∅
  | N + 1 => insert (f N) (finSet f N)

lemma mem_finSet {f : ℕ → ZFSet} {N : ℕ} {p : ZFSet} :
    p ∈ finSet f N ↔ ∃ i < N, p = f i := by
  induction N with
  | zero => simp [finSet]
  | succ N ih =>
    simp only [finSet, mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨N, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact Or.inr ⟨i, h, rfl⟩
      · exact Or.inl rfl

lemma Closed.finSet {U : ZFSet → Prop} (hU : Closed U) {f : ℕ → ZFSet} (hf : ∀ i, U (f i))
    (N : ℕ) : U (finSet f N) := by
  induction N with
  | zero => exact hU.empty
  | succ N ih => exact hU.insert _ _ (hf N) ih

section Correct

variable {U : ZFSet → Prop}

/-- The pairs `{i, 2i + b}`. -/
def dblPair (b : Bool) (i : ℕ) : ZFSet := {vn i, vn (2 * i + b.toNat)}

/-- A chosen matching witnessing `2i + b = 2·i + b`, when `i < 2i + b`. -/
noncomputable def dblWit (hU : Closed U) (b : Bool) (i : ℕ) : ZFSet :=
  if h : i < 2 * i + b.toNat then Classical.choose ((matchCond_iff hU b h).mpr rfl) else ∅

lemma dblWit_spec (hU : Closed U) (b : Bool) {i : ℕ} (h : i < 2 * i + b.toNat) :
    U (dblWit hU b i) ∧ MatchCond U b i (2 * i + b.toNat) (dblWit hU b i) := by
  rw [dblWit, dif_pos h]
  exact Classical.choose_spec ((matchCond_iff hU b h).mpr rfl)

lemma dblWit_U (hU : Closed U) (b : Bool) (i : ℕ) : U (dblWit hU b i) := by
  by_cases h : i < 2 * i + b.toNat
  · exact (dblWit_spec hU b h).1
  · rw [dblWit, dif_neg h]; exact hU.empty

lemma sat_corrF_of (hU : Good U) (b : Bool) (r w : ℕ) (s : ℕ → ZFSet) (N : ℕ)
    (hr : s r = finSet (dblPair b) N)
    (hw : ∀ i < N, dblWit hU.toClosed b i ∈ s w) : Sat U (corrF b r w) s := by
  simp only [corrF, sat_bAll, sat_imp, sat_mem, sat_bEx, zcons_zero, zcons_succ, hr]
  intro p _ hp u _ hu v _ hv huv
  obtain ⟨i, hi, rfl⟩ := mem_finSet.mp hp
  simp only [dblPair, mem_insert_iff, mem_singleton] at hu hv
  have hlt : i < 2 * i + b.toNat := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd huv (ZFSet.mem_irrefl _)
    · exact vn_mem_vn.mp huv
    · have := vn_mem_vn.mp huv; omega
    · exact absurd huv (ZFSet.mem_irrefl _)
  have huv' : u = vn i ∧ v = vn (2 * i + b.toNat) := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd huv (ZFSet.mem_irrefl _)
    · exact ⟨rfl, rfl⟩
    · have := vn_mem_vn.mp huv; omega
    · exact absurd huv (ZFSet.mem_irrefl _)
  obtain ⟨rfl, rfl⟩ := huv'
  obtain ⟨hWU, hW⟩ := dblWit_spec hU.toClosed b hlt
  refine ⟨_, hWU, hw i hi, ?_⟩
  rw [sat_dblBody_iff (U := U) (y := 1) (x := 0) b
    (zcons (vn (2 * i + b.toNat)) (zcons (vn i) (zcons (dblPair b i) s)))
    (m := i) (k := 2 * i + b.toNat) rfl rfl]
  exact hW

lemma completeR_finSet (b : Bool) (E : ℕ) : CompleteR b (finSet (dblPair b) (E + 1)) E := by
  intro m hm
  exact ⟨dblPair b m, mem_finSet.mpr ⟨m, by omega, rfl⟩,
    by simp [dblPair], by simp [dblPair]⟩

/-- **The relation numerals are correct on naturals.** -/
theorem sat_numR (hU : Good U) (n j : ℕ) (s : ℕ → ZFSet) (k : ℕ) (hsj : s j = vn k) :
    Sat U (numR n j) s ↔ k = n := by
  simp only [numR, sat_ex, sat_and]
  constructor
  · rintro ⟨R₀, hR₀, R₁, hR₁, W, -, ⟨h0, h1⟩, hc⟩
    let s' := zcons W (zcons R₁ (zcons R₀ s))
    have hs0 : SoundR false (s' 2) := soundR_of_sat hU false 2 0 s' hR₀ h0
    have hs1 : SoundR true (s' 1) := soundR_of_sat hU true 1 0 s' hR₁ h1
    exact chainR_sound hU n (j + 3) 2 1 s' k (by simp [s', hsj]) hs0 hs1 hc
  · rintro rfl
    have hC := hU.toClosed
    refine ⟨finSet (dblPair false) (k + 1),
      hC.finSet (fun i => hC.pair (hC.vn _) (hC.vn _)) _,
      finSet (dblPair true) (k + 1), hC.finSet (fun i => hC.pair (hC.vn _) (hC.vn _)) _,
      finSet (dblWit hC false) (k + 1) ∪ finSet (dblWit hC true) (k + 1),
      hU.union _ _ (hC.finSet (dblWit_U hC false) _) (hC.finSet (dblWit_U hC true) _),
      ⟨?_, ?_⟩, ?_⟩
    · exact sat_corrF_of hU false 2 0 _ (k + 1) rfl
        (fun i hi => mem_union.mpr (Or.inl (mem_finSet.mpr ⟨i, hi, rfl⟩)))
    · exact sat_corrF_of hU true 1 0 _ (k + 1) rfl
        (fun i hi => mem_union.mpr (Or.inr (mem_finSet.mpr ⟨i, hi, rfl⟩)))
    · exact chainR_complete hU (E := k) k (j + 3) 2 1 _ le_rfl (by simp [hsj])
        (hC.finSet (fun i => hC.pair (hC.vn _) (hC.vn _)) _)
        (hC.finSet (fun i => hC.pair (hC.vn _) (hC.vn _)) _)
        (completeR_finSet false k) (completeR_finSet true k)

end Correct

/-! ### Every level, slope `41` -/

/-- The level `Σ_{n+1}` of naming over `V_{ω+ω}` with the relation numerals. -/
noncomputable def ZLevelR (n : ℕ) : Abstract.NamingClass :=
  zClass n numR 41 882 (lev_numR n) (fun e j s k h => sat_numR goodV e j s k h) size_numR_le

lemma ZLevelR_D (n : ℕ) : (ZLevelR n).D = 41 := rfl

/-- **`ZERMELO-UNIVERSE-NAMING.md` Theorem 5 with `A = 41`, at every level
including `Σ₁`.** -/
theorem zermelo_slope_41 (n : ℕ) : ∃ C c : ℕ, ∀ ℓ m : ℕ,
    (ZLevelR n).BBΓ ℓ ≤ (ZLevelR n).NΓ (41 * ℓ + C) ∧
      (ZLevelR n).NΓ m ≤ (ZLevelR n).BBΓ (2 * m + c) := by
  simpa [ZLevelR_D] using Abstract.linear_naming_theorem (ZLevelR n)

end RayoBoolos.PureSet

#print axioms RayoBoolos.PureSet.sat_numR
#print axioms RayoBoolos.PureSet.size_numR_le
#print axioms RayoBoolos.PureSet.zermelo_slope_41
