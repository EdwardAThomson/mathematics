/-
`RayoZF.Sat` — the K0–K6 naming formulas of `rayo-lean`, re-proved over
Mathlib's extensional `ZFSet`.

## Why

`rayo-lean` proves its K-table theorems in `Rayo.HF`, a structure of finite
lists without extensionality, so its uniqueness theorems hold only up to a
hand-built equivalence (`ClassEq`, …, `ClassEq6`), and the step to the
hereditarily finite sets or to `V` was a paper argument. This file removes that
step for `φ₀`…`φ₆`. The formulas are *the same Lean terms* (`Rayo.phi0`, …,
`Rayo.phi6`, imported from `rayo-lean`); only the model changes.

## What is proved

`ZSat D e φ` is Tarski satisfaction of a `Rayo.Formula` in `ZFSet`, with
`∈` and `=` read in `ZFSet` (which is extensional) and every quantifier
ranging over the class `D`. For any `D` closed downward under `∈`
(`Trans D`), and any assignment `e` with `D (e 0)`:

    ZSat D e phiK ↔ e 0 = vn K          (K = 0, …, 6)

where `vn K` is the von Neumann natural. Two instances are stated:

* `D = V_ω` (Mathlib's `V_ ω`): `phiK_names_in_Vω`, together with
  `vn_mem_Vω` (the solution lies in `V_ω`). So in `V_ω`, `φ_K` has exactly
  one solution and it is `K`.
* `D = everything` (all of `ZFSet`, i.e. `V`): `phiK_names_in_V`.

So "`φ_K` names `K` in first-order set theory" is now machine-checked, not
"[Lean, tree model] + [paper, short]".

## How

All quantifiers in `φ₂`…`φ₆` sit in two shapes, `∃a (a ∈ t ∧ ψ)` and
`∀c ¬(c ∈ t ∧ β)`. The formulas are built by one recipe, `enumF`: "`t` has
a member satisfying each of `ψ_0, …, ψ_{k-1}`, and no member fails all of
`β_0, …, β_{k-1}`". Each `φ_K` and each helper (`twoF`, `threeF`, `threeG`,
`fourF`, `fiveF`) is shown to *be* an `enumF` term by `rfl`, and one theorem
(`char_enumF`) gives the meaning of every `enumF` term: if `ψ_i` and `β_i`
characterise `vn i`, then the whole formula characterises `vn k`. In an
extensional model that last step is a single use of `ZFSet.ext`.
-/

import Mathlib.SetTheory.ZFC.VonNeumann
import Rayo.K6

universe u

namespace RayoZF

open Rayo ZFSet

/-! ## Satisfaction in `ZFSet` -/

/-- Assignments of sets to the variables `v₀, v₁, …`. -/
abbrev ZEnv := ℕ → ZFSet.{u}

/-- Update an assignment at one variable (same shape as `Rayo.Env.update`). -/
def upd (e : ZEnv.{u}) (n : ℕ) (v : ZFSet.{u}) : ZEnv.{u} :=
  fun m => if m = n then v else e m

@[simp] theorem upd_same (e : ZEnv.{u}) (n : ℕ) (v : ZFSet.{u}) : upd e n v n = v := by
  simp [upd]

theorem upd_other {e : ZEnv.{u}} {n m : ℕ} {v : ZFSet.{u}} (h : m ≠ n) :
    upd e n v m = e m := by
  simp [upd, h]

theorem upd_upd_same (e : ZEnv.{u}) (n : ℕ) (v w : ZFSet.{u}) :
    upd (upd e n v) n w = upd e n w := by
  funext m; by_cases h : m = n <;> simp [upd, h]

theorem upd_self (e : ZEnv.{u}) (n : ℕ) : upd e n (e n) = e := by
  funext m; by_cases h : m = n <;> simp [upd, h]

/-- Tarski satisfaction of a `Rayo.Formula` in `ZFSet`, quantifiers over `D`. -/
def ZSat (D : ZFSet.{u} → Prop) (e : ZEnv.{u}) : Formula → Prop
  | .mem i j  => e i ∈ e j
  | .eq i j   => e i = e j
  | .neg φ    => ¬ ZSat D e φ
  | .conj φ ψ => ZSat D e φ ∧ ZSat D e ψ
  | .all n φ  => ∀ v, D v → ZSat D (upd e n v) φ

/-- `D` is closed downward under membership (a transitive class). -/
def Trans (D : ZFSet.{u} → Prop) : Prop := ∀ x y, D x → y ∈ x → D y

/-! ## Von Neumann naturals -/

/-- The von Neumann natural `n`. -/
def vn : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => insert (vn n) (vn n)

theorem mem_vn {a : ZFSet.{u}} {n : ℕ} : a ∈ vn n ↔ ∃ i < n, a = vn i := by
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

/-- `x` is the von Neumann natural `k` iff its members are exactly
`vn 0, …, vn (k-1)`. This is where extensionality is used. -/
theorem eq_vn_iff {x : ZFSet.{u}} {k : ℕ} :
    x = vn k ↔ (∀ i < k, vn i ∈ x) ∧ ∀ y ∈ x, ∃ i < k, y = vn i := by
  constructor
  · rintro rfl
    exact ⟨fun i hi => mem_vn.2 ⟨i, hi, rfl⟩, fun y hy => mem_vn.1 hy⟩
  · rintro ⟨h1, h2⟩
    ext y
    constructor
    · intro hy; exact mem_vn.2 (h2 y hy)
    · intro hy
      obtain ⟨i, hi, rfl⟩ := mem_vn.1 hy
      exact h1 i hi

/-- Every von Neumann natural is in `V_ω`. -/
theorem vn_subset_V (k : ℕ) : vn.{u} k ⊆ V_ (k : Ordinal.{u}) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_vn.1 hy
    exact mem_vonNeumann'.2 ⟨i, by exact_mod_cast hi, ih i hi⟩

theorem vn_mem_Vω (k : ℕ) : vn.{u} k ∈ V_ (Ordinal.omega0.{u}) :=
  mem_vonNeumann'.2 ⟨k, Ordinal.natCast_lt_omega0 k, vn_subset_V k⟩

theorem trans_Vω : Trans (fun x : ZFSet.{u} => x ∈ V_ (Ordinal.omega0.{u})) :=
  fun _ _ hx hy => (isTransitive_vonNeumann _).mem_trans hy hx

theorem trans_univ : Trans (fun _ : ZFSet.{u} => True) := fun _ _ _ _ => trivial

/-! ## The two quantifier shapes -/

section Shapes

variable {D : ZFSet.{u} → Prop}

/-- `∃a (a ∈ t ∧ ψ)`, written `¬∀a¬(a ∈ t ∧ ψ)`, is a bounded `∃`. -/
theorem sat_exMem (hD : Trans D) (e : ZEnv.{u}) {t a : ℕ} (ψ : Formula)
    (hta : t ≠ a) (het : D (e t)) :
    ZSat D e (.neg (.all a (.neg (.conj (.mem a t) ψ))))
      ↔ ∃ v ∈ e t, ZSat D (upd e a v) ψ := by
  simp only [ZSat, upd_same, upd_other hta]
  constructor
  · intro h
    by_contra hc
    exact h fun v _ hv => hc ⟨v, hv.1, hv.2⟩
  · rintro ⟨v, hv, hψ⟩ h
    exact h v (hD _ _ het hv) ⟨hv, hψ⟩

/-- `∀c ¬(c ∈ t ∧ β)` is a bounded `∀`. -/
theorem sat_allMem (hD : Trans D) (e : ZEnv.{u}) {t c : ℕ} (β : Formula)
    (htc : t ≠ c) (het : D (e t)) :
    ZSat D e (.all c (.neg (.conj (.mem c t) β)))
      ↔ ∀ v ∈ e t, ¬ ZSat D (upd e c v) β := by
  simp only [ZSat, upd_same, upd_other htc]
  constructor
  · intro h v hv hβ
    exact h v (hD _ _ het hv) ⟨hv, hβ⟩
  · intro h v _ hv
    exact h v hv.1 hv.2

end Shapes

/-! ## The enumerate-predecessors recipe -/

/-- `(∃a₀ (a₀ ∈ t ∧ ψ₀)) ∧ (… ∧ U)` for a list of witnesses `(aᵢ, ψᵢ)`. -/
def exList (t : ℕ) : List (ℕ × Formula) → Formula → Formula
  | [], U => U
  | p :: rest, U => .conj (.neg (.all p.1 (.neg (.conj (.mem p.1 t) p.2)))) (exList t rest U)

/-- `¬β ∧ (¬β₁ ∧ (… ∧ ¬βₙ))`. -/
def negConj (β : Formula) : List Formula → Formula
  | [] => .neg β
  | γ :: rest => .conj (.neg β) (negConj γ rest)

/-- "`t` has a member satisfying each `ψᵢ`, and no member of `t` fails every
`βᵢ`" — the shape of `φ₂`…`φ₆` and of every helper from `twoF` up. -/
def enumF (t : ℕ) (wits : List (ℕ × Formula)) (c : ℕ) (β : Formula)
    (bads : List Formula) : Formula :=
  exList t wits (.all c (.neg (.conj (.mem c t) (negConj β bads))))

/-- `φ` characterises `vn k` at variable `t`: for every assignment, `φ` holds
after setting `t := v` (with `v` in `D`) iff `v = vn k`. -/
def Char (D : ZFSet.{u} → Prop) (φ : Formula) (t k : ℕ) : Prop :=
  ∀ (e : ZEnv.{u}) (v : ZFSet.{u}), D v → (ZSat D (upd e t v) φ ↔ v = vn k)

section Recipe

variable {D : ZFSet.{u} → Prop}

theorem sat_exList (hD : Trans D) (e : ZEnv.{u}) (t : ℕ) (U : Formula) :
    ∀ (wits : List (ℕ × Formula)), (∀ p ∈ wits, t ≠ p.1) → D (e t) →
    (ZSat D e (exList t wits U)
      ↔ (∀ p ∈ wits, ∃ v ∈ e t, ZSat D (upd e p.1 v) p.2) ∧ ZSat D e U)
  | [], _, _ => by simp [exList]
  | p :: rest, hw, het => by
    have hp : t ≠ p.1 := hw p (by simp)
    have hr : ∀ q ∈ rest, t ≠ q.1 := fun q hq => hw q (by simp [hq])
    show (ZSat D e _ ∧ ZSat D e (exList t rest U)) ↔ _
    rw [sat_exMem hD e p.2 hp het, sat_exList hD e t U rest hr het, List.forall_mem_cons,
      and_assoc]

theorem sat_negConj (e : ZEnv.{u}) :
    ∀ (β : Formula) (rest : List Formula),
    ZSat D e (negConj β rest) ↔ ∀ γ ∈ β :: rest, ¬ ZSat D e γ
  | β, [] => by simp [negConj, ZSat]
  | β, γ :: rest => by
    show (¬ ZSat D e β ∧ ZSat D e (negConj γ rest)) ↔ _
    rw [sat_negConj e γ rest]
    simp only [List.forall_mem_cons]

/-- **The recipe theorem.** If the `i`-th witness formula and the `i`-th
exclusion formula both characterise `vn i`, then `enumF` characterises
`vn k`, where `k` is the number of witnesses. -/
theorem char_enumF (hD : Trans D) (t c : ℕ) (wits : List (ℕ × Formula))
    (β : Formula) (bads : List Formula) (k : ℕ)
    (hk : wits.length = k) (hb : (β :: bads).length = k)
    (hwt : ∀ p ∈ wits, t ≠ p.1) (hct : t ≠ c)
    (hwit : ∀ i (h : i < wits.length), Char D (wits[i]).2 (wits[i]).1 i)
    (hbad : ∀ i (h : i < (β :: bads).length), Char D ((β :: bads)[i]) c i) :
    Char D (enumF t wits c β bads) t k := by
  intro e v hv
  have het : D (upd e t v t) := by simpa using hv
  rw [enumF, sat_exList hD _ t _ wits hwt het, sat_allMem hD _ _ hct het, upd_same,
    eq_vn_iff]
  -- normalise the inner assignments: `upd (upd e t v) a w` with `a ≠ t`
  have hw' : ∀ i (h : i < wits.length) (w : ZFSet.{u}), w ∈ v →
      (ZSat D (upd (upd e t v) (wits[i]).1 w) (wits[i]).2 ↔ w = vn i) :=
    fun i h w hw => hwit i h (upd e t v) w (hD _ _ hv hw)
  have hb' : ∀ i (h : i < (β :: bads).length) (w : ZFSet.{u}), w ∈ v →
      (ZSat D (upd (upd e t v) c w) ((β :: bads)[i]) ↔ w = vn i) :=
    fun i h w hw => hbad i h (upd e t v) w (hD _ _ hv hw)
  constructor
  · rintro ⟨hE, hU⟩
    refine ⟨fun i hi => ?_, fun y hy => ?_⟩
    · have hi' : i < wits.length := hk ▸ hi
      obtain ⟨w, hw, hsat⟩ := hE _ (List.getElem_mem hi')
      rw [hw' i hi' w hw] at hsat
      exact hsat ▸ hw
    · have hy' := hU y hy
      rw [sat_negConj, List.forall_mem_iff_getElem] at hy'
      by_contra hno
      apply hy'
      · intro i hi hsat
        rw [hb' i hi y hy] at hsat
        exact hno ⟨i, hb ▸ hi, hsat⟩
  · rintro ⟨hall, hex⟩
    refine ⟨?_, fun y hy => ?_⟩
    · rw [List.forall_mem_iff_getElem]
      intro i hi
      exact ⟨vn i, hall i (hk ▸ hi), (hw' i hi _ (hall i (hk ▸ hi))).2 rfl⟩
    · rw [sat_negConj, List.forall_mem_iff_getElem]
      intro hnone
      obtain ⟨i, hi, rfl⟩ := hex y hy
      exact hnone i (hb ▸ hi) ((hb' i (hb ▸ hi) _ hy).2 rfl)

end Recipe

/-! ## `φ₀` and `φ₁` -/

section Small

variable {D : ZFSet.{u} → Prop}

/-- "is 0": `zF t inner = ∀inner ¬(inner ∈ t)`. -/
theorem char_zF (hD : Trans D) {t inner : ℕ} (h : t ≠ inner) :
    Char D (zF t inner) t 0 := by
  intro e v hv
  simp only [zF, ZSat, upd_same, upd_other h, vn]
  constructor
  · intro hall
    ext y
    simp only [notMem_empty, iff_false]
    intro hy
    exact hall y (hD _ _ hv hy) hy
  · rintro rfl y _ hy
    exact notMem_empty y hy

/-- The general "is 1" shape: `(∃u (u ∈ t)) ∧ ∀u' ∀w ¬(u' ∈ t ∧ w ∈ u')`.
`oneF t u w` is the case `u' = u`; `phi1` is `oneG 0 1 2 3`. -/
def oneG (t u u' w : ℕ) : Formula :=
  .conj
    (.neg (.all u (.neg (.mem u t))))
    (.all u' (.all w (.neg (.conj (.mem u' t) (.mem w u')))))

theorem oneF_eq (t u w : ℕ) : oneF t u w = oneG t u u w := rfl
theorem phi1_eq : phi1 = oneG 0 1 2 3 := rfl
theorem phi0_eq : phi0 = zF 0 1 := rfl

theorem char_oneG (hD : Trans D) {t u u' w : ℕ}
    (htu : t ≠ u) (htu' : t ≠ u') (htw : t ≠ w) (hu'w : u' ≠ w) :
    Char D (oneG t u u' w) t 1 := by
  intro e v hv
  simp only [oneG, ZSat, upd_same, upd_other htu, upd_other htu', upd_other htw,
    upd_other hu'w]
  rw [eq_vn_iff]
  constructor
  · rintro ⟨hne, hall⟩
    have hmem : ∀ y ∈ v, y = vn 0 := by
      intro y hy
      ext z
      simp only [vn, notMem_empty, iff_false]
      intro hz
      exact hall y (hD _ _ hv hy) z (hD _ _ (hD _ _ hv hy) hz) ⟨hy, hz⟩
    refine ⟨fun i hi => ?_, fun y hy => ⟨0, by omega, hmem y hy⟩⟩
    obtain rfl : i = 0 := by omega
    by_contra h0
    apply hne
    intro y _ hy
    exact h0 (hmem y hy ▸ hy)
  · rintro ⟨h0, h1⟩
    refine ⟨fun hall => hall _ (hD _ _ hv (h0 0 (by omega))) (h0 0 (by omega)), ?_⟩
    rintro y _ z _ ⟨hy, hz⟩
    obtain ⟨i, hi, rfl⟩ := h1 y hy
    obtain rfl : i = 0 := by omega
    simp [vn] at hz

theorem char_oneF (hD : Trans D) {t u w : ℕ} (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w) :
    Char D (oneF t u w) t 1 := by
  rw [oneF_eq]; exact char_oneG hD htu htu htw huw

end Small

/-! ## The helpers as `enumF` terms (`rfl`) -/

theorem twoF_eq (t a b c z1 o1 o2 cz co1 co2 : ℕ) :
    twoF t a b c z1 o1 o2 cz co1 co2
      = enumF t [(a, zF a z1), (b, oneF b o1 o2)] c (zF c cz) [oneF c co1 co2] := rfl

theorem threeF_eq (t : ℕ) :
    threeF t = enumF t
      [(6, zF 6 10), (7, oneF 7 11 12), (8, twoF 8 13 14 15 16 17 18 19 20 21)] 9
      (zF 9 22) [oneF 9 23 24, twoF 9 25 26 27 28 29 30 31 32 33] := rfl

theorem threeG_eq (t : ℕ) :
    threeG t = enumF t
      [(7, zF 7 11), (8, oneF 8 12 13), (9, twoF 9 14 15 16 17 18 19 20 21 22)] 10
      (zF 10 23) [oneF 10 24 25, twoF 10 26 27 28 29 30 31 32 33 34] := rfl

theorem fourF_eq (t : ℕ) :
    fourF t = enumF t
      [(35, zF 35 36), (37, oneF 37 38 39), (40, twoF 40 41 42 43 44 45 46 47 48 49),
        (3, threeG 3)] 4
      (zF 4 50) [oneF 4 51 52, twoF 4 53 54 55 56 57 58 59 60 61, threeG 4] := rfl

theorem fiveF_eq (t : ℕ) :
    fiveF t = enumF t
      [(100, zF 100 101), (102, oneF 102 103 104),
        (105, twoF 105 106 107 108 109 110 111 112 113 114), (5, threeG 5), (115, fourF 115)] 2
      (zF 2 116) [oneF 2 117 118, twoF 2 119 120 121 122 123 124 125 126 127, threeG 2,
        fourF 2] := rfl

theorem phi2_eq :
    phi2 = enumF 0 [(1, zF 1 4), (2, oneF 2 5 6)] 3 (zF 3 7) [oneF 3 8 9] := rfl

theorem phi3_eq :
    phi3 = enumF 0
      [(1, zF 1 5), (2, oneF 2 6 7), (3, twoF 3 8 9 10 11 12 13 14 15 16)] 4
      (zF 4 17) [oneF 4 18 19, twoF 4 20 21 22 23 24 25 26 27 28] := rfl

theorem phi4_eq :
    phi4 = enumF 0
      [(1, zF 1 34), (2, oneF 2 35 36), (3, twoF 3 37 38 39 40 41 42 43 44 45), (4, threeF 4)] 5
      (zF 5 46) [oneF 5 47 48, twoF 5 49 50 51 52 53 54 55 56 57, threeF 5] := rfl

theorem phi5_eq :
    phi5 = enumF 0
      [(1, zF 1 62), (2, oneF 2 63 64), (3, twoF 3 65 66 67 68 69 70 71 72 73), (4, threeG 4),
        (5, fourF 5)] 6
      (zF 6 74) [oneF 6 75 76, twoF 6 77 78 79 80 81 82 83 84 85, threeG 6, fourF 6] := rfl

theorem phi6_eq :
    phi6 = enumF 0
      [(1, zF 1 62), (2, oneF 2 63 64), (3, twoF 3 65 66 67 68 69 70 71 72 73), (4, threeG 4),
        (5, fourF 5), (7, fiveF 7)] 6
      (zF 6 74) [oneF 6 75 76, twoF 6 77 78 79 80 81 82 83 84 85, threeG 6, fourF 6,
        fiveF 6] := rfl

/-! ## Characterisations of the helpers -/

section Helpers

variable {D : ZFSet.{u} → Prop}

theorem char_twoF (hD : Trans D) {t a b c z1 o1 o2 cz co1 co2 : ℕ}
    (hta : t ≠ a) (htb : t ≠ b) (htc : t ≠ c) (haz : a ≠ z1)
    (hbo1 : b ≠ o1) (hbo2 : b ≠ o2) (ho12 : o1 ≠ o2)
    (hcz : c ≠ cz) (hco1 : c ≠ co1) (hco2 : c ≠ co2) (hco12 : co1 ≠ co2) :
    Char D (twoF t a b c z1 o1 o2 cz co1 co2) t 2 := by
  rw [twoF_eq]
  refine char_enumF hD t c _ _ _ 2 rfl rfl ?_ htc ?_ ?_
  · simp [hta, htb]
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD haz
    | 1, _ => exact char_oneF hD hbo1 hbo2 ho12
    | n + 2, h => simp only [List.length_cons, List.length_nil] at h; omega
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD hcz
    | 1, _ => exact char_oneF hD hco1 hco2 hco12
    | n + 2, h => simp only [List.length_cons, List.length_nil] at h; omega

theorem char_threeF (hD : Trans D) {t : ℕ} (ht : t < 6) : Char D (threeF t) t 3 := by
  rw [threeF_eq]
  refine char_enumF hD t 9 _ _ _ 3 rfl rfl ?_ (by omega) ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | 2, _ => exact char_twoF hD (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | n + 3, h => simp only [List.length_cons, List.length_nil] at h; omega
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | 2, _ => exact char_twoF hD (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | n + 3, h => simp only [List.length_cons, List.length_nil] at h; omega

theorem char_threeG (hD : Trans D) {t : ℕ} (ht : t < 7) : Char D (threeG t) t 3 := by
  rw [threeG_eq]
  refine char_enumF hD t 10 _ _ _ 3 rfl rfl ?_ (by omega) ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | 2, _ => exact char_twoF hD (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | n + 3, h => simp only [List.length_cons, List.length_nil] at h; omega
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | 2, _ => exact char_twoF hD (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | n + 3, h => simp only [List.length_cons, List.length_nil] at h; omega

/-- `fourF t` uses witness variables `35, 37, 40, 3` and exclusion variable `4`. -/
theorem char_fourF (hD : Trans D) {t : ℕ}
    (ht : t ≠ 35 ∧ t ≠ 37 ∧ t ≠ 40 ∧ t ≠ 3 ∧ t ≠ 4) : Char D (fourF t) t 4 := by
  rw [fourF_eq]
  refine char_enumF hD t 4 _ _ _ 4 rfl rfl ?_ ht.2.2.2.2 ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | 2, _ => exact char_twoF hD (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | 3, _ => exact char_threeG hD (by decide)
    | n + 4, h => simp only [List.length_cons, List.length_nil] at h; omega
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | 2, _ => exact char_twoF hD (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | 3, _ => exact char_threeG hD (by decide)
    | n + 4, h => simp only [List.length_cons, List.length_nil] at h; omega

/-- `fiveF t` uses witness variables `100, 102, 105, 5, 115` and exclusion
variable `2`. -/
theorem char_fiveF (hD : Trans D) {t : ℕ}
    (ht : t ≠ 100 ∧ t ≠ 102 ∧ t ≠ 105 ∧ t ≠ 5 ∧ t ≠ 115 ∧ t ≠ 2) :
    Char D (fiveF t) t 5 := by
  rw [fiveF_eq]
  refine char_enumF hD t 2 _ _ _ 5 rfl rfl ?_ ht.2.2.2.2.2 ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | 2, _ => exact char_twoF hD (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | 3, _ => exact char_threeG hD (by decide)
    | 4, _ => exact char_fourF hD (by decide)
    | n + 5, h => simp only [List.length_cons, List.length_nil] at h; omega
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | 2, _ => exact char_twoF hD (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | 3, _ => exact char_threeG hD (by decide)
    | 4, _ => exact char_fourF hD (by decide)
    | n + 5, h => simp only [List.length_cons, List.length_nil] at h; omega

end Helpers

/-! ## `φ₀`…`φ₆` characterise `0`…`6` -/

section Phi

variable {D : ZFSet.{u} → Prop}

theorem char_phi0 (hD : Trans D) : Char D phi0 0 0 := by
  rw [phi0_eq]; exact char_zF hD (by decide)

theorem char_phi1 (hD : Trans D) : Char D phi1 0 1 := by
  rw [phi1_eq]; exact char_oneG hD (by decide) (by decide) (by decide) (by decide)

theorem char_phi2 (hD : Trans D) : Char D phi2 0 2 := by
  rw [phi2_eq]
  refine char_enumF hD 0 3 _ _ _ 2 rfl rfl (by simp) (by decide) ?_ ?_
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | n + 2, h => simp only [List.length_cons, List.length_nil] at h; omega
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | n + 2, h => simp only [List.length_cons, List.length_nil] at h; omega

theorem char_phi3 (hD : Trans D) : Char D phi3 0 3 := by
  rw [phi3_eq]
  refine char_enumF hD 0 4 _ _ _ 3 rfl rfl (by simp) (by decide) ?_ ?_
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | 2, _ => exact char_twoF hD (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | n + 3, h => simp only [List.length_cons, List.length_nil] at h; omega
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | 2, _ => exact char_twoF hD (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | n + 3, h => simp only [List.length_cons, List.length_nil] at h; omega

theorem char_phi4 (hD : Trans D) : Char D phi4 0 4 := by
  rw [phi4_eq]
  refine char_enumF hD 0 5 _ _ _ 4 rfl rfl (by simp) (by decide) ?_ ?_
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | 2, _ => exact char_twoF hD (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | 3, _ => exact char_threeF hD (by decide)
    | n + 4, h => simp only [List.length_cons, List.length_nil] at h; omega
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | 2, _ => exact char_twoF hD (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | 3, _ => exact char_threeF hD (by decide)
    | n + 4, h => simp only [List.length_cons, List.length_nil] at h; omega

theorem char_phi5 (hD : Trans D) : Char D phi5 0 5 := by
  rw [phi5_eq]
  refine char_enumF hD 0 6 _ _ _ 5 rfl rfl (by simp) (by decide) ?_ ?_
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | 2, _ => exact char_twoF hD (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | 3, _ => exact char_threeG hD (by decide)
    | 4, _ => exact char_fourF hD (by decide)
    | n + 5, h => simp only [List.length_cons, List.length_nil] at h; omega
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | 2, _ => exact char_twoF hD (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | 3, _ => exact char_threeG hD (by decide)
    | 4, _ => exact char_fourF hD (by decide)
    | n + 5, h => simp only [List.length_cons, List.length_nil] at h; omega

theorem char_phi6 (hD : Trans D) : Char D phi6 0 6 := by
  rw [phi6_eq]
  refine char_enumF hD 0 6 _ _ _ 6 rfl rfl (by simp) (by decide) ?_ ?_
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | 2, _ => exact char_twoF hD (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | 3, _ => exact char_threeG hD (by decide)
    | 4, _ => exact char_fourF hD (by decide)
    | 5, _ => exact char_fiveF hD (by decide)
    | n + 6, h => simp only [List.length_cons, List.length_nil] at h; omega
  · intro i hi
    match i, hi with
    | 0, _ => exact char_zF hD (by decide)
    | 1, _ => exact char_oneF hD (by decide) (by decide) (by decide)
    | 2, _ => exact char_twoF hD (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | 3, _ => exact char_threeG hD (by decide)
    | 4, _ => exact char_fourF hD (by decide)
    | 5, _ => exact char_fiveF hD (by decide)
    | n + 6, h => simp only [List.length_cons, List.length_nil] at h; omega

/-- From `Char` at variable `0` to a statement about any assignment. -/
theorem names_of_char {φ : Formula} {k : ℕ} (h : Char D φ 0 k) (e : ZEnv.{u})
    (he : D (e 0)) : ZSat D e φ ↔ e 0 = vn k := by
  have := h e (e 0) he
  rwa [upd_self] at this

end Phi

/-! ## The two instances: `V_ω` and all of `ZFSet` -/

/-- The K-table formulas, indexed by `K`. -/
def phiK : ℕ → Formula
  | 0 => phi0 | 1 => phi1 | 2 => phi2 | 3 => phi3 | 4 => phi4 | 5 => phi5 | _ => phi6

theorem char_phiK {D : ZFSet.{u} → Prop} (hD : Trans D) (K : ℕ) (hK : K ≤ 6) :
    Char D (phiK K) 0 K := by
  match K, hK with
  | 0, _ => exact char_phi0 hD
  | 1, _ => exact char_phi1 hD
  | 2, _ => exact char_phi2 hD
  | 3, _ => exact char_phi3 hD
  | 4, _ => exact char_phi4 hD
  | 5, _ => exact char_phi5 hD
  | 6, _ => exact char_phi6 hD
  | n + 7, h => omega

/-- **In `V_ω`**, with `∈` and `=` read in `ZFSet` and quantifiers over `V_ω`:
for `K ≤ 6`, an element `x` of `V_ω` satisfies `φ_K` iff `x` is the von
Neumann natural `K`. -/
theorem phiK_names_in_Vω (K : ℕ) (hK : K ≤ 6) (e : ZEnv.{u})
    (he : e 0 ∈ V_ (Ordinal.omega0.{u})) :
    ZSat (fun x => x ∈ V_ (Ordinal.omega0.{u})) e (phiK K) ↔ e 0 = vn K :=
  names_of_char (char_phiK trans_Vω K hK) e he

/-- In `V_ω`, `φ_K` has exactly one solution, and it is `K`. -/
theorem phiK_unique_solution_in_Vω (K : ℕ) (hK : K ≤ 6) (e : ZEnv.{u}) :
    ∃! x, x ∈ V_ (Ordinal.omega0.{u}) ∧
      ZSat (fun x => x ∈ V_ (Ordinal.omega0.{u})) (upd e 0 x) (phiK K) := by
  refine ⟨vn K, ⟨vn_mem_Vω K, ?_⟩, ?_⟩
  · exact (char_phiK trans_Vω K hK e _ (vn_mem_Vω K)).2 rfl
  · rintro x ⟨hx, hsat⟩
    exact (char_phiK trans_Vω K hK e x hx).1 hsat

/-- **In `V`** (all of `ZFSet`, quantifiers unrestricted): `φ_K` holds of `x`
iff `x` is the von Neumann natural `K`. -/
theorem phiK_names_in_V (K : ℕ) (hK : K ≤ 6) (e : ZEnv.{u}) :
    ZSat (fun _ => True) e (phiK K) ↔ e 0 = vn K :=
  names_of_char (char_phiK trans_univ K hK) e trivial

end RayoZF
