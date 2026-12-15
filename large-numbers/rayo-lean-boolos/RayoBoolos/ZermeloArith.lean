/-
`RayoBoolos.ZermeloArith`: `+` and `·` on the naturals in pure `∈`, and a
translation of first-order arithmetic into pure `∈` over a good family
(`V_{ω+ω}`).

* `opF p u w`: `x_p` is the Kuratowski pair `(x_u, x_w)` (bounded).
* `bijF F X Y`: `x_F` is (the graph of) a bijection `x_X → x_Y`, as a set of
  Kuratowski pairs (bounded). `eqCardF X Y := ∃F bijF`.
* `addF a b c`: `a ⊆ c ∧ ∃D (D = c ∖ a ∧ |D| = |b|)`, i.e. `c = a + b` on
  naturals (`sat_addF`).
* `mulF a b c`: `∃P (P = a × b ∧ |c| = |P|)`, i.e. `c = a · b` (`sat_mulF`).
* `valF t env z`: "`x_z` is the value of the arithmetic term `t`", by
  recursion on `t`, with `Nat`-guarded witnesses for subterms.
* `trF φ env`: the translation of a `Foundation` arithmetic semiformula. Number
  quantifiers become `Nat`-guarded set quantifiers; a bounded `∀x < t` becomes
  `∃z (z = t ∧ Nat(z) ∧ ∀x ∈ z …)`. `sat_trF`: the translation is correct.

Everything here is `Σ₁`-shaped when the source is `Σ₁` (that is checked in
`ZermeloNaming.lean`); sizes play no role, since `NamingClass` asks for
`Σ₁` formulas only "at some size".
-/

module

public import RayoBoolos.ZermeloNumerals
public import Foundation.FirstOrder.Arithmetic.Basic.Hierarchy

@[expose] public section

namespace RayoBoolos.PureSet

open ZFSet BF

universe u

variable {U : ZFSet.{u} → Prop}

attribute [local instance] Classical.propDecidable

/-! ### Bounded quantifiers in a transitive family -/

lemma ball_U (hU : Good U) {x : ZFSet} (hx : U x) {P : ZFSet → Prop} :
    (∀ a, U a → a ∈ x → P a) ↔ ∀ a ∈ x, P a :=
  ⟨fun h a ha => h a (hU.trans _ _ hx ha) ha, fun h a _ ha => h a ha⟩

lemma bex_U (hU : Good U) {x : ZFSet} (hx : U x) {P : ZFSet → Prop} :
    (∃ a, U a ∧ a ∈ x ∧ P a) ↔ ∃ a ∈ x, P a :=
  ⟨fun ⟨a, _, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, hU.trans _ _ hx ha, ha, h⟩⟩

/-! ### Ordered pairs -/

/-- `x_s = {x_u}`. -/
def singF (s u : ℕ) : BF := and (mem u s) (bAll s (eq 0 (u + 1)))
/-- `x_d = {x_u, x_w}`. -/
def doubF (d u w : ℕ) : BF :=
  and (and (mem u d) (mem w d)) (bAll d (or (eq 0 (u + 1)) (eq 0 (w + 1))))
/-- `x_p = (x_u, x_w) = {{x_u}, {x_u, x_w}}`. -/
def opF (p u w : ℕ) : BF :=
  and (and (bEx p (singF 0 (u + 1))) (bEx p (doubF 0 (u + 1) (w + 1))))
    (bAll p (or (singF 0 (u + 1)) (doubF 0 (u + 1) (w + 1))))

lemma sat_singF (hU : Good U) {s u : ℕ} {σ : ℕ → ZFSet} (hs : U (σ s)) :
    Sat U (singF s u) σ ↔ σ s = {σ u} := by
  simp only [singF, sat_and, sat_mem, sat_bAll, sat_eq, zcons_zero, zcons_succ, ball_U hU hs]
  constructor
  · rintro ⟨h1, h2⟩
    ext z
    simp only [mem_singleton]
    exact ⟨h2 z, fun h => h ▸ h1⟩
  · intro h
    rw [h]
    simp

lemma sat_doubF (hU : Good U) {d u w : ℕ} {σ : ℕ → ZFSet} (hd : U (σ d)) :
    Sat U (doubF d u w) σ ↔ σ d = {σ u, σ w} := by
  simp only [doubF, sat_and, sat_mem, sat_bAll, sat_or, sat_eq, zcons_zero, zcons_succ,
    ball_U hU hd]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    ext z
    simp only [mem_pair]
    refine ⟨h3 z, ?_⟩
    rintro (rfl | rfl) <;> assumption
  · intro h
    rw [h]
    simp

lemma sat_opF (hU : Good U) {p u w : ℕ} {σ : ℕ → ZFSet} (hp : U (σ p)) :
    Sat U (opF p u w) σ ↔ σ p = pair (σ u) (σ w) := by
  have key : ∀ a, a ∈ σ p →
      (Sat U (singF 0 (u + 1)) (zcons a σ) ↔ a = {σ u}) ∧
      (Sat U (doubF 0 (u + 1) (w + 1)) (zcons a σ) ↔ a = {σ u, σ w}) := by
    intro a ha
    have haU := hU.trans _ _ hp ha
    exact ⟨sat_singF hU (σ := zcons a σ) haU, sat_doubF hU (σ := zcons a σ) haU⟩
  simp only [opF, sat_and, sat_bEx, sat_bAll, sat_or, ball_U hU hp, bex_U hU hp]
  rw [show (∃ a ∈ σ p, Sat U (singF 0 (u + 1)) (zcons a σ)) ↔ ∃ a ∈ σ p, a = {σ u} from
      exists_congr fun a => ⟨fun ⟨ha, h⟩ => ⟨ha, ((key a ha).1).mp h⟩,
        fun ⟨ha, h⟩ => ⟨ha, ((key a ha).1).mpr h⟩⟩,
    show (∃ a ∈ σ p, Sat U (doubF 0 (u + 1) (w + 1)) (zcons a σ)) ↔ ∃ a ∈ σ p, a = {σ u, σ w}
      from exists_congr fun a => ⟨fun ⟨ha, h⟩ => ⟨ha, ((key a ha).2).mp h⟩,
        fun ⟨ha, h⟩ => ⟨ha, ((key a ha).2).mpr h⟩⟩,
    show (∀ a ∈ σ p, Sat U (singF 0 (u + 1)) (zcons a σ) ∨
        Sat U (doubF 0 (u + 1) (w + 1)) (zcons a σ)) ↔ ∀ a ∈ σ p, a = {σ u} ∨ a = {σ u, σ w}
      from forall₂_congr fun a ha => or_congr (key a ha).1 (key a ha).2]
  constructor
  · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, h⟩
    ext z
    simp only [pair, mem_pair]
    exact ⟨h z, by rintro (rfl | rfl) <;> assumption⟩
  · intro h
    rw [h]
    simp [pair]

/-! ### Bijections and equal size -/

/-- `x_F` is a bijection from `x_X` onto `x_Y` (a set of Kuratowski pairs). -/
def bijF (F X Y : ℕ) : BF :=
  and (and (and
    -- ∀p ∈ F ∃u ∈ X ∃w ∈ Y  p = (u, w)
    (bAll F (bEx (X + 1) (bEx (Y + 2) (opF 2 1 0))))
    -- ∀u ∈ X ∃p ∈ F ∃w ∈ Y  p = (u, w)
    (bAll X (bEx (F + 1) (bEx (Y + 2) (opF 1 2 0)))))
    -- ∀w ∈ Y ∃p ∈ F ∃u ∈ X  p = (u, w)
    (bAll Y (bEx (F + 1) (bEx (X + 2) (opF 1 0 2)))))
    -- ∀p, q ∈ F ∀u, u' ∈ X ∀w, w' ∈ Y (p = (u,w) ∧ q = (u',w') ∧ (u = u' ∨ w = w') → p = q)
    -- w' = 0, u' = 1, w = 2, u = 3, q = 4, p = 5
    (bAll F (bAll (F + 1) (bAll (X + 2) (bAll (Y + 3) (bAll (X + 4) (bAll (Y + 5)
      (imp (and (and (opF 5 3 2) (opF 4 1 0)) (or (eq 3 1) (eq 2 0))) (eq 5 4))))))))

/-- The semantic content of `bijF`. -/
def BijS (F X Y : ZFSet) : Prop :=
  ((∀ p ∈ F, ∃ u ∈ X, ∃ w ∈ Y, p = pair u w) ∧
   (∀ u ∈ X, ∃ p ∈ F, ∃ w ∈ Y, p = pair u w)) ∧
  (∀ w ∈ Y, ∃ p ∈ F, ∃ u ∈ X, p = pair u w) ∧
  (∀ p ∈ F, ∀ q ∈ F, ∀ u ∈ X, ∀ w ∈ Y, ∀ u' ∈ X, ∀ w' ∈ Y,
    (p = pair u w ∧ q = pair u' w') ∧ (u = u' ∨ w = w') → p = q)

lemma sat_bijF (hU : Good U) {F X Y : ℕ} {σ : ℕ → ZFSet} (hF : U (σ F)) (hX : U (σ X))
    (hY : U (σ Y)) : Sat U (bijF F X Y) σ ↔ BijS (σ F) (σ X) (σ Y) := by
  have op : ∀ {p u w : ℕ} {τ : ℕ → ZFSet}, U (τ p) →
      (Sat U (opF p u w) τ ↔ τ p = pair (τ u) (τ w)) := fun h => sat_opF hU h
  have tF := fun {a} (h : a ∈ σ F) => hU.trans _ _ hF h
  have tX := fun {a} (h : a ∈ σ X) => hU.trans _ _ hX h
  have tY := fun {a} (h : a ∈ σ Y) => hU.trans _ _ hY h
  simp only [bijF, BijS, sat_and, sat_bAll, sat_bEx, sat_imp, sat_or, sat_eq, zcons_zero,
    zcons_succ]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨⟨fun p hp => ?_, fun u hu => ?_⟩, fun w hw => ?_, ?_⟩
    · obtain ⟨u, -, hux, w, -, hwy, h⟩ := h1 p (tF hp) hp
      have h' := (op (τ := zcons w (zcons u (zcons p σ))) (p := 2) (by simpa using tF hp)).mp h
      exact ⟨u, hux, w, hwy, by simpa using h'⟩
    · obtain ⟨p, -, hp, w, -, hwy, h⟩ := h2 u (tX hu) hu
      have h' := (op (τ := zcons w (zcons p (zcons u σ))) (p := 1) (by simpa using tF hp)).mp h
      exact ⟨p, hp, w, hwy, by simpa using h'⟩
    · obtain ⟨p, -, hp, u, -, hux, h⟩ := h3 w (tY hw) hw
      have h' := (op (τ := zcons u (zcons p (zcons w σ))) (p := 1) (by simpa using tF hp)).mp h
      exact ⟨p, hp, u, hux, by simpa using h'⟩
    · intro p hp q hq u hu w hw u' hu' w' hw' hh
      obtain ⟨⟨e1, e2⟩, e3⟩ := hh
      let τ := zcons w' (zcons u' (zcons w (zcons u (zcons q (zcons p σ)))))
      exact h4 p (tF hp) hp q (tF hq) hq u (tX hu) hu w (tY hw) hw u' (tX hu') hu' w' (tY hw') hw'
        ⟨⟨(op (τ := τ) (p := 5) (by simpa [τ] using tF hp)).mpr (by simpa [τ] using e1),
          (op (τ := τ) (p := 4) (by simpa [τ] using tF hq)).mpr (by simpa [τ] using e2)⟩,
          by simpa [τ] using e3⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨⟨fun p hpU hp => ?_, fun u huU hu => ?_⟩, fun w hwU hw => ?_⟩, ?_⟩
    · obtain ⟨u, hu, w, hw, h⟩ := h1 p hp
      exact ⟨u, tX hu, hu, w, tY hw, hw,
        (op (τ := zcons w (zcons u (zcons p σ))) (p := 2) (by simpa using hpU)).mpr
          (by simpa using h)⟩
    · obtain ⟨p, hp, w, hw, h⟩ := h2 u hu
      exact ⟨p, tF hp, hp, w, tY hw, hw,
        (op (τ := zcons w (zcons p (zcons u σ))) (p := 1) (by simpa using tF hp)).mpr
          (by simpa using h)⟩
    · obtain ⟨p, hp, u, hu, h⟩ := h3 w hw
      exact ⟨p, tF hp, hp, u, tX hu, hu,
        (op (τ := zcons u (zcons p (zcons w σ))) (p := 1) (by simpa using tF hp)).mpr
          (by simpa using h)⟩
    · intro p hpU hp q hqU hq u _ hu w _ hw u' _ hu' w' _ hw' hh
      obtain ⟨⟨e1, e2⟩, e3⟩ := hh
      let τ := zcons w' (zcons u' (zcons w (zcons u (zcons q (zcons p σ)))))
      have e1' := (op (τ := τ) (p := 5) (by simpa [τ] using hpU)).mp e1
      have e2' := (op (τ := τ) (p := 4) (by simpa [τ] using hqU)).mp e2
      exact h4 p hp q hq u hu w hw u' hu' w' hw'
        ⟨⟨by simpa [τ] using e1', by simpa [τ] using e2'⟩, by simpa [τ] using e3⟩

/-- If the members of `X` and `Y` are listed by finsets, a bijection in `U`
exists iff the finsets have the same size. -/
theorem exists_bijS_iff (hU : Good U) {X Y : ZFSet} (hX : U X) (hY : U Y)
    (A B : Finset ZFSet) (hA : ∀ z, z ∈ X ↔ z ∈ A) (hB : ∀ z, z ∈ Y ↔ z ∈ B) :
    (∃ F, U F ∧ BijS F X Y) ↔ A.card = B.card := by
  classical
  constructor
  · rintro ⟨F, -, ⟨h1, h2⟩, h3, h4⟩
    let f : ZFSet → ZFSet := fun u => if h : ∃ w ∈ Y, pair u w ∈ F then h.choose else ∅
    let g : ZFSet → ZFSet := fun w => if h : ∃ u ∈ X, pair u w ∈ F then h.choose else ∅
    have hf : ∀ u ∈ X, f u ∈ Y ∧ pair u (f u) ∈ F := by
      intro u hu
      have h : ∃ w ∈ Y, pair u w ∈ F := by
        obtain ⟨p, hp, w, hw, rfl⟩ := h2 u hu
        exact ⟨w, hw, hp⟩
      simp only [f, h, ↓reduceDIte]
      exact h.choose_spec
    have hg : ∀ w ∈ Y, g w ∈ X ∧ pair (g w) w ∈ F := by
      intro w hw
      have h : ∃ u ∈ X, pair u w ∈ F := by
        obtain ⟨p, hp, u, hu, rfl⟩ := h3 w hw
        exact ⟨u, hu, hp⟩
      simp only [g, h, ↓reduceDIte]
      exact h.choose_spec
    apply le_antisymm
    · apply Finset.card_le_card_of_injOn f
      · intro u hu
        have hu' := (hA u).mpr hu
        exact (hB _).mp (hf u hu').1
      · intro u hu u' hu' he
        have hu1 := (hA u).mpr hu
        have hu2 := (hA u').mpr hu'
        have := h4 _ (hf u hu1).2 _ (hf u' hu2).2 u hu1 (f u) (hf u hu1).1 u' hu2 (f u')
          (hf u' hu2).1 ⟨⟨rfl, rfl⟩, Or.inr he⟩
        exact (pair_inj.mp this).1
    · apply Finset.card_le_card_of_injOn g
      · intro w hw
        have hw' := (hB w).mpr hw
        exact (hA _).mp (hg w hw').1
      · intro w hw w' hw' he
        have hw1 := (hB w).mpr hw
        have hw2 := (hB w').mpr hw'
        have := h4 _ (hg w hw1).2 _ (hg w' hw2).2 (g w) (hg w hw1).1 w hw1 (g w')
          (hg w' hw2).1 w' hw2 ⟨⟨rfl, rfl⟩, Or.inl he⟩
        exact (pair_inj.mp this).2
  · intro hcard
    have hc : Fintype.card A = Fintype.card B := by simpa using hcard
    let e : A ≃ B := Fintype.equivOfCardEq hc
    let F : ZFSet := ZFSet.sep (fun z => ∃ a : A, z = pair a.1 (e a).1) (prod X Y)
    have hFU : U F := by
      apply hU.sub _ _ (hU.powerset _ (hU.powerset _ (hU.union _ _ hX hY)))
      intro z hz
      have h1 : z ∈ prod X Y := ZFSet.sep_subset hz
      simp only [prod, pairSep] at h1
      exact ZFSet.sep_subset h1
    have memF : ∀ z, z ∈ F ↔ ∃ a : A, z = pair a.1 (e a).1 := by
      intro z
      simp only [F, mem_sep, mem_prod]
      constructor
      · exact fun h => h.2
      · rintro ⟨a, rfl⟩
        exact ⟨⟨a.1, (hA _).mpr a.2, (e a).1, (hB _).mpr (e a).2, rfl⟩, a, rfl⟩
    refine ⟨F, hFU, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hp
      obtain ⟨a, rfl⟩ := (memF p).mp hp
      exact ⟨a.1, (hA _).mpr a.2, (e a).1, (hB _).mpr (e a).2, rfl⟩
    · intro u hu
      let a : A := ⟨u, (hA u).mp hu⟩
      exact ⟨pair u (e a).1, (memF _).mpr ⟨a, rfl⟩, (e a).1, (hB _).mpr (e a).2, rfl⟩
    · intro w hw
      let b : B := ⟨w, (hB w).mp hw⟩
      refine ⟨pair (e.symm b).1 w, (memF _).mpr ⟨e.symm b, ?_⟩, (e.symm b).1,
        (hA _).mpr (e.symm b).2, rfl⟩
      simp [b]
    · intro p hp q hq u _ w _ u' _ w' _ hh
      obtain ⟨⟨hp1, hq1⟩, h⟩ := hh
      obtain ⟨a, ha⟩ := (memF _).mp hp
      obtain ⟨a', ha'⟩ := (memF _).mp hq
      obtain ⟨hau, hew⟩ := pair_inj.mp (ha.symm.trans hp1)
      obtain ⟨hau', hew'⟩ := pair_inj.mp (ha'.symm.trans hq1)
      have : a = a' := by
        rcases h with h | h
        · exact Subtype.ext (hau.trans (h.trans hau'.symm))
        · exact e.injective (Subtype.ext (hew.trans (h.trans hew'.symm)))
      rw [ha, ha', this]

/-- `|x_X| = |x_Y|`: `∃F bijF(F, X, Y)`. -/
def eqCardF (X Y : ℕ) : BF := ex (bijF 0 (X + 1) (Y + 1))

lemma sat_eqCardF (hU : Good U) {X Y : ℕ} {σ : ℕ → ZFSet} (hX : U (σ X)) (hY : U (σ Y))
    (A B : Finset ZFSet) (hA : ∀ z, z ∈ σ X ↔ z ∈ A) (hB : ∀ z, z ∈ σ Y ↔ z ∈ B) :
    Sat U (eqCardF X Y) σ ↔ A.card = B.card := by
  rw [← exists_bijS_iff hU hX hY A B hA hB]
  simp only [eqCardF, sat_ex]
  exact exists_congr fun F => and_congr_right fun hF =>
    sat_bijF hU (σ := zcons F σ) hF (by simpa using hX) (by simpa using hY)

/-! ### Addition and multiplication on naturals -/

/-- `x_D = x_c ∖ x_a`. -/
def diffF (D c a : ℕ) : BF :=
  and (bAll D (and (mem 0 (c + 1)) (not (mem 0 (a + 1)))))
    (bAll c (imp (not (mem 0 (a + 1))) (mem 0 (D + 1))))

/-- `x_P = x_a × x_b`. -/
def prodF (P a b : ℕ) : BF :=
  and (bAll P (bEx (a + 1) (bEx (b + 2) (opF 2 1 0))))
    (bAll a (bAll (b + 1) (bEx (P + 2) (opF 0 2 1))))

/-- `x_c = x_a + x_b`, on naturals. -/
def addF (a b c : ℕ) : BF :=
  and (bAll a (mem 0 (c + 1))) (ex (and (diffF 0 (c + 1) (a + 1)) (eqCardF 0 (b + 1))))

/-- `x_c = x_a · x_b`, on naturals. -/
def mulF (a b c : ℕ) : BF := ex (and (prodF 0 (a + 1) (b + 1)) (eqCardF (c + 1) 0))

lemma vn_injective : Function.Injective vn := fun _ _ h => vn_inj h

lemma mem_vn_finset (k : ℕ) (z : ZFSet.{u}) :
    z ∈ vn k ↔ z ∈ ((Finset.range k).image vn : Finset ZFSet.{u}) := by
  classical
  simp [mem_vn, eq_comm]

lemma card_vn_finset (k : ℕ) : ((Finset.range k).image vn : Finset ZFSet.{u}).card = k := by
  classical
  rw [Finset.card_image_of_injective _ vn_injective, Finset.card_range]

theorem sat_addF (hU : Good U) {a b c : ℕ} {σ : ℕ → ZFSet} {i j k : ℕ} (ha : σ a = vn i)
    (hb : σ b = vn j) (hc : σ c = vn k) : Sat U (addF a b c) σ ↔ k = i + j := by
  classical
  have hcU : U (vn k) := hU.toClosed.vn k
  have hbU : U (vn j) := hU.toClosed.vn j
  have key : ∀ D, U D → (Sat U (diffF 0 (c + 1) (a + 1)) (zcons D σ) ↔
      ∀ z, z ∈ D ↔ z ∈ vn k ∧ z ∉ vn i) := by
    intro D hD
    simp only [diffF, sat_and, sat_bAll, sat_mem, sat_not, sat_imp, zcons_zero, zcons_succ,
      ha, hc, ball_U hU hD, ball_U hU hcU]
    constructor
    · rintro ⟨h1, h2⟩ z
      exact ⟨h1 z, fun ⟨hz1, hz2⟩ => h2 z hz1 hz2⟩
    · intro h
      exact ⟨fun z hz => (h z).mp hz, fun z hz1 hz2 => (h z).mpr ⟨hz1, hz2⟩⟩
  simp only [addF, sat_and, sat_bAll, sat_mem, sat_ex, zcons_zero, zcons_succ, ha, hc]
  rw [ball_U hU (hU.toClosed.vn i)]
  have hsub : (∀ z ∈ vn i, z ∈ vn k) ↔ i ≤ k := by
    constructor
    · intro h
      by_contra hik
      exact (lt_irrefl k) (vn_mem_vn.mp (h (vn k) (vn_mem_vn.mpr (by omega))))
    · intro h z hz
      obtain ⟨l, hl, rfl⟩ := mem_vn.mp hz
      exact vn_mem_vn.mpr (by omega)
  rw [hsub]
  have hD : ∀ D : ZFSet.{u}, (∀ z, z ∈ D ↔ z ∈ vn k ∧ z ∉ vn i) →
      ∀ z, z ∈ D ↔ z ∈ ((Finset.Ico i k).image vn : Finset ZFSet.{u}) := by
    intro D h z
    rw [h z]
    simp only [mem_vn, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨l, hl, rfl⟩, h2⟩
      refine ⟨l, ⟨?_, hl⟩, rfl⟩
      by_contra hli
      exact h2 ⟨l, by omega, rfl⟩
    · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨l, h2, rfl⟩, ?_⟩
      rintro ⟨l', hl', he⟩
      have := vn_inj he
      omega
  have hcardD : ((Finset.Ico i k).image vn : Finset ZFSet.{u}).card = k - i := by
    rw [Finset.card_image_of_injective _ vn_injective, Nat.card_Ico]
  constructor
  · rintro ⟨hik, D, hDU, hdiff, hcard⟩
    have hD' := hD D ((key D hDU).mp hdiff)
    rw [sat_eqCardF hU (X := 0) (Y := b + 1) (σ := zcons D σ) hDU (by simpa [hb] using hbU) _ _ hD'
      (fun z => by simpa only [zcons_succ, hb] using mem_vn_finset j z), hcardD, card_vn_finset] at hcard
    omega
  · intro hk
    refine ⟨by omega, ZFSet.sep (fun z => z ∉ vn i) (vn k), hU.sub _ _ hcU ZFSet.sep_subset,
      (key _ (hU.sub _ _ hcU ZFSet.sep_subset)).mpr (fun z => by simp), ?_⟩
    have hD' := hD (ZFSet.sep (fun z => z ∉ vn i) (vn k)) (fun z => by simp)
    rw [sat_eqCardF hU (X := 0) (Y := b + 1) (σ := zcons (ZFSet.sep (fun z => z ∉ vn i) (vn k)) σ)
      (hU.sub _ _ hcU (ZFSet.sep_subset : ZFSet.sep (fun z => z ∉ vn i) (vn k) ⊆ vn k))
      (by simpa [hb] using hbU) _ _ hD' (fun z => by simpa only [zcons_succ, hb] using mem_vn_finset j z), hcardD,
      card_vn_finset]
    omega

theorem sat_mulF (hU : Good U) {a b c : ℕ} {σ : ℕ → ZFSet} {i j k : ℕ} (ha : σ a = vn i)
    (hb : σ b = vn j) (hc : σ c = vn k) : Sat U (mulF a b c) σ ↔ k = i * j := by
  classical
  have hiU : U (vn i) := hU.toClosed.vn i
  have hjU : U (vn j) := hU.toClosed.vn j
  have hkU : U (vn k) := hU.toClosed.vn k
  let B : Finset ZFSet := ((Finset.range i) ×ˢ (Finset.range j)).image
    (fun q => pair (vn q.1) (vn q.2))
  have hBcard : B.card = i * j := by
    rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_range,
      Finset.card_range]
    intro q q' h
    obtain ⟨h1, h2⟩ := pair_inj.mp h
    exact Prod.ext (vn_inj h1) (vn_inj h2)
  have key : ∀ P, U P → (Sat U (prodF 0 (a + 1) (b + 1)) (zcons P σ) ↔
      ∀ z, z ∈ P ↔ z ∈ B) := by
    intro P hP
    have op : ∀ {p u w : ℕ} {τ : ℕ → ZFSet}, U (τ p) →
        (Sat U (opF p u w) τ ↔ τ p = pair (τ u) (τ w)) := fun h => sat_opF hU h
    simp only [prodF, sat_and, sat_bAll, sat_bEx, zcons_zero, zcons_succ, ha, hb]
    have hmemB : ∀ z, z ∈ B ↔ ∃ u ∈ vn i, ∃ w ∈ vn j, z = pair u w := by
      intro z
      simp only [B, Finset.mem_image, Finset.mem_product, Finset.mem_range, mem_vn]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact ⟨vn x, ⟨x, hx, rfl⟩, vn y, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    simp only [hmemB]
    constructor
    · rintro ⟨h1, h2⟩ z
      constructor
      · intro hz
        obtain ⟨u, huU, hu, w, hwU, hw, h⟩ := h1 z (hU.trans _ _ hP hz) hz
        exact ⟨u, hu, w, hw, (op (by simpa using hU.trans _ _ hP hz)).mp h⟩
      · rintro ⟨u, hu, w, hw, rfl⟩
        obtain ⟨p, hpU, hp, h⟩ := h2 u (hU.trans _ _ hiU hu) hu w (hU.trans _ _ hjU hw) hw
        have := (op (by simpa using hpU)).mp h
        simp at this
        rwa [← this]
    · intro h
      refine ⟨fun z hzU hz => ?_, fun u huU hu w hwU hw => ?_⟩
      · obtain ⟨u, hu, w, hw, he⟩ := (h z).mp hz
        exact ⟨u, hU.trans _ _ hiU hu, hu, w, hU.trans _ _ hjU hw, hw,
          (op (by simpa using hzU)).mpr (by simpa using he)⟩
      · have hm := (h (pair u w)).mpr ⟨u, hu, w, hw, rfl⟩
        exact ⟨pair u w, hU.trans _ _ hP hm, hm, (op (by simpa using hU.trans _ _ hP hm)).mpr
          (by simp)⟩
  simp only [mulF, sat_ex, sat_and]
  constructor
  · rintro ⟨P, hPU, hprod, hcard⟩
    have hP := (key P hPU).mp hprod
    rw [sat_eqCardF hU (X := c + 1) (Y := 0) (σ := zcons P σ) (by simpa [hc] using hkU) hPU _ _
      (fun z => by simpa only [zcons_succ, hc] using mem_vn_finset k z) hP, card_vn_finset, hBcard] at hcard
    exact hcard
  · intro hk
    have hPU : U (prod (vn i) (vn j)) := by
      apply hU.sub _ _ (hU.powerset _ (hU.powerset _ (hU.union _ _ hiU hjU)))
      intro z hz
      simp only [prod, pairSep] at hz
      exact ZFSet.sep_subset hz
    have hP : ∀ z, z ∈ prod (vn i) (vn j) ↔ z ∈ B := by
      intro z
      simp only [B, mem_prod, Finset.mem_image, Finset.mem_product, Finset.mem_range, mem_vn]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact ⟨vn x, ⟨x, hx, rfl⟩, vn y, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨prod (vn i) (vn j), hPU, (key _ hPU).mpr hP, ?_⟩
    rw [sat_eqCardF hU (X := c + 1) (Y := 0) (σ := zcons (prod (vn i) (vn j)) σ) (by simpa [hc] using hkU) hPU _ _
      (fun z => by simpa only [zcons_succ, hc] using mem_vn_finset k z) hP, card_vn_finset, hBcard, hk]

/-! ### Terms and formulas of arithmetic -/

open LO LO.FirstOrder LO.FirstOrder.Arithmetic

/-- Shift every entry of an index map by `k`. -/
def shiftE {n : ℕ} (env : Fin n → ℕ) (k : ℕ) : Fin n → ℕ := fun i => env i + k

/-- `valF t env z`: "`x_z` is the value of `t`", where the bound variable `i`
of `t` is the set variable `x_{env i}`. -/
def valF {n : ℕ} : Semiterm ℒₒᵣ Empty n → (Fin n → ℕ) → ℕ → BF
  | #x, env, z => eq z (env x)
  | &x, _, _ => x.elim
  | Semiterm.func Language.ORing.Func.zero _, _, z => zeroΔ z
  | Semiterm.func Language.ORing.Func.one _, _, z => oneΔ z
  | Semiterm.func Language.ORing.Func.add v, env, z =>
      ex (ex (and (and (and (natF 1) (natF 0))
        (and (valF (v 0) (shiftE env 2) 1) (valF (v 1) (shiftE env 2) 0))) (addF 1 0 (z + 2))))
  | Semiterm.func Language.ORing.Func.mul v, env, z =>
      ex (ex (and (and (and (natF 1) (natF 0))
        (and (valF (v 0) (shiftE env 2) 1) (valF (v 1) (shiftE env 2) 0))) (mulF 1 0 (z + 2))))

theorem sat_valF (hU : Good U) {n : ℕ} (t : Semiterm ℒₒᵣ Empty n) :
    ∀ (env : Fin n → ℕ) (z : ℕ) (σ : ℕ → ZFSet) (e : Fin n → ℕ),
      (∀ x, σ (env x) = vn (e x)) → ∀ k, σ z = vn k →
      (Sat U (valF t env z) σ ↔ k = t.val (M := ℕ) e Empty.elim) := by
  induction t with
  | bvar x =>
    intro env z σ e henv k hz
    simp only [valF, sat_eq, hz, henv, Semiterm.val_bvar]
    exact ⟨vn_inj, fun h => h ▸ rfl⟩
  | fvar x => exact x.elim
  | func f v ih =>
    intro env z σ e henv k hz
    have hzU : U (σ z) := by rw [hz]; exact hU.toClosed.vn k
    have hsh : ∀ (a b : ZFSet) i j, a = vn i → b = vn j →
        ∀ x, zcons b (zcons a σ) (shiftE env 2 x) = vn ((e x)) := by
      intro a b i j _ _ x
      simp [shiftE, henv]
    cases f with
    | zero =>
      simp only [valF]
      rw [sat_zeroΔ hU.toClosed z σ k hz]
      rfl
    | one =>
      simp only [valF]
      rw [sat_oneΔ hU.toClosed z σ k hz]
      rfl
    | add =>
      simp only [valF, sat_ex, sat_and]
      constructor
      · rintro ⟨a, haU, b, hbU, ⟨⟨hna, hnb⟩, h1, h2⟩, h3⟩
        obtain ⟨i, hi⟩ := (sat_natF hU 1 _ (by simpa using haU)).mp hna
        obtain ⟨j, hj⟩ := (sat_natF hU 0 _ (by simpa using hbU)).mp hnb
        simp only [zcons_zero, zcons_succ] at hi hj
        rw [ih 0 _ 1 _ e (hsh a b i j hi hj) i (by simpa using hi)] at h1
        rw [ih 1 _ 0 _ e (hsh a b i j hi hj) j (by simpa using hj)] at h2
        rw [sat_addF hU (i := i) (j := j) (k := k) (by simpa using hi) (by simpa using hj)
          (by simpa using hz)] at h3
        rw [h3, h1, h2]
        rfl
      · intro hk
        let i := (v 0).val (M := ℕ) e Empty.elim
        let j := (v 1).val (M := ℕ) e Empty.elim
        refine ⟨vn i, hU.toClosed.vn i, vn j, hU.toClosed.vn j,
          ⟨⟨(sat_natF hU 1 _ (by simpa using hU.toClosed.vn i)).mpr ⟨i, rfl⟩,
            (sat_natF hU 0 _ (by simpa using hU.toClosed.vn j)).mpr ⟨j, rfl⟩⟩, ?_, ?_⟩, ?_⟩
        · exact (ih 0 _ 1 _ e (hsh _ _ i j rfl rfl) i rfl).mpr rfl
        · exact (ih 1 _ 0 _ e (hsh _ _ i j rfl rfl) j rfl).mpr rfl
        · rw [sat_addF hU (a := 1) (b := 0) (c := z + 2) (σ := zcons (vn j) (zcons (vn i) σ))
            (i := i) (j := j) (k := k) rfl rfl (by simpa using hz)]
          rw [hk]; rfl
    | mul =>
      simp only [valF, sat_ex, sat_and]
      constructor
      · rintro ⟨a, haU, b, hbU, ⟨⟨hna, hnb⟩, h1, h2⟩, h3⟩
        obtain ⟨i, hi⟩ := (sat_natF hU 1 _ (by simpa using haU)).mp hna
        obtain ⟨j, hj⟩ := (sat_natF hU 0 _ (by simpa using hbU)).mp hnb
        simp only [zcons_zero, zcons_succ] at hi hj
        rw [ih 0 _ 1 _ e (hsh a b i j hi hj) i (by simpa using hi)] at h1
        rw [ih 1 _ 0 _ e (hsh a b i j hi hj) j (by simpa using hj)] at h2
        rw [sat_mulF hU (i := i) (j := j) (k := k) (by simpa using hi) (by simpa using hj)
          (by simpa using hz)] at h3
        rw [h3, h1, h2]
        rfl
      · intro hk
        let i := (v 0).val (M := ℕ) e Empty.elim
        let j := (v 1).val (M := ℕ) e Empty.elim
        refine ⟨vn i, hU.toClosed.vn i, vn j, hU.toClosed.vn j,
          ⟨⟨(sat_natF hU 1 _ (by simpa using hU.toClosed.vn i)).mpr ⟨i, rfl⟩,
            (sat_natF hU 0 _ (by simpa using hU.toClosed.vn j)).mpr ⟨j, rfl⟩⟩, ?_, ?_⟩, ?_⟩
        · exact (ih 0 _ 1 _ e (hsh _ _ i j rfl rfl) i rfl).mpr rfl
        · exact (ih 1 _ 0 _ e (hsh _ _ i j rfl rfl) j rfl).mpr rfl
        · rw [sat_mulF hU (a := 1) (b := 0) (c := z + 2) (σ := zcons (vn j) (zcons (vn i) σ))
            (i := i) (j := j) (k := k) rfl rfl (by simpa using hz)]
          rw [hk]; rfl

/-- `∃a ∃b (Nat a ∧ Nat b ∧ a = t₁ ∧ b = t₂ ∧ R(a, b))`, `R` on indices `1, 0`. -/
def twoF {n : ℕ} (t₁ t₂ : Semiterm ℒₒᵣ Empty n) (env : Fin n → ℕ) (R : BF) : BF :=
  ex (ex (and (and (and (natF 1) (natF 0))
    (and (valF t₁ (shiftE env 2) 1) (valF t₂ (shiftE env 2) 0))) R))

lemma sat_twoF (hU : Good U) {n : ℕ} (t₁ t₂ : Semiterm ℒₒᵣ Empty n) (env : Fin n → ℕ)
    (R : BF) (P : ℕ → ℕ → Prop)
    (hR : ∀ (τ : ℕ → ZFSet) i j, τ 1 = vn i → τ 0 = vn j → (Sat U R τ ↔ P i j))
    (σ : ℕ → ZFSet) (e : Fin n → ℕ) (henv : ∀ x, σ (env x) = vn (e x)) :
    Sat U (twoF t₁ t₂ env R) σ ↔
      P (t₁.val (M := ℕ) e Empty.elim) (t₂.val (M := ℕ) e Empty.elim) := by
  have hsh : ∀ (a b : ZFSet) x, zcons b (zcons a σ) (shiftE env 2 x) = vn (e x) := by
    intro a b x
    simp [shiftE, henv]
  simp only [twoF, sat_ex, sat_and]
  constructor
  · rintro ⟨a, haU, b, hbU, ⟨⟨hna, hnb⟩, h1, h2⟩, h3⟩
    obtain ⟨i, hi⟩ := (sat_natF hU 1 _ (by simpa using haU)).mp hna
    obtain ⟨j, hj⟩ := (sat_natF hU 0 _ (by simpa using hbU)).mp hnb
    rw [sat_valF hU t₁ _ 1 _ e (hsh a b) i hi] at h1
    rw [sat_valF hU t₂ _ 0 _ e (hsh a b) j hj] at h2
    rw [hR _ i j hi hj, h1, h2] at h3
    exact h3
  · intro hP
    let i := t₁.val (M := ℕ) e Empty.elim
    let j := t₂.val (M := ℕ) e Empty.elim
    refine ⟨vn i, hU.toClosed.vn i, vn j, hU.toClosed.vn j,
      ⟨⟨(sat_natF hU 1 _ (by simpa using hU.toClosed.vn i)).mpr ⟨i, rfl⟩,
        (sat_natF hU 0 _ (by simpa using hU.toClosed.vn j)).mpr ⟨j, rfl⟩⟩,
        (sat_valF hU t₁ _ 1 _ e (hsh _ _) i rfl).mpr rfl,
        (sat_valF hU t₂ _ 0 _ e (hsh _ _) j rfl).mpr rfl⟩, (hR _ i j rfl rfl).mpr hP⟩

/-- `0 :> shiftE env k`: a new variable at index `0` in front. -/
def consE {n : ℕ} (env : Fin n → ℕ) (k : ℕ) : Fin (n + 1) → ℕ := (0 : ℕ) :> shiftE env k

/-- **The translation of arithmetic into pure `∈`.** The bound variable `i`
of `φ` is the set variable `x_{env i}`. -/
noncomputable def trF {n : ℕ} : ArithmeticSemisentence n → (Fin n → ℕ) → BF
  | .verum, _ => eq 0 0
  | .falsum, _ => not (eq 0 0)
  | .rel Language.ORing.Rel.eq v, env => twoF (v 0) (v 1) env (eq 1 0)
  | .rel Language.ORing.Rel.lt v, env => twoF (v 0) (v 1) env (mem 1 0)
  | .nrel Language.ORing.Rel.eq v, env => twoF (v 0) (v 1) env (not (eq 1 0))
  | .nrel Language.ORing.Rel.lt v, env => twoF (v 0) (v 1) env (not (mem 1 0))
  | .and φ ψ, env => and (trF φ env) (trF ψ env)
  | .or φ ψ, env => or (trF φ env) (trF ψ env)
  | .all φ, env =>
    open Classical in
    if h : ∃ (t : Semiterm ℒₒᵣ Empty (n + 1)) (ψ : ArithmeticSemisentence (n + 1)),
        t.Positive ∧ (∀¹[“x. x < !!t”] ψ) = Semiformula.all φ then
      -- `∃z (z = t ∧ Nat(z) ∧ ∀y ∈ z φ)`
      ex (and (valF h.choose (consE env 1) 0) (and (natF 0) (bAll 0 (trF φ (consE env 2)))))
    else all (imp (natF 0) (trF φ (consE env 1)))
  | .exs φ, env => ex (and (natF 0) (trF φ (consE env 1)))

lemma trF_ball_def {n : ℕ} (φ : ArithmeticSemisentence (n + 1)) (env : Fin n → ℕ) :
    trF (Semiformula.all φ) env =
      open Classical in
      if h : ∃ (t : Semiterm ℒₒᵣ Empty (n + 1)) (ψ : ArithmeticSemisentence (n + 1)),
        t.Positive ∧ (∀¹[“x. x < !!t”] ψ) = Semiformula.all φ then
      ex (and (valF h.choose (consE env 1) 0) (and (natF 0) (bAll 0 (trF φ (consE env 2)))))
    else all (imp (natF 0) (trF φ (consE env 1))) := by
  rw [trF]

lemma consE_spec {n : ℕ} {env : Fin n → ℕ} {σ : ℕ → ZFSet} {e : Fin n → ℕ}
    (henv : ∀ x, σ (env x) = vn (e x)) (a : ℕ) (y : ZFSet) (hy : y = vn a) :
    ∀ x, zcons y σ (consE env 1 x) = vn ((a :> e) x) := by
  intro x
  cases x using Fin.cases with
  | zero => simp [consE, hy]
  | succ x => simp [consE, shiftE, henv]

lemma consE2_spec {n : ℕ} {env : Fin n → ℕ} {σ : ℕ → ZFSet} {e : Fin n → ℕ}
    (henv : ∀ x, σ (env x) = vn (e x)) (a : ℕ) (y z : ZFSet) (hy : y = vn a) :
    ∀ x, zcons y (zcons z σ) (consE env 2 x) = vn ((a :> e) x) := by
  intro x
  cases x using Fin.cases with
  | zero => simp [consE, hy]
  | succ x => simp [consE, shiftE, henv]

/-- **The translation is correct.** -/
theorem sat_trF (hU : Good U) {n : ℕ} (φ : ArithmeticSemisentence n) :
    ∀ (env : Fin n → ℕ) (σ : ℕ → ZFSet) (e : Fin n → ℕ), (∀ x, σ (env x) = vn (e x)) →
      (Sat U (trF φ env) σ ↔ φ.Evalb (M := ℕ) e) := by
  induction φ with
  | verum => intro env σ e _; show _ ↔ Semiformula.Evalb e ⊤; simp [trF]
  | falsum => intro env σ e _; show _ ↔ Semiformula.Evalb e ⊥; simp [trF]
  | rel r v =>
    intro env σ e henv
    cases r with
    | eq =>
      rw [trF, sat_twoF hU _ _ env _ (fun i j => i = j)
        (fun τ i j h1 h0 => by simp only [sat_eq, h1, h0]; exact ⟨vn_inj, fun h => h ▸ rfl⟩)
        σ e henv]
      simp [Semiformula.eval_rel, Structure.rel]
    | lt =>
      rw [trF, sat_twoF hU _ _ env _ (fun i j => i < j)
        (fun τ i j h1 h0 => by simp only [sat_mem, h1, h0]; exact vn_mem_vn) σ e henv]
      simp [Semiformula.eval_rel, Structure.rel]
  | nrel r v =>
    intro env σ e henv
    cases r with
    | eq =>
      rw [trF, sat_twoF hU _ _ env _ (fun i j => i ≠ j)
        (fun τ i j h1 h0 => by
          simp only [sat_not, sat_eq, h1, h0]; exact not_congr ⟨vn_inj, fun h => h ▸ rfl⟩)
        σ e henv]
      simp [Semiformula.eval_nrel, Structure.rel]
    | lt =>
      rw [trF, sat_twoF hU _ _ env _ (fun i j => ¬ i < j)
        (fun τ i j h1 h0 => by simp only [sat_not, sat_mem, h1, h0]; exact not_congr vn_mem_vn)
        σ e henv]
      simp [Semiformula.eval_nrel, Structure.rel]
  | and φ ψ ih1 ih2 =>
    intro env σ e henv
    show _ ↔ Semiformula.Evalb e (φ ⋏ ψ)
    simp [trF, ih1 env σ e henv, ih2 env σ e henv]
  | or φ ψ ih1 ih2 =>
    intro env σ e henv
    show _ ↔ Semiformula.Evalb e (φ ⋎ ψ)
    simp [trF, ih1 env σ e henv, ih2 env σ e henv]
  | exs φ ih =>
    intro env σ e henv
    simp only [trF, sat_ex, sat_and]
    constructor
    · rintro ⟨a, haU, hn, h⟩
      obtain ⟨y, hy⟩ := (sat_natF hU 0 _ (by simpa using haU)).mp hn
      simp only [zcons_zero] at hy
      exact ⟨y, (ih _ _ _ (consE_spec henv y a hy)).mp h⟩
    · rintro ⟨y, h⟩
      refine ⟨vn y, hU.toClosed.vn y, (sat_natF hU 0 _ (by simpa using hU.toClosed.vn y)).mpr
        ⟨y, rfl⟩, (ih _ _ _ (consE_spec henv y _ rfl)).mpr h⟩
  | all φ ih =>
    intro env σ e henv
    rw [trF_ball_def]
    split_ifs with hb
    · -- bounded
      obtain ⟨ψ, hpos, hφ⟩ := hb.choose_spec
      set t := hb.choose with ht
      clear_value t
      obtain ⟨t', rfl⟩ := Rew.positive_iff.mp hpos
      have hφ' : φ = (“x. x < !!(Rew.bShift t')” 🡒 ψ) := by
        have := hφ
        simp only [LO.FirstOrder.ball] at this
        exact (Semiformula.all.inj this).symm
      have hval : ∀ (a : ℕ) (z : ZFSet), z = vn a →
          (Sat U (valF (Rew.bShift t') (consE env 1) 0) (zcons z σ) ↔
            a = t'.val (M := ℕ) e Empty.elim) := by
        intro a z hz
        rw [sat_valF hU _ _ 0 _ (a :> e) (consE_spec henv a z hz) a (by simpa using hz)]
        simp
      simp only [sat_ex, sat_and, sat_bAll]
      constructor
      · rintro ⟨z, hzU, hv, hn, h⟩ x
        obtain ⟨T, hT⟩ := (sat_natF hU 0 _ (by simpa using hzU)).mp hn
        simp only [zcons_zero] at hT
        have hTv := (hval T z hT).mp hv
        by_cases hx : x < T
        · have := h (vn x) (hU.toClosed.vn x) (by simpa [hT] using vn_mem_vn.mpr hx)
          exact (ih _ _ _ (consE2_spec henv x _ z rfl)).mp this
        · have hx' : ¬ x < t'.val (M := ℕ) e Empty.elim := hTv ▸ hx
          change Semiformula.Evalb (x :> e) φ
          rw [hφ']
          simp [hx']
      · intro h
        let T := t'.val (M := ℕ) e Empty.elim
        refine ⟨vn T, hU.toClosed.vn T, (hval T _ rfl).mpr rfl,
          (sat_natF hU 0 _ (by simpa using hU.toClosed.vn T)).mpr ⟨T, rfl⟩, ?_⟩
        intro y _ hy
        obtain ⟨x, -, rfl⟩ := mem_vn.mp (by simpa using hy)
        exact (ih _ _ _ (consE2_spec henv x _ _ rfl)).mpr (h x)
    · simp only [sat_all, sat_imp]
      constructor
      · intro h x
        exact (ih _ _ _ (consE_spec henv x _ rfl)).mp (h (vn x) (hU.toClosed.vn x)
          ((sat_natF hU 0 _ (by simpa using hU.toClosed.vn x)).mpr ⟨x, rfl⟩))
      · intro h a haU hn
        obtain ⟨x, hx⟩ := (sat_natF hU 0 _ (by simpa using haU)).mp hn
        simp only [zcons_zero] at hx
        exact (ih _ _ _ (consE_spec henv x a hx)).mpr (h x)

end RayoBoolos.PureSet
