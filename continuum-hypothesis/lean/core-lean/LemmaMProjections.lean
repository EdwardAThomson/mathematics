/-!
# The projection lemmas behind Lemma M (ℵ_{ω+1} route)

A dependency-free Lean check of the order-theoretic part of
`large-numbers/LEMMA-M-ALEPH-OMEGA-PLUS-ONE.md`:

* §1.4: the stage-0 order `≤_S` on `R × 𝐏` is a preorder, and the
  coordinate below `q(t) = 0` carries no information;
* Lemma 1.1(i): `(q, p) ↦ q` is a projection `S → R`;
* **Lemma 2.1**: the identity `R × 𝐏 → S` (product order on the left) is a
  projection;
* **Lemma 2.2**: for `q₀(t₀) = 0`, the map `σ(q, p) = (q, p ∪ {t₀ ↦ 1})`
  from `(R↾q₀) × 𝐏^{(t₀)}` to `S↾(q₀, 1)` is a projection;
* the order-theoretic core of the projection lemma (preimages of dense
  sets under a projection are dense).

## What is abstracted, and the one named hypothesis

The nodes `N` are an arbitrary type. Each `P t` is an arbitrary preorder
with a top element `one t`. An `R`-condition is a partial function
`N → Option Bool` (`some false` means `t ∉ Z`), and the countability of
its domain is an arbitrary predicate `RLegal`. The supports of `𝐏` are an
arbitrary predicate `PLegal` on functions `(t : N) → P t`.

The note's paper argument that the patched condition `p″` is still in `𝐏`
("`q′⁻¹(0)` is countable, so `p″` adds at most countably many coordinates
to each support of `p′`") is **not** proved here. It enters as the
explicit hypothesis `PatchLegal` below, together with the trivial
`RLegal ∅` and `PLegal 1`. Nothing about forcing, genericity, countable
closure, supports, `L`, or Suslin trees is formalized.

`𝐏^{(t₀)}` is modelled as functions on `{t // t ≠ t₀}` whose extension by
`one t₀` is legal in `𝐏`, i.e. the subproduct with coordinate `t₀` removed.
-/

set_option autoImplicit false

namespace LemmaMProjections

universe u v w

/-! ## Projections between preorders given by explicit relations -/

/-- `f : α → β` is a projection: order preserving, sends top to top, and
anything below `f a` is above the image of something below `a`. -/
structure IsProjection {α : Type u} {β : Type v}
    (leA : α → α → Prop) (leB : β → β → Prop) (topA : α) (topB : β)
    (f : α → β) : Prop where
  mono : ∀ ⦃a a'⦄, leA a' a → leB (f a') (f a)
  top : f topA = topB
  lift : ∀ (a : α) (b : β), leB b (f a) → ∃ a', leA a' a ∧ leB (f a') b

/-- Order-theoretic core of the projection lemma: the pull-back of a dense
set along a projection is dense. (Together with upward closure this is
what makes the image of a generic filter generic.) -/
theorem IsProjection.dense_preimage {α : Type u} {β : Type v}
    {leA : α → α → Prop} {leB : β → β → Prop} {topA : α} {topB : β}
    {f : α → β} (hf : IsProjection leA leB topA topB f)
    (D : β → Prop) (hD : ∀ b, ∃ d, D d ∧ leB d b) :
    ∀ a, ∃ a', leA a' a ∧ ∃ d, D d ∧ leB (f a') d := by
  intro a
  obtain ⟨d, hd, hdle⟩ := hD (f a)
  obtain ⟨a', ha', hfa'⟩ := hf.lift a d hdle
  exact ⟨a', ha', d, hd, hfa'⟩

/-- Projections compose. -/
theorem IsProjection.comp {α : Type u} {β : Type v} {γ : Type w}
    {leA : α → α → Prop} {leB : β → β → Prop} {leC : γ → γ → Prop}
    {topA : α} {topB : β} {topC : γ} {f : α → β} {g : β → γ}
    (transC : ∀ ⦃x y z⦄, leC x y → leC y z → leC x z)
    (hf : IsProjection leA leB topA topB f)
    (hg : IsProjection leB leC topB topC g) :
    IsProjection leA leC topA topC (fun a => g (f a)) where
  mono := fun _ _ h => hg.mono (hf.mono h)
  top := by simp only [hf.top, hg.top]
  lift := by
    intro a c hc
    obtain ⟨b', hb', hgb'⟩ := hg.lift (f a) c hc
    obtain ⟨a', ha', hfa'⟩ := hf.lift a b' hb'
    exact ⟨a', ha', transC (hg.mono hfa') hgb'⟩

/-! ## The setting -/

/-- The data of stage 0: nodes, the posets `P t`, and the legality
(support) predicates. -/
structure Setting where
  N : Type u
  P : N → Type u
  le : (t : N) → P t → P t → Prop
  one : (t : N) → P t
  le_refl : ∀ t (x : P t), le t x x
  le_trans : ∀ t (x y z : P t), le t x y → le t y z → le t x z
  le_one : ∀ t (x : P t), le t x (one t)
  /-- `q` has countable domain (abstract). -/
  RLegal : (N → Option Bool) → Prop
  /-- `p` has legal supports (abstract). -/
  PLegal : ((t : N) → P t) → Prop

namespace Setting

variable (X : Setting.{u})

abbrev RCond := X.N → Option Bool
abbrev PCond := (t : X.N) → X.P t

/-- `q′ ⊇ q`. -/
def rle (q' q : X.RCond) : Prop := ∀ t b, q t = some b → q' t = some b

/-- `q` says `t ∉ Z`. -/
def Off (q : X.RCond) (t : X.N) : Prop := q t = some false

/-- Product order on `𝐏`. -/
def ple (p' p : X.PCond) : Prop := ∀ t, X.le t (p' t) (p t)

/-- The stage-0 order of §1.4:
`(q′,p′) ≤_S (q,p) ⇔ q′ ⊇ q ∧ ∀ t (q′(t) = 0 ∨ p′_t ≤ p_t)`. -/
def sle (x' x : X.RCond × X.PCond) : Prop :=
  X.rle x'.1 x.1 ∧ ∀ t, X.Off x'.1 t ∨ X.le t (x'.2 t) (x.2 t)

/-- Product order on `R × 𝐏`. -/
def xle (x' x : X.RCond × X.PCond) : Prop :=
  X.rle x'.1 x.1 ∧ X.ple x'.2 x.2

/-- Keep `p` where `q′` says `t ∉ Z`, keep `p′` elsewhere (the `p″` of the
proof of Lemma 2.1). -/
def patch (q' : X.RCond) (p' p : X.PCond) : X.PCond :=
  fun t => if q' t = some false then p t else p' t

def rtop : X.RCond := fun _ => none
def ptop : X.PCond := fun t => X.one t

/-- **Named hypothesis (not proved here).** Patching a legal `p′` with a
legal `p` along the `0`-set of a legal `q′` is legal. On paper: `q′⁻¹(0)`
is countable, so `p″` adds at most countably many coordinates to each
support of `p′`. -/
def PatchLegal : Prop :=
  ∀ q' p' p, X.RLegal q' → X.PLegal p' → X.PLegal p → X.PLegal (X.patch q' p' p)

/-- Trivial legality facts: the empty condition and the top of `𝐏`. -/
def TopLegal : Prop := X.RLegal X.rtop ∧ X.PLegal X.ptop

/-! ### Basic order facts -/

theorem rle_refl (q : X.RCond) : X.rle q q := fun _ _ h => h

theorem rle_trans {a b c : X.RCond} (h₁ : X.rle a b) (h₂ : X.rle b c) :
    X.rle a c := fun t v h => h₁ t v (h₂ t v h)

theorem rle_rtop (q : X.RCond) : X.rle q X.rtop := by
  intro t b h
  simp [rtop] at h

theorem off_of_rle {q' q : X.RCond} {t : X.N} (h : X.rle q' q)
    (ht : X.Off q t) : X.Off q' t := h t false ht

theorem sle_refl (x : X.RCond × X.PCond) : X.sle x x :=
  ⟨X.rle_refl x.1, fun t => Or.inr (X.le_refl t (x.2 t))⟩

/-- §1.4: `≤_S` is transitive (so a preorder). -/
theorem sle_trans {x y z : X.RCond × X.PCond}
    (h₁ : X.sle x y) (h₂ : X.sle y z) : X.sle x z := by
  refine ⟨X.rle_trans h₁.1 h₂.1, fun t => ?_⟩
  rcases h₁.2 t with hx | hxy
  · exact Or.inl hx
  · rcases h₂.2 t with hy | hyz
    · exact Or.inl (X.off_of_rle h₁.1 hy)
    · exact Or.inr (X.le_trans t _ _ _ hxy hyz)

theorem xle_trans {x y z : X.RCond × X.PCond}
    (h₁ : X.xle x y) (h₂ : X.xle y z) : X.xle x z :=
  ⟨X.rle_trans h₁.1 h₂.1, fun t => X.le_trans t _ _ _ (h₁.2 t) (h₂.2 t)⟩

/-- The product order implies the `S` order. -/
theorem sle_of_xle {x' x : X.RCond × X.PCond} (h : X.xle x' x) : X.sle x' x :=
  ⟨h.1, fun t => Or.inr (h.2 t)⟩

/-- §1.4 remark: below `q(t) = 0`, changing `p_t` gives an equivalent
condition. -/
theorem off_coordinate_free (q : X.RCond) (p r : X.PCond) (t₀ : X.N)
    (ht : X.Off q t₀) (hr : ∀ t, t ≠ t₀ → r t = p t) :
    X.sle (q, r) (q, p) ∧ X.sle (q, p) (q, r) := by
  constructor
  · refine ⟨X.rle_refl q, fun t => ?_⟩
    by_cases h : t = t₀
    · subst h; exact Or.inl ht
    · exact Or.inr (by simp only [hr t h]; exact X.le_refl t (p t))
  · refine ⟨X.rle_refl q, fun t => ?_⟩
    by_cases h : t = t₀
    · subst h; exact Or.inl ht
    · exact Or.inr (by simp only [hr t h]; exact X.le_refl t (p t))

/-! ### The posets as subtypes of legal conditions -/

def Legal (x : X.RCond × X.PCond) : Prop := X.RLegal x.1 ∧ X.PLegal x.2

/-- Conditions of `S` (and of `R × 𝐏`: same underlying set). -/
abbrev SCond := {x : X.RCond × X.PCond // X.Legal x}
abbrev RC := {q : X.RCond // X.RLegal q}

def stop (hT : X.TopLegal) : X.SCond := ⟨(X.rtop, X.ptop), hT⟩
def rctop (hT : X.TopLegal) : X.RC := ⟨X.rtop, hT.1⟩

def sleC (a b : X.SCond) : Prop := X.sle a.1 b.1
def xleC (a b : X.SCond) : Prop := X.xle a.1 b.1
def rleC (a b : X.RC) : Prop := X.rle a.1 b.1

/-! ### Lemma 1.1(i): `(q,p) ↦ q` is a projection `S → R` -/

theorem lemma_1_1_i (hT : X.TopLegal) :
    IsProjection X.sleC X.rleC (X.stop hT) (X.rctop hT)
      (fun x => ⟨x.1.1, x.2.1⟩) where
  mono := fun _ _ h => h.1
  top := rfl
  lift := by
    intro x q hq
    refine ⟨⟨(q.1, x.1.2), q.2, x.2.2⟩, ?_, X.rle_refl q.1⟩
    exact ⟨hq, fun t => Or.inr (X.le_refl t _)⟩

/-! ### Lemma 2.1: the identity `R × 𝐏 → S` is a projection -/

theorem lemma_2_1 (hT : X.TopLegal) (hPatch : X.PatchLegal) :
    IsProjection X.xleC X.sleC (X.stop hT) (X.stop hT) id where
  mono := fun _ _ h => X.sle_of_xle h
  top := rfl
  lift := by
    intro x y hy
    -- y = (q′, p′) ≤_S x = (q, p); take p″ = patch q′ p′ p.
    let p'' := X.patch y.1.1 y.1.2 x.1.2
    have hleg : X.PLegal p'' := hPatch _ _ _ y.2.1 y.2.2 x.2.2
    refine ⟨⟨(y.1.1, p''), y.2.1, hleg⟩, ⟨hy.1, fun t => ?_⟩, ?_⟩
    · -- p″_t ≤ p_t for every t
      show X.le t (if y.1.1 t = some false then x.1.2 t else y.1.2 t) (x.1.2 t)
      by_cases h : y.1.1 t = some false
      · simp only [h, if_true]; exact X.le_refl t _
      · simp only [h, if_false]
        rcases hy.2 t with h' | h'
        · exact absurd h' h
        · exact h'
    · -- (q′, p″) ≤_S (q′, p′)
      refine ⟨X.rle_refl _, fun t => ?_⟩
      by_cases h : y.1.1 t = some false
      · exact Or.inl h
      · refine Or.inr ?_
        show X.le t (if y.1.1 t = some false then x.1.2 t else y.1.2 t) (y.1.2 t)
        simp only [h, if_false]; exact X.le_refl t _

/-! ### Lemma 2.2: deleting a coordinate that `q₀` switches off -/

section DeleteCoordinate

variable [DecidableEq X.N] (t₀ : X.N)

/-- Conditions of `𝐏^{(t₀)}`: functions on the other coordinates. -/
abbrev PCond0 := (t : {t : X.N // t ≠ t₀}) → X.P t.1

/-- `p ∪ {t₀ ↦ 1}`. -/
def ext (p : X.PCond0 t₀) : X.PCond :=
  fun t => if h : t = t₀ then X.one t else p ⟨t, h⟩

/-- `𝐏^{(t₀)}` is the subproduct: `p` is legal iff `p ∪ {t₀ ↦ 1}` is. -/
def PLegal0 (p : X.PCond0 t₀) : Prop := X.PLegal (X.ext t₀ p)

def ple0 (p' p : X.PCond0 t₀) : Prop := ∀ t, X.le t.1 (p' t) (p t)

variable (q₀ : X.RCond) (hq₀ : X.RLegal q₀)

/-- Conditions of `(R↾q₀) × 𝐏^{(t₀)}`. -/
abbrev DCond := {x : X.RCond × X.PCond0 t₀ //
  (X.RLegal x.1 ∧ X.rle x.1 q₀) ∧ X.PLegal0 t₀ x.2}

/-- Conditions of `S↾(q₀, 1)`. -/
abbrev SBelow := {x : X.RCond × X.PCond //
  X.Legal x ∧ X.sle x (q₀, X.ptop)}

def dle (a b : X.DCond t₀ q₀) : Prop := X.rle a.1.1 b.1.1 ∧ X.ple0 t₀ a.1.2 b.1.2
def sble (a b : X.SBelow q₀) : Prop := X.sle a.1 b.1

def dtop (hP : X.PLegal X.ptop) : X.DCond t₀ q₀ :=
  ⟨(q₀, fun t => X.one t.1), ⟨hq₀, X.rle_refl q₀⟩, by
    have : X.ext t₀ (fun t => X.one t.1) = X.ptop := by
      funext t; by_cases h : t = t₀ <;> simp [ext, ptop, h]
    simpa [PLegal0, this] using hP⟩

def sbtop (hP : X.PLegal X.ptop) : X.SBelow q₀ :=
  ⟨(q₀, X.ptop), ⟨hq₀, hP⟩, X.sle_refl _⟩

theorem ext_le_ext {p' p : X.PCond0 t₀} (h : X.ple0 t₀ p' p) :
    X.ple (X.ext t₀ p') (X.ext t₀ p) := by
  intro t
  by_cases ht : t = t₀
  · simp only [ext, ht, dif_pos]; exact X.le_refl _ _
  · simp only [ext, ht, dif_neg, not_false_eq_true]; exact h ⟨t, ht⟩

/-- σ maps `(R↾q₀) × 𝐏^{(t₀)}` into `S↾(q₀,1)`. -/
def sigma (x : X.DCond t₀ q₀) : X.SBelow q₀ :=
  ⟨(x.1.1, X.ext t₀ x.1.2), ⟨x.2.1.1, x.2.2⟩,
    ⟨x.2.1.2, fun t => Or.inr (X.le_one t _)⟩⟩

/-- **Lemma 2.2.** For `q₀(t₀) = 0`, σ is a projection
`(R↾q₀) × 𝐏^{(t₀)} → S↾(q₀, 1)`. -/
theorem lemma_2_2 (h₀ : X.Off q₀ t₀) (hP : X.PLegal X.ptop) (hPatch : X.PatchLegal) :
    IsProjection (X.dle t₀ q₀) (X.sble q₀)
      (X.dtop t₀ q₀ hq₀ hP) (X.sbtop q₀ hq₀ hP) (X.sigma t₀ q₀) where
  mono := fun _ _ h => X.sle_of_xle ⟨h.1, X.ext_le_ext t₀ h.2⟩
  top := by
    apply Subtype.ext
    show (q₀, X.ext t₀ (fun t => X.one t.1)) = (q₀, X.ptop)
    congr 1
    funext t; by_cases h : t = t₀ <;> simp [ext, ptop, h]
  lift := by
    intro x y hy
    -- y = (q′, p′) ≤_S σ(q, p).
    have hq'q₀ : X.rle y.1.1 q₀ := X.rle_trans hy.1 x.2.1.2
    have hoff : X.Off y.1.1 t₀ := X.off_of_rle hq'q₀ h₀
    let p'' : X.PCond0 t₀ := fun t =>
      if y.1.1 t.1 = some false then x.1.2 t else y.1.2 t.1
    -- ext p″ is exactly the 𝐏-patch, because q′(t₀) = 0.
    have hext : X.ext t₀ p'' = X.patch y.1.1 y.1.2 (X.ext t₀ x.1.2) := by
      funext t
      by_cases ht : t = t₀
      · have hoff' : y.1.1 t₀ = some false := hoff
        simp [ext, patch, ht, hoff']
      · simp [ext, patch, ht, p'']
    have hleg : X.PLegal0 t₀ p'' := by
      show X.PLegal (X.ext t₀ p'')
      rw [hext]; exact hPatch _ _ _ y.2.1.1 y.2.1.2 x.2.2
    refine ⟨⟨(y.1.1, p''), ⟨y.2.1.1, hq'q₀⟩, hleg⟩, ⟨hy.1, fun t => ?_⟩, ?_⟩
    · -- p″ ≤ p on 𝐏^{(t₀)}
      show X.le t.1 (if y.1.1 t.1 = some false then x.1.2 t else y.1.2 t.1) (x.1.2 t)
      by_cases h : y.1.1 t.1 = some false
      · simp only [h, if_true]; exact X.le_refl _ _
      · simp only [h, if_false]
        rcases hy.2 t.1 with h' | h'
        · exact absurd h' h
        · have : X.ext t₀ x.1.2 t.1 = x.1.2 t := by
            simp [ext, t.2]
          simpa [sigma, this] using h'
    · -- σ(q′, p″) ≤_S (q′, p′)
      refine ⟨X.rle_refl _, fun t => ?_⟩
      by_cases h : y.1.1 t = some false
      · exact Or.inl h
      · refine Or.inr ?_
        show X.le t (X.ext t₀ p'' t) (y.1.2 t)
        rw [hext]
        simp only [patch, h, if_false]; exact X.le_refl _ _

end DeleteCoordinate

end Setting

/-! ## The hypotheses are satisfiable (non-vacuity check)

A concrete instance: two nodes, each `P t` the two-element chain
`false ≤ true` with top `true`, every condition legal. `PatchLegal` and
`TopLegal` hold, so Lemmas 2.1 and 2.2 apply to it. -/

def boolSetting : Setting.{0} where
  N := Bool
  P := fun _ => Bool
  le := fun _ a b => a = true → b = true
  one := fun _ => true
  le_refl := fun _ _ h => h
  le_trans := fun _ _ _ _ h₁ h₂ h => h₂ (h₁ h)
  le_one := fun _ _ _ => rfl
  RLegal := fun _ => True
  PLegal := fun _ => True

theorem boolSetting_patchLegal : boolSetting.PatchLegal :=
  fun _ _ _ _ _ _ => trivial

theorem boolSetting_topLegal : boolSetting.TopLegal := ⟨trivial, trivial⟩

example : IsProjection boolSetting.xleC boolSetting.sleC
    (boolSetting.stop boolSetting_topLegal) (boolSetting.stop boolSetting_topLegal) id :=
  boolSetting.lemma_2_1 boolSetting_topLegal boolSetting_patchLegal

end LemmaMProjections
