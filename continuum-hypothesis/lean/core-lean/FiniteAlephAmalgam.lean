/-!
# Exact-prefix amalgamation in the finite-aleph argument

A dependency-free Lean check of the order-theoretic part of PR #117, §4.
The relations describing allowed labels and support/stem/side bounds are
explicit parameters. The theorem below proves the compatible-pair
construction and the indexed antichain transfer. It does not formalize
forcing, canonical-name normalization, cardinal counts, or Easton's lemma.
-/

set_option autoImplicit false

namespace FiniteAlephAmalgam

universe u v w x y z

abbrev Pred (α : Type u) := α → Prop

def Included {α : Type u} (a b : Pred α) : Prop :=
  ∀ ⦃i⦄, a i → b i

def join {α : Type u} (a b : Pred α) : Pred α :=
  fun i => a i ∨ b i

structure Code (Point : Type u) (Label : Type v) where
  stem : Pred Point
  side : Pred Label

namespace Code

variable {Point : Type u} {Label : Type v}

/-- The stronger code retains the old sides and avoids their forbidden
sets at new stem points, with the old stem as an initial segment. -/
def Extends (before : Point → Point → Prop) (forbidden : Label → Point → Prop)
    (strong weak : Code Point Label) : Prop :=
  Included weak.stem strong.stem ∧
  Included weak.side strong.side ∧
  (∀ ⦃i j⦄, weak.stem i → strong.stem j → ¬weak.stem j → before i j) ∧
  (∀ ⦃b j⦄, weak.side b → strong.stem j → ¬weak.stem j → ¬forbidden b j)

theorem extendsOfSameStem {before : Point → Point → Prop}
    {forbidden : Label → Point → Prop} {strong weak : Code Point Label}
    (hstem : strong.stem = weak.stem) (hside : Included weak.side strong.side) :
    Extends before forbidden strong weak := by
  refine ⟨?_, hside, ?_, ?_⟩
  · intro j hj
    rw [hstem]
    exact hj
  · intro i j _ hj hn
    rw [hstem] at hj
    exact (hn hj).elim
  · intro b j _ hj hn
    rw [hstem] at hj
    exact (hn hj).elim

theorem extendsRefl (before : Point → Point → Prop)
    (forbidden : Label → Point → Prop) (c : Code Point Label) :
    Extends before forbidden c c :=
  extendsOfSameStem rfl (fun _ h => h)

/-- Off the overlap retain the active entry. On the overlap retain the
first stem and union the two original side sets. -/
def merge : Option (Code Point Label) → Option (Code Point Label) →
    Option (Code Point Label)
  | none, b => b
  | some a, none => some a
  | some a, some b => some ⟨a.stem, join a.side b.side⟩

def Active : Option (Code Point Label) → Prop
  | none => False
  | some _ => True

def Agree : Option (Code Point Label) → Option (Code Point Label) → Prop
  | some a, some b => a.stem = b.stem
  | _, _ => True

def ExtendsOptional (before : Point → Point → Prop)
    (forbidden : Label → Point → Prop) :
    Option (Code Point Label) → Option (Code Point Label) → Prop
  | _, none => True
  | none, some _ => False
  | some strong, some weak => Extends before forbidden strong weak

theorem activeMerge (a b : Option (Code Point Label)) :
    Active (merge a b) ↔ Active a ∨ Active b := by
  cases a <;> cases b <;> simp [Active, merge]

theorem mergeExtends (before : Point → Point → Prop)
    (forbidden : Label → Point → Prop) {a b : Option (Code Point Label)}
    (hag : Agree a b) :
    ExtendsOptional before forbidden (merge a b) a ∧
    ExtendsOptional before forbidden (merge a b) b := by
  cases a with
  | none =>
    cases b with
    | none => exact ⟨True.intro, True.intro⟩
    | some b => exact ⟨True.intro, extendsRefl before forbidden b⟩
  | some a =>
    cases b with
    | none => exact ⟨extendsRefl before forbidden a, True.intro⟩
    | some b =>
      exact ⟨extendsOfSameStem rfl (fun _ h => Or.inl h),
        extendsOfSameStem hag (fun _ h => Or.inr h)⟩

end Code

/-- A layer above a local prefix. The size predicates are supplied by the
cardinal arithmetic in the paper. Admissibility is evaluated under the
retained prefix and persists when that prefix is strengthened. -/
structure Layer (Base : Type u) (Site : Type v) (Point : Type w) (Label : Type x)
    (below : Base → Base → Prop) where
  before : Site → Point → Point → Prop
  forbidden : Site → Label → Point → Prop
  allowed : Base → Site → Label → Prop
  allowedUnderStrengthening :
    ∀ ⦃strong weak site label⦄, below strong weak →
      allowed weak site label → allowed strong site label
  supportOK : Pred Site → Prop
  supportUnion :
    ∀ ⦃a b⦄, supportOK a → supportOK b → supportOK (join a b)
  stemOK : Site → Pred Point → Prop
  sideOK : Site → Pred Label → Prop
  sideUnion :
    ∀ ⦃site a b⦄, sideOK site a → sideOK site b → sideOK site (join a b)

namespace Layer

variable {Base : Type u} {Site : Type v} {Point : Type w} {Label : Type x}
variable {below : Base → Base → Prop}

abbrev Packet (Site : Type v) (Point : Type w) (Label : Type x) :=
  Site → Option (Code Point Label)

def validAt (L : Layer Base Site Point Label below) (p : Base) (site : Site) :
    Option (Code Point Label) → Prop
  | none => True
  | some c =>
    L.stemOK site c.stem ∧ L.sideOK site c.side ∧ Included c.side (L.allowed p site)

def valid (L : Layer Base Site Point Label below) (p : Base)
    (f : Packet Site Point Label) : Prop :=
  L.supportOK (fun site => Code.Active (f site)) ∧ ∀ site, L.validAt p site (f site)

def Condition (L : Layer Base Site Point Label below) :=
  { p : Base × Packet Site Point Label // L.valid p.1 p.2 }

def stepBelow (L : Layer Base Site Point Label below) (p q : L.Condition) : Prop :=
  below p.val.1 q.val.1 ∧ ∀ site,
    Code.ExtendsOptional (L.before site) (L.forbidden site) (p.val.2 site) (q.val.2 site)

def sameStems (L : Layer Base Site Point Label below) (p q : L.Condition) : Prop :=
  ∀ site, Code.Agree (p.val.2 site) (q.val.2 site)

theorem validAtStrengthened (L : Layer Base Site Point Label below) {p q : Base}
    (h : below p q) (site : Site) {c : Option (Code Point Label)}
    (hc : L.validAt q site c) : L.validAt p site c := by
  cases c with
  | none => exact True.intro
  | some c =>
    exact ⟨hc.1, hc.2.1, fun _ hj => L.allowedUnderStrengthening h (hc.2.2 hj)⟩

theorem validAtMerge (L : Layer Base Site Point Label below) {p : Base} (site : Site)
    {a b : Option (Code Point Label)} (ha : L.validAt p site a)
    (hb : L.validAt p site b) : L.validAt p site (Code.merge a b) := by
  cases a with
  | none => exact hb
  | some a =>
    cases b with
    | none => exact ha
    | some b =>
      refine ⟨ha.1, L.sideUnion ha.2.1 hb.2.1, ?_⟩
      intro j hj
      exact hj.elim (fun h => ha.2.2 h) (fun h => hb.2.2 h)

/-- Add one coding layer above the already chosen common prefix. -/
theorem mergeOverExactPrefix (L : Layer Base Site Point Label below)
    (p q : L.Condition) (a : Base) (hp : below a p.val.1) (hq : below a q.val.1)
    (agree : L.sameStems p q) :
    ∃ r : L.Condition, r.val.1 = a ∧ L.stepBelow r p ∧ L.stepBelow r q := by
  let f : Packet Site Point Label := fun site => Code.merge (p.val.2 site) (q.val.2 site)
  have supportEq :
      (fun site => Code.Active (f site)) =
        join (fun site => Code.Active (p.val.2 site))
          (fun site => Code.Active (q.val.2 site)) := by
    funext site
    exact propext (Code.activeMerge (p.val.2 site) (q.val.2 site))
  have validF : L.valid a f := by
    refine ⟨?_, ?_⟩
    · rw [supportEq]
      exact L.supportUnion p.property.1 q.property.1
    · intro site
      exact L.validAtMerge site
        (L.validAtStrengthened hp site (p.property.2 site))
        (L.validAtStrengthened hq site (q.property.2 site))
  refine ⟨⟨(a, f), validF⟩, rfl, ⟨hp, ?_⟩, ⟨hq, ?_⟩⟩
  · intro site
    exact (Code.mergeExtends (L.before site) (L.forbidden site) (agree site)).1
  · intro site
    exact (Code.mergeExtends (L.before site) (L.forbidden site) (agree site)).2

end Layer

/-- The order-theoretic invariant to compose down the omitted layers.
Every amalgam has the *specified* lower projection. -/
def ExactAmalgamation {P : Type u} {Q : Type v}
    (pBelow : P → P → Prop) (qBelow : Q → Q → Prop)
    (project : P → Q) (matching : P → P → Prop) : Prop :=
  ∀ p z a, qBelow a (project p) → qBelow a (project z) → matching p z →
    ∃ w, project w = a ∧ pBelow w p ∧ pBelow w z

theorem exactAmalgamationBase {Q : Type u} (qBelow : Q → Q → Prop) :
    ExactAmalgamation qBelow qBelow id (fun _ _ => True) := by
  intro p z a hp hz _
  exact ⟨a, rfl, hp, hz⟩

/-- Induction rule for any finite stack. The prefix compatibility
theorem and the one-layer union operation give the next theorem. -/
theorem exactAmalgamationAppend {Base : Type u} {Q : Type y}
    {Site : Type v} {Point : Type w} {Label : Type x}
    {below : Base → Base → Prop} {qBelow : Q → Q → Prop}
    {project : Base → Q} {matching : Base → Base → Prop}
    (L : Layer Base Site Point Label below)
    (prefixAmalgam : ExactAmalgamation below qBelow project matching) :
    ExactAmalgamation L.stepBelow qBelow (fun p => project p.val.1)
      (fun p q => matching p.val.1 q.val.1 ∧ L.sameStems p q) := by
  intro p z a hp hz hm
  obtain ⟨b, hb, hbp, hbz⟩ := prefixAmalgam p.val.1 z.val.1 a hp hz hm.1
  obtain ⟨r, hr, hrp, hrz⟩ := L.mergeOverExactPrefix p z b hbp hbz hm.2
  exact ⟨r, (congrArg project hr).trans hb, hrp, hrz⟩

def IsCompatible {P : Type u} (pBelow : P → P → Prop) (p q : P) : Prop :=
  ∃ w, pBelow w p ∧ pBelow w q

def IndexedAntichain {P : Type u} {I : Type v} (pBelow : P → P → Prop)
    (f : I → P) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → ¬IsCompatible pBelow (f i) (f j)

abbrev RawQuotient {P : Type u} {Q : Type v} (project : P → Q) (G : Q → Prop) :=
  { p : P // G (project p) }

theorem compatibleInRawQuotient {P : Type u} {Q : Type v}
    {pBelow : P → P → Prop} {qBelow : Q → Q → Prop}
    {project : P → Q} {matching : P → P → Prop} {G : Q → Prop}
    (amalgam : ExactAmalgamation pBelow qBelow project matching)
    (directed : ∀ ⦃a b⦄, G a → G b → ∃ r, G r ∧ qBelow r a ∧ qBelow r b)
    (p z : RawQuotient project G) (hmatch : matching p.val z.val) :
    IsCompatible (fun a b : RawQuotient project G => pBelow a.val b.val) p z := by
  obtain ⟨a, ha, hp, hz⟩ := directed p.property z.property
  obtain ⟨w, hw, hwp, hwz⟩ := amalgam p.val z.val a hp hz hmatch
  have hwG : G (project w) := hw.symm ▸ ha
  exact ⟨⟨w, hwG⟩, hwp, hwz⟩

/-- Transfer any indexed antichain in the ground-coded quotient to the
signature poset. A common signature extension must imply matching
stems on overlaps. The size of the index set is arbitrary here. -/
theorem antichainTransfers {P : Type u} {Q : Type v} {S : Type y} {I : Type z}
    {pBelow : P → P → Prop} {qBelow : Q → Q → Prop} {sBelow : S → S → Prop}
    {project : P → Q} {matching : P → P → Prop} {G : Q → Prop}
    (amalgam : ExactAmalgamation pBelow qBelow project matching)
    (directed : ∀ ⦃a b⦄, G a → G b → ∃ r, G r ∧ qBelow r a ∧ qBelow r b)
    (signature : P → S)
    (overlap : ∀ ⦃p z⦄, IsCompatible sBelow (signature p) (signature z) →
      matching p z)
    (f : I → RawQuotient project G)
    (anti : IndexedAntichain
      (fun a b : RawQuotient project G => pBelow a.val b.val) f) :
    IndexedAntichain sBelow (fun i => signature (f i).val) := by
  intro i j hne hs
  exact anti hne (compatibleInRawQuotient amalgam directed (f i) (f j) (overlap hs))

/-- The concrete signature poset extends a partial assignment without
changing entries. It may be restricted further by the support bounds. -/
def SignatureExtends {Site : Type u} {Stem : Type v}
    (strong weak : Site → Option Stem) : Prop :=
  ∀ ⦃site stem⦄, weak site = some stem → strong site = some stem

theorem signatureCompatibilityImpliesAgreement
    {Site : Type u} {Stem : Type v} {p q : Site → Option Stem}
    (h : IsCompatible SignatureExtends p q)
    {site : Site} {a b : Stem} (ha : p site = some a) (hb : q site = some b) :
    a = b := by
  obtain ⟨s, hp, hq⟩ := h
  exact Option.some.inj ((hp ha).symm.trans (hq hb))

/-- Drop the side data from an entire coding layer. -/
def Layer.signature {Base : Type u} {Site : Type v} {Point : Type w}
    {Label : Type x} {below : Base → Base → Prop}
    (L : Layer Base Site Point Label below) (p : L.Condition) :
    Site → Option (Pred Point) :=
  fun site => (p.val.2 site).map Code.stem

theorem Layer.sameStemsOfSignatureCompatibility
    {Base : Type u} {Site : Type v} {Point : Type w} {Label : Type x}
    {below : Base → Base → Prop} (L : Layer Base Site Point Label below)
    {p q : L.Condition}
    (h : IsCompatible SignatureExtends (L.signature p) (L.signature q)) :
    L.sameStems p q := by
  intro site
  generalize hp : p.val.2 site = a
  generalize hq : q.val.2 site = b
  cases a with
  | none => exact True.intro
  | some a =>
    cases b with
    | none => exact True.intro
    | some b =>
      exact signatureCompatibilityImpliesAgreement h (site := site)
        (by simp [Layer.signature, hp]) (by simp [Layer.signature, hq])

def pairBelow {S : Type u} {T : Type v}
    (sBelow : S → S → Prop) (tBelow : T → T → Prop)
    (strong weak : S × T) : Prop :=
  sBelow strong.1 weak.1 ∧ tBelow strong.2 weak.2

/-- Pair the earlier signature with the added layer's stem tuple.
Restricting the signature poset further by support bounds only removes
potential common extensions, so this implication is enough for transfer. -/
theorem appendSignatureMatching
    {Base : Type u} {Site : Type v} {Point : Type w} {Label : Type x}
    {S : Type y} {below : Base → Base → Prop} {sBelow : S → S → Prop}
    {earlier : Base → S} {matching : Base → Base → Prop}
    (L : Layer Base Site Point Label below)
    (earlierMatches : ∀ ⦃p q⦄, IsCompatible sBelow (earlier p) (earlier q) → matching p q)
    {p q : L.Condition}
    (h : IsCompatible (pairBelow sBelow SignatureExtends)
      (earlier p.val.1, L.signature p) (earlier q.val.1, L.signature q)) :
    matching p.val.1 q.val.1 ∧ L.sameStems p q := by
  obtain ⟨r, hrp, hrq⟩ := h
  exact ⟨earlierMatches ⟨r.1, hrp.1, hrq.1⟩,
    L.sameStemsOfSignatureCompatibility ⟨r.2, hrp.2, hrq.2⟩⟩

#print axioms Code.mergeExtends
#print axioms Layer.mergeOverExactPrefix
#print axioms exactAmalgamationAppend
#print axioms antichainTransfers
#print axioms signatureCompatibilityImpliesAgreement
#print axioms appendSignatureMatching

end FiniteAlephAmalgam
