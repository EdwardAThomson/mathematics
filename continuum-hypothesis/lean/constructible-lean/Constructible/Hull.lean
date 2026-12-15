/-
# Countable good hulls, and Gödel's condensation for reals

Starting from a countable seed `A₀ ⊆ L Θ`, close under three countable families of operations:
Tarski–Vaught witnesses (in `L Θ` and in every `L (rank a)`, `a` in the set so far), defining
codes, and definable sets. The union `hull Θ A₀` of the `ω` stages is countable, lies inside
`L Θ`, and is a good hull (`IsHull`). With `collapse_L` this gives:

* `constructibleRealsCountableLevel` : every constructible subset of `ω` is in `L_{ω₁}`.
* `continuum_eq_aleph1_of_VEqL` : `V = L` (for `ZFSet.{u}`) implies `2^ℵ₀ = ℵ₁`.
* `mk_real_eq_aleph1_of_VEqL` : `V = L` (for `ZFSet.{0}`) implies `#ℝ = ℵ₁`.
-/
import Constructible.Condensation
import Constructible.Godel

universe u

open Cardinal

namespace Constructible

open ZFSet
open scoped Classical

/-! ## The operations -/

/-- A Tarski–Vaught witness over `L γ`, for the finite environment read off a list. -/
noncomputable def tvWit (γ : Ordinal.{u}) (φ : Formula) (l : List ZFSet.{u}) (d : ZFSet.{u}) :
    ZFSet.{u} :=
  if h : ∃ y ∈ L γ, Sat (L γ) φ (scons y fun n => l.getD n d) then Classical.choose h else d

theorem tvWit_spec {γ : Ordinal.{u}} {φ : Formula} {l : List ZFSet.{u}} {d : ZFSet.{u}}
    (h : ∃ y ∈ L γ, Sat (L γ) φ (scons y fun n => l.getD n d)) :
    tvWit γ φ l d ∈ L γ ∧ Sat (L γ) φ (scons (tvWit γ φ l d) fun n => l.getD n d) := by
  rw [tvWit, dif_pos h]
  exact Classical.choose_spec h

/-- `t = (γ, φ, ps)` is a defining code for `z` below `β`. -/
def CodeFor (z : ZFSet.{u}) (β : Ordinal.{u}) (t : Ordinal.{u} × Formula × List ZFSet.{u}) :
    Prop :=
  t.1 < β ∧ (∀ p ∈ t.2.2, p ∈ L t.1) ∧ z = defSet (L t.1) t.2.1 t.2.2

theorem exists_codeFor {z : ZFSet.{u}} {β : Ordinal.{u}} (hz : z ∈ L β) : ∃ t, CodeFor z β t := by
  obtain ⟨γ, hγ, hz⟩ := mem_L.1 hz
  obtain ⟨φ, ps, hps, rfl⟩ := mem_Def.1 hz
  exact ⟨(γ, φ, ps), hγ, hps, rfl⟩

/-- The ordinal and parameters of a chosen defining code (empty if there is none). -/
noncomputable def codeOut (z : ZFSet.{u}) (β : Ordinal.{u}) : Set ZFSet.{u} :=
  if h : ∃ t, CodeFor z β t then
    insert (Classical.choose h).1.toZFSet {p | p ∈ (Classical.choose h).2.2}
  else ∅

theorem codeOut_countable (z : ZFSet.{u}) (β : Ordinal.{u}) : (codeOut z β).Countable := by
  unfold codeOut
  split_ifs with h
  · exact ((List.finite_toSet _).insert _).countable
  · exact Set.countable_empty

/-- A definable set, when the parameters are in `L γ`. -/
noncomputable def defOut (γ : Ordinal.{u}) (φ : Formula) (ps : List ZFSet.{u}) : Set ZFSet.{u} :=
  if ∀ p ∈ ps, p ∈ L γ then {defSet (L γ) φ ps} else ∅

/-- One closure step. -/
noncomputable def step (Θ : Ordinal.{u}) (A : Set ZFSet.{u}) : Set ZFSet.{u} :=
  A ∪ Set.range (fun i : Option A × Formula × List A × A =>
        tvWit ((i.1.map fun a => rank a.1).getD Θ) i.2.1 (i.2.2.1.map Subtype.val) i.2.2.2.1)
    ∪ (⋃ i : A × A, codeOut i.1.1 (rank i.2.1))
    ∪ (⋃ i : A × Formula × List A, defOut (rank i.1.1) i.2.1 (i.2.2.map Subtype.val))

/-- The stages of the closure. -/
noncomputable def stage (Θ : Ordinal.{u}) (A₀ : Set ZFSet.{u}) : ℕ → Set ZFSet.{u}
  | 0 => A₀
  | n + 1 => step Θ (stage Θ A₀ n)

/-- The hull: the union of the stages. -/
noncomputable def hull (Θ : Ordinal.{u}) (A₀ : Set ZFSet.{u}) : Set ZFSet.{u} :=
  ⋃ n, stage Θ A₀ n

variable {Θ : Ordinal.{u}} {A₀ A : Set ZFSet.{u}}

theorem subset_step : A ⊆ step Θ A := fun _ h => Or.inl (Or.inl (Or.inl h))

theorem stage_mono : Monotone (stage Θ A₀) :=
  monotone_nat_of_le_succ fun _ => subset_step

theorem stage_subset_hull (n : ℕ) : stage Θ A₀ n ⊆ hull Θ A₀ :=
  Set.subset_iUnion (stage Θ A₀) n

theorem seed_subset_hull : A₀ ⊆ hull Θ A₀ := stage_subset_hull 0

theorem exists_stage_of_list {ps : List ZFSet.{u}} (h : ∀ p ∈ ps, p ∈ hull Θ A₀) :
    ∃ N, ∀ p ∈ ps, p ∈ stage Θ A₀ N := by
  induction ps with
  | nil => exact ⟨0, by simp⟩
  | cons p ps ih =>
    obtain ⟨N, hN⟩ := ih fun q hq => h q (by simp [hq])
    obtain ⟨M, hM⟩ := Set.mem_iUnion.1 (h p (by simp))
    refine ⟨max N M, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact stage_mono (le_max_right N M) hM
    · exact stage_mono (le_max_left N M) (hN q hq)

theorem exists_list_subtype {ps : List ZFSet.{u}} (h : ∀ p ∈ ps, p ∈ A) :
    ∃ l : List A, l.map Subtype.val = ps := by
  obtain ⟨l, -, hl⟩ := exists_list_map_eq (P := fun _ : A => True) (f := Subtype.val)
    (qs := ps) fun q hq => ⟨⟨q, h q hq⟩, trivial, rfl⟩
  exact ⟨l, hl⟩

/-! ## Countability -/

theorem countable_step (hA : A.Countable) : (step Θ A).Countable := by
  haveI := hA.to_subtype
  refine ((hA.union (Set.countable_range _)).union ?_).union ?_
  · exact Set.countable_iUnion fun i => codeOut_countable _ _
  · refine Set.countable_iUnion fun i => ?_
    unfold defOut
    split_ifs
    · exact Set.countable_singleton _
    · exact Set.countable_empty

theorem countable_hull (h₀ : A₀.Countable) : (hull Θ A₀).Countable := by
  refine Set.countable_iUnion fun n => ?_
  induction n with
  | zero => exact h₀
  | succ n ih => exact countable_step ih

/-! ## The hull lies inside `L Θ` -/

theorem step_subset_L (hA : A ⊆ L Θ) : step Θ A ⊆ L Θ := by
  have hrank : ∀ a ∈ A, rank a < Θ := fun a ha => rank_lt_of_mem_L (hA ha)
  rintro y (((hy | ⟨⟨o, φ, l, d⟩, rfl⟩) | hy) | hy)
  · exact hA hy
  · -- a Tarski–Vaught witness
    have hγ : (o.map fun a => rank a.1).getD Θ ≤ Θ := by
      cases o with
      | none => exact le_rfl
      | some a => exact (hrank a.1 a.2).le
    dsimp only
    by_cases h : ∃ y ∈ L ((o.map fun a => rank a.1).getD Θ),
        Sat (L ((o.map fun a => rank a.1).getD Θ)) φ
          (scons y fun n => (l.map Subtype.val).getD n d.1)
    · exact L_subset_L hγ (tvWit_spec h).1
    · rw [tvWit, dif_neg h]; exact hA d.2
  · -- code outputs
    obtain ⟨⟨z, b⟩, hy⟩ := Set.mem_iUnion.1 hy
    unfold codeOut at hy
    split_ifs at hy with h
    · obtain ⟨hlt, hps, -⟩ := Classical.choose_spec h
      rcases hy with rfl | hy
      · exact toZFSet_mem_L (hlt.trans (hrank b.1 b.2))
      · exact L_subset_L (hlt.trans (hrank b.1 b.2)).le (hps y hy)
    · exact hy.elim
  · -- definable sets
    obtain ⟨⟨a, φ, l⟩, hy⟩ := Set.mem_iUnion.1 hy
    unfold defOut at hy
    split_ifs at hy with h
    · rw [Set.mem_singleton_iff.1 hy]
      exact Def_L_subset_L (hrank a.1 a.2) (defSet_mem_Def φ h)
    · exact hy.elim

theorem hull_subset_L (h₀ : A₀ ⊆ L Θ) : hull Θ A₀ ⊆ L Θ := by
  refine Set.iUnion_subset fun n => ?_
  induction n with
  | zero => exact h₀
  | succ n ih => exact step_subset_L ih

/-! ## The hull is good -/

theorem getD_map_range (e : ℕ → ZFSet.{u}) (k : ℕ) (d : ZFSet.{u}) {n : ℕ} (hn : n < k) :
    ((List.range k).map e).getD n d = e n := by
  simp [List.getD_eq_getElem?_getD, hn]

/-- Witness closure for `L Θ` and for each `L γ` with `γ` in the hull. -/
theorem tvClosed_hull {γ : Ordinal.{u}} (hγ : γ = Θ ∨ γ.toZFSet ∈ hull Θ A₀) :
    TVClosed (L γ) (hull Θ A₀) := by
  intro φ e he hex
  set l := (List.range φ.bound).map e
  have hl : ∀ p ∈ l, p ∈ hull Θ A₀ := by
    intro p hp
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hp
    exact (he n).2
  have hagree : ∀ y, ∀ n < φ.bound, scons y e n = scons y (fun n => l.getD n (e 0)) n := by
    intro y n hn
    cases n with
    | zero => rfl
    | succ k => exact (getD_map_range e _ _ (by omega)).symm
  -- everything needed is in one stage, with an index for `γ`
  have hstage : ∃ N, e 0 ∈ stage Θ A₀ N ∧ (∀ p ∈ l, p ∈ stage Θ A₀ N) ∧
      ∃ o : Option (stage Θ A₀ N), (o.map fun a => rank a.1).getD Θ = γ := by
    rcases hγ with hγ | hγ
    · obtain ⟨N, hN⟩ := exists_stage_of_list (A₀ := A₀) (Θ := Θ) (ps := e 0 :: l)
        fun p hp => by
          rcases List.mem_cons.1 hp with rfl | hp
          · exact (he 0).2
          · exact hl p hp
      exact ⟨N, hN (e 0) (by simp), fun p hp => hN p (by simp [hp]), none, hγ.symm⟩
    · obtain ⟨N, hN⟩ := exists_stage_of_list (A₀ := A₀) (Θ := Θ)
        (ps := e 0 :: γ.toZFSet :: l) fun p hp => by
          rcases List.mem_cons.1 hp with rfl | hp
          · exact (he 0).2
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hγ
          · exact hl p hp
      exact ⟨N, hN (e 0) (by simp), fun p hp => hN p (by simp [hp]),
        some ⟨γ.toZFSet, hN γ.toZFSet (by simp)⟩, by simp [Ordinal.rank_toZFSet]⟩
  obtain ⟨N, hd, hlN, o, ho⟩ := hstage
  obtain ⟨l', hl'⟩ := exists_list_subtype hlN
  have hy : tvWit ((o.map fun a => rank a.1).getD Θ) φ (l'.map Subtype.val) (e 0) ∈
      stage Θ A₀ (N + 1) :=
    Or.inl (Or.inl (Or.inr ⟨(o, φ, l', ⟨e 0, hd⟩), rfl⟩))
  rw [ho, hl'] at hy
  have hex' : ∃ y ∈ L γ, Sat (L γ) φ (scons y fun n => l.getD n (e 0)) := by
    obtain ⟨y, hyL, hsat⟩ := hex
    exact ⟨y, hyL, (sat_congr φ (hagree y)).1 hsat⟩
  obtain ⟨hyL, hsat⟩ := tvWit_spec hex'
  exact ⟨_, hyL, stage_subset_hull _ hy, (sat_congr φ (hagree _)).2 hsat⟩

/-- The hull is extensional (by Tarski–Vaught in `L Θ`). -/
theorem isExtensional_hull (h₀ : A₀ ⊆ L Θ) : IsExtensional (hull Θ A₀) := by
  intro z hz z' hz' h
  by_contra hne
  have hzL : z ∈ L Θ := hull_subset_L h₀ hz
  have hz'L : z' ∈ L Θ := hull_subset_L h₀ hz'
  -- `∃ w, ¬ (w ∈ z ↔ w ∈ z')`, with `z = x₀`, `z' = x₁`
  let φ : Formula := .neg (.and (.imp (.mem 0 1) (.mem 0 2)) (.imp (.mem 0 2) (.mem 0 1)))
  let e : ℕ → ZFSet.{u} := fun n => if n = 1 then z' else z
  have he : ∀ n, e n ∈ L Θ ∧ e n ∈ hull Θ A₀ := fun n => by
    by_cases hn : n = 1 <;> simp [e, hn, hzL, hz'L, hz, hz']
  have hsat : ∀ w, Sat (L Θ) φ (scons w e) ↔ ¬ (w ∈ z ↔ w ∈ z') := fun w => by
    simp [φ, e]; tauto
  have hex : ∃ w ∈ L Θ, Sat (L Θ) φ (scons w e) := by
    have : ∃ w, ¬ (w ∈ z ↔ w ∈ z') := by
      by_contra! hall
      exact hne (ZFSet.ext hall)
    obtain ⟨w, hw⟩ := this
    have hwL : w ∈ L Θ := by
      by_cases hwz : w ∈ z
      · exact (isTransitive_L Θ).subset_of_mem hzL hwz
      · exact (isTransitive_L Θ).subset_of_mem hz'L (by tauto)
    exact ⟨w, hwL, (hsat w).2 hw⟩
  obtain ⟨w, -, hwM, hw⟩ := tvClosed_hull (Or.inl rfl) φ e he hex
  exact ((hsat w).1 hw) (h w hwM)

theorem isHull_hull (h₀ : A₀ ⊆ L Θ) : IsHull (hull Θ A₀) where
  ext := isExtensional_hull h₀
  tv γ hγ := tvClosed_hull (Or.inr hγ)
  code β hβ z hz hzβ := by
    obtain ⟨N, hN⟩ := exists_stage_of_list (A₀ := A₀) (Θ := Θ) (ps := [z, β.toZFSet])
      fun p hp => by
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hz
        · rw [List.mem_singleton.1 hp]; exact hβ
    have hzN := hN z (by simp)
    have hβN := hN β.toZFSet (by simp)
    have hex : ∃ t, CodeFor z (rank β.toZFSet) t := by
      rw [Ordinal.rank_toZFSet]; exact exists_codeFor hzβ
    have hout : codeOut z (rank β.toZFSet) ⊆ stage Θ A₀ (N + 1) := fun y hy =>
      Or.inl (Or.inr (Set.mem_iUnion.2 ⟨(⟨z, hzN⟩, ⟨β.toZFSet, hβN⟩), hy⟩))
    unfold codeOut at hout
    rw [dif_pos hex] at hout
    obtain ⟨hlt, hps, hzdef⟩ := Classical.choose_spec hex
    refine ⟨_, lt_of_lt_of_eq hlt (Ordinal.rank_toZFSet β), stage_subset_hull _ (hout (Set.mem_insert _ _)), _, _,
      fun p hp => ⟨hps p hp, stage_subset_hull _ (hout (Set.mem_insert_of_mem _ hp))⟩, hzdef⟩
  defs γ hγ φ ps hps := by
    obtain ⟨N, hN⟩ := exists_stage_of_list (A₀ := A₀) (Θ := Θ) (ps := γ.toZFSet :: ps)
      fun p hp => by
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hγ
        · exact (hps p hp).2
    obtain ⟨l, hl⟩ := exists_list_subtype (A := stage Θ A₀ N) (ps := ps)
      fun p hp => hN p (List.mem_cons_of_mem _ hp)
    have hmem : defOut (rank γ.toZFSet) φ (l.map Subtype.val) ⊆ stage Θ A₀ (N + 1) :=
      fun y hy => Or.inr (Set.mem_iUnion.2 ⟨(⟨γ.toZFSet, hN _ (by simp)⟩, φ, l), hy⟩)
    rw [hl, Ordinal.rank_toZFSet] at hmem
    unfold defOut at hmem
    rw [if_pos fun p hp => (hps p hp).1] at hmem
    exact stage_subset_hull _ (hmem rfl)

/-! ## Condensation for reals, and `V = L ⇒ CH` -/

theorem countable_omegaSet : (omegaSet.{u} : Set ZFSet.{u}).Countable := by
  show ((Ordinal.omega0.toZFSet : Set ZFSet.{u})).Countable
  rw [← Set.countable_coe_iff, ← mk_le_aleph0_iff, Ordinal.coe_toZFSet]
  refine mk_image_le.trans ?_
  rw [mk_Iio_ordinal, Ordinal.card_omega0, lift_aleph0]

/-- **Gödel.** Every constructible subset of `ω` is in `L_{ω₁}`. -/
theorem constructibleRealsCountableLevel : ConstructibleRealsCountableLevel.{u} := by
  intro x hxω ⟨θ, hxθ⟩
  set Θ : Ordinal.{u} := max θ Ordinal.omega0 + 1
  set A₀ : Set ZFSet.{u} := insert x (insert θ.toZFSet (omegaSet : Set ZFSet.{u}))
  set M := hull Θ A₀
  have hθΘ : θ < Θ := Order.lt_add_one_iff.2 (le_max_left _ _)
  have hωΘ : Ordinal.omega0 < Θ := Order.lt_add_one_iff.2 (le_max_right _ _)
  have h₀ : A₀ ⊆ L Θ := by
    rintro y (rfl | rfl | hy)
    · exact L_subset_L hθΘ.le hxθ
    · exact toZFSet_mem_L hθΘ
    · exact L_subset_L hωΘ.le (toZFSet_subset_L _ hy)
  have hH := isHull_hull h₀
  have hxM : x ∈ M := seed_subset_hull (Set.mem_insert _ _)
  have hθM : θ.toZFSet ∈ M := seed_subset_hull (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hωM : ∀ w ∈ omegaSet.{u}, w ∈ M := fun w hw =>
    seed_subset_hull (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hw))
  -- the collapse fixes `x`
  have hfix : ∀ w ∈ omegaSet.{u}, collapse M w = w :=
    collapse_eq_self_of_transitive (isOrdinal_toZFSet _).isTransitive hωM
  have hxfix : collapse M x = x :=
    collapse_eq_self fun w hw => ⟨hωM w (hxω hw), hfix w (hxω hw)⟩
  -- condensation
  have hxL : x ∈ L (bar M θ) := by
    rw [← collapse_L hH θ hθM, ← hxfix]
    exact collapse_mem_collapse hxθ hxM
  -- the collapse of `θ` is countable
  have hbar : bar M θ < omega1.{u} := by
    rw [omega1, Cardinal.lt_ord, ← Ordinal.card_toZFSet, toZFSet_bar, collapse]
    refine lt_of_le_of_lt ?_ (aleph0_lt_aleph_one)
    rw [← lift_le.{u + 1}]
    refine lift_card_range_le.trans ?_
    rw [lift_aleph0, lift_le_aleph0, mk_le_aleph0_iff]
    have hA₀ : A₀.Countable := (countable_omegaSet.insert _).insert _
    exact ((countable_hull hA₀).mono Set.inter_subset_right).to_subtype
  exact L_subset_L hbar.le hxL

/-- **Gödel.** `V = L` implies CH, in `ZFSet.{u}`. -/
theorem continuum_eq_aleph1_of_VEqL (hV : VEqL.{u}) : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁ :=
  continuum_eq_aleph1_of_condensation hV constructibleRealsCountableLevel

/-- **Gödel.** If every set of Mathlib's `ZFSet.{0}` is constructible, then `#ℝ = ℵ₁`. -/
theorem mk_real_eq_aleph1_of_VEqL (hV : VEqL.{0}) : #ℝ = ℵ₁ :=
  mk_real_eq_aleph1_of_condensation hV constructibleRealsCountableLevel

end Constructible
