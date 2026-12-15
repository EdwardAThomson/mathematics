/-
Lusin's theorem: analytic sets are universally measurable.

This is the one classical ingredient of Proposition 1 (FREILING-DARTS-AS-NAMING.md §2)
that Mathlib does not have: "[analytic sets] are universally measurable (Lusin)".
We prove it for every finite measure on a Hausdorff space with open sets measurable,
which is all the dart argument uses (darts are thrown with probability measures).

Proof (inner regularity of analytic sets). Let `A = f '' (ℕ → ℕ)` with `f` continuous
and `c < μ A` (outer measure). Choose bounds `n 0, n 1, …` one at a time so that
`c < μ (f '' {g | ∀ i < k, g i ≤ n i})` for every `k` (continuity of outer measure from
below on increasing unions). Then `K = f '' {g | ∀ i, g i ≤ n i}` is compact, `K ⊆ A`,
and `K ⊇ ⋂ₖ closure (f '' {g | ∀ i < k, g i ≤ n i})`, so `c ≤ μ K` by continuity from
above. Countably many such compacts fill `A` up to a null set.
-/
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.PiNat

open Set MeasureTheory Filter Topology

namespace FreilingDarts

/-- Sequences bounded by `b` on their first `k` coordinates. -/
def box (k : ℕ) (b : ℕ → ℕ) : Set (ℕ → ℕ) := {g | ∀ i < k, g i ≤ b i}

/-- Sequences bounded by `b` everywhere. -/
def fullBox (b : ℕ → ℕ) : Set (ℕ → ℕ) := {g | ∀ i, g i ≤ b i}

theorem isCompact_fullBox (b : ℕ → ℕ) : IsCompact (fullBox b) := by
  have : fullBox b = Set.pi univ (fun i => Iic (b i)) := by
    ext g; simp [fullBox, Pi.le_def]
  rw [this]
  exact isCompact_univ_pi fun i => (Set.finite_Iic (b i)).isCompact

theorem box_zero (b : ℕ → ℕ) : box 0 b = univ := by
  ext g; simp [box]

theorem box_antitone (b : ℕ → ℕ) : Antitone fun k => box k b :=
  fun _ _ hkl _ hg i hi => hg i (lt_of_lt_of_le hi hkl)

/-- `box k b` only depends on `b` below `k`. -/
theorem box_congr {k : ℕ} {b b' : ℕ → ℕ} (h : ∀ i < k, b i = b' i) : box k b = box k b' := by
  ext g; simp only [box, mem_setOf_eq]
  exact forall₂_congr fun i hi => by rw [h i hi]

/-- `box k b` is the increasing union over `m` of `box (k+1) (update b k m)`. -/
theorem box_eq_iUnion (k : ℕ) (b : ℕ → ℕ) :
    box k b = ⋃ m, box (k + 1) (Function.update b k m) := by
  ext g
  simp only [box, mem_iUnion, mem_setOf_eq]
  constructor
  · intro hg
    refine ⟨g k, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [Function.update_of_ne hi.ne]; exact hg i hi
    · simp
  · rintro ⟨m, hm⟩ i hi
    have := hm i (Nat.lt_succ_of_lt hi)
    rwa [Function.update_of_ne hi.ne] at this

theorem box_update_mono (k : ℕ) (b : ℕ → ℕ) :
    Monotone fun m => box (k + 1) (Function.update b k m) := by
  intro m m' hmm' g hg i hi
  refine (hg i hi).trans ?_
  rcases eq_or_ne i k with rfl | hik
  · simpa using hmm'
  · simp [Function.update_of_ne hik]

/-- Tube lemma for `fullBox`: an open set containing `fullBox b` contains some `box k b`. -/
theorem exists_box_subset {b : ℕ → ℕ} {W : Set (ℕ → ℕ)} (hW : IsOpen W)
    (hb : fullBox b ⊆ W) : ∃ k, box k b ⊆ W := by
  have hcyl : ∀ p ∈ fullBox b, ∃ m, PiNat.cylinder p m ⊆ W := by
    intro p hp
    obtain ⟨s, ⟨x, n, rfl⟩, hps, hsW⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open (hb hp) hW
    refine ⟨n, fun y hy => hsW fun i hi => ?_⟩
    rw [hy i hi]
    exact hps i hi
  choose! m hm using hcyl
  obtain ⟨t, htP, htfin, hcover⟩ :=
    (isCompact_fullBox b).elim_finite_subcover_image (b := fullBox b)
      (c := fun p => PiNat.cylinder p (m p)) (fun p _ => PiNat.isOpen_cylinder (fun _ : ℕ => ℕ) p (m p))
      (fun p hp => mem_biUnion hp fun i _ => rfl)
  refine ⟨htfin.toFinset.sup m, fun g hg => ?_⟩
  have hh : (fun i => min (g i) (b i)) ∈ fullBox b := fun i => min_le_right _ _
  obtain ⟨p, hpt, hp⟩ := mem_iUnion₂.1 (hcover hh)
  refine hm p (htP hpt) fun i hi => ?_
  have hik : i < htfin.toFinset.sup m :=
    lt_of_lt_of_le hi (Finset.le_sup (f := m) (htfin.mem_toFinset.2 hpt))
  have := hp i hi
  simp only at this
  rw [← this, min_eq_left (hg i hik)]

/-- A point in every `closure (f '' box k b)` lies in `f '' fullBox b`. -/
theorem mem_image_fullBox {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : (ℕ → ℕ) → X} (hf : Continuous f) (b : ℕ → ℕ) {x : X}
    (hx : ∀ k, x ∈ closure (f '' box k b)) : x ∈ f '' fullBox b := by
  by_contra hxK
  obtain ⟨U, V, hU, hV, hKU, hxV, hUV⟩ :=
    ((isCompact_fullBox b).image hf).separation_of_notMem hxK
  obtain ⟨k, hk⟩ := exists_box_subset (hU.preimage hf)
    fun g hg => hKU (mem_image_of_mem f hg)
  have hcl : x ∈ closure U := closure_mono (image_subset_iff.2 hk) (hx k)
  exact Set.disjoint_left.1 (hUV.closure_left hV) hcl hxV

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Inner approximation of the range of a continuous map on Baire space by compacts. -/
theorem exists_isCompact_subset_range_le [T2Space X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : (ℕ → ℕ) → X} (hf : Continuous f)
    {c : ENNReal} (hc : c < μ (range f)) :
    ∃ K, IsCompact K ∧ K ⊆ range f ∧ c ≤ μ K := by
  have step : ∀ k b, c < μ (f '' box k b) →
      ∃ m, c < μ (f '' box (k + 1) (Function.update b k m)) := by
    intro k b h
    rw [box_eq_iUnion, image_iUnion,
      Monotone.measure_iUnion fun m m' hmm' => image_mono (box_update_mono k b hmm')] at h
    exact lt_iSup_iff.1 h
  choose! m hm using step
  obtain ⟨s, hs0, hsS⟩ : ∃ s : ℕ → ℕ → ℕ, s 0 = (fun _ => 0) ∧
      ∀ k, s (k + 1) = Function.update (s k) k (m k (s k)) :=
    ⟨fun k => Nat.rec (fun _ => 0) (fun k b => Function.update b k (m k b)) k, rfl,
      fun _ => rfl⟩
  have hinv : ∀ k, c < μ (f '' box k (s k)) := by
    intro k
    induction k with
    | zero => rwa [box_zero, image_univ]
    | succ k ih => rw [hsS]; exact hm k (s k) ih
  set n : ℕ → ℕ := fun i => s (i + 1) i with hn
  have hagree : ∀ k, ∀ i < k, s k i = n i := by
    intro k
    induction k with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hsS, Function.update_of_ne hi.ne]; exact ih i hi
      · rfl
  have hbox : ∀ k, c < μ (f '' box k n) := fun k => by
    rw [← box_congr (hagree k)]; exact hinv k
  refine ⟨f '' fullBox n, (isCompact_fullBox n).image hf, image_subset_range _ _, ?_⟩
  have hI : (⋂ k, closure (f '' box k n)) ⊆ f '' fullBox n :=
    fun x hx => mem_image_fullBox hf n (mem_iInter.1 hx)
  refine le_trans ?_ (measure_mono hI)
  rw [Directed.measure_iInter (fun k => isClosed_closure.measurableSet.nullMeasurableSet)
    (show Antitone fun k => closure (f '' box k n) from
      fun k l hkl => closure_mono (image_mono (box_antitone n hkl))).directed_ge
    ⟨0, measure_ne_top _ _⟩]
  exact le_iInf fun k => (hbox k).le.trans (measure_mono subset_closure)

/-- **Lusin**: an analytic set is null-measurable for every finite measure. -/
theorem _root_.MeasureTheory.AnalyticSet.nullMeasurableSet' [T2Space X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {s : Set X}
    (hs : AnalyticSet s) : NullMeasurableSet s μ := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact nullMeasurableSet_empty
  rcases eq_or_ne (μ (range f)) 0 with h0 | h0
  · exact NullMeasurableSet.of_null h0
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 h0)
  choose K hKc hKs hKμ using fun k => exists_isCompact_subset_range_le μ hf (hu k).2
  set M := ⋃ k, K k
  have hMm : MeasurableSet M := MeasurableSet.iUnion fun k => (hKc k).measurableSet
  have hMs : M ⊆ range f := iUnion_subset hKs
  have hMμ : μ (range f) ≤ μ M :=
    le_of_tendsto' hlim fun k => (hKμ k).trans (measure_mono (subset_iUnion K k))
  refine hMm.nullMeasurableSet.congr (ae_eq_set.2 ⟨by simp [sdiff_eq_empty.2 hMs], ?_⟩)
  have hT : μ (toMeasurable μ (range f) \ M) = 0 := by
    rw [measure_sdiff (hMs.trans (subset_toMeasurable _ _)) hMm.nullMeasurableSet
      (measure_ne_top _ _), measure_toMeasurable]
    exact tsub_eq_zero_of_le hMμ
  exact measure_mono_null (sdiff_subset_sdiff_left (subset_toMeasurable _ _)) hT

end FreilingDarts
