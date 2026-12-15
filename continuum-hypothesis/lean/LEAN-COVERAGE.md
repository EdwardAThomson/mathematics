# Lean coverage: the continuum hypothesis work

As of 2026-12-15. What part of the CH work is kernel-checked in Lean, what is
checked only by script, and what is still on paper. The Lean projects are
in this folder (see [README.md](../proofs/README.md) for how to build them); the notes
they check are in [`../proofs/`](../proofs/).

**The short version.** 10,271 lines of Lean touch the CH work, with 591
theorems and lemmas, no `sorry` and no added axioms (table in §2c). Every
project builds with Lean 4.32.2 and Mathlib `905b958`, and every public
constant uses only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). In Lean: the Zermelo naming slope; the
535-symbol sentence means CH; König's `c ≠ ℵ_ω`; Freiling's darts (the ZFC
part, Proposition 2 from a named hypothesis, and Proposition 2 from V = L
plus Addison's theorem as a named hypothesis); Gödel's V = L ⇒ CH with the
well-order `<_L`; the random-real 0–1 law; the Lemma M projection lemmas;
finite shadows Theorem 4; the chain-name counterexample to Conjecture 5.2;
Laver interleaving Lemma 1; and one order step of the finite `ℵ_n` route.

**What is not in Lean.** Every forcing argument. Mathlib has no forcing, so
none of the continuum pricing routes (`ℵ₂` up to `ℵ_{ω·2+1}`) and none of
the compression (J1) work is kernel-checked; those are paper proofs, some
AI-refereed, none checked by a human. Where a Lean theorem takes a
hypothesis in place of a fact that needs forcing or the internal
constructible universe, the hypothesis is named in the statement and in
the section below.

"Refereed" in this repository always means checked by an AI reviewer
(Claude or Codex), never by a human and never by a proof kernel. "Lean"
means the Lean kernel accepted the proof.

Contents: §1 legend, §2 what is in Lean, §3 checked by script only, §4 what
is missing (summary), §5 the reachable targets in order.

## 1. Legend

Boxes: `[x]` in Lean. `[~]` partly in Lean (said how). `[ ]` not in Lean.

How far each gap is from Lean, as of Mathlib in December 2026:

| Tier | Meaning | Rough size |
|---|---|---|
| **T1** | Reachable now. Finite or countable combinatorics, order theory, measure theory, cardinal arithmetic, or an extension of Lean we already have. | days to two weeks per result |
| **T2** | Needs a definitions layer we would have to build first: syntax for second- and third-order sentences (Σ²₁, Π²₁), codes for Borel and projective sets, trees and ranks. No forcing. | weeks to months, once, then each result is T1 |
| **T3** | Needs forcing over a ground model. Mathlib has no forcing. The only substantial formalisation (Flypitch, the independence of CH) is in Lean 3 and was never ported. | months before the first result |
| **T4** | Needs iterated or class forcing, the constructible universe L with its fine structure, coding, or determinacy. | out of reach; not planned |

Note (2026-12-12): the constructible universe L itself, condensation and V = L ⇒ CH are now in Lean (§2g). Fine structure, coding and the internal (absolute) definition of L are still T4.

Tiers are an estimate, not a measurement.

## 2. What is in Lean

### 2a. Zermelo naming slope (line 7). Complete.

Project `rayo-lean-boolos` (Lean 4.32.2, Mathlib and Foundation pinned).
The original Rayo Lean build receipt
covers the project up to PR 84. The four Zermelo modules added in PRs 106 and
110 (`ZermeloNumerals`, `ZermeloArith`, `ZermeloNaming`, `ZermeloRelNumerals`)
are covered by the addendum
[FINITE-ALEPH-AND-ZERMELO-LEAN-RECEIPT.md](reports/FINITE-ALEPH-AND-ZERMELO-LEAN-RECEIPT.md)
(2026-12-09): clean rebuild of all 25 modules with the pinned toolchain and
manifest, 1,170 public constants audited, 0 non-standard axioms.
- [x] ~~To do: rerun the receipt over the whole project.~~ Done 2026-12-09.

| File | Lines | Theorems and lemmas |
|---|---|---|
| `PureSetNumerals.lean` | 549 | 19 |
| `ZermeloNumerals.lean` | 703 | 38 |
| `ZermeloArith.lean` | 725 | 19 |
| `ZermeloNaming.lean` | 436 | 39 |
| `ZermeloRelNumerals.lean` | 406 | 26 |
| **Total** | **2819** | **141** |

- [x] `zermelo_slope` (`ZermeloNaming.lean`): Zermelo Theorem 5 with slope A = 343 at every level Σ_n, n ≥ 2.
- [x] `zermelo_slope_one`: the same at Σ₁ with A = 367.
- [x] `zermelo_slope_41` (`ZermeloRelNumerals.lean`): slope 41 at every level, Σ₁ included, by naming the doubling graph once.
- [x] `absolute_name`: a name at level n names the same number in every good universe.
- [x] `good_Vωω`, `closed_vonNeumann_omega_add_omega`: V_{ω+ω} is a good universe (uses Mathlib's `ZFSet` and von Neumann hierarchy).
- [x] `sat_natF`: the 327-symbol formula Nat(x) defines the von Neumann naturals.
- [x] `sat_numF`, `sat_numB`, `sat_numΔ`, `sat_numR`: the numeral formulas name the right number.
- [x] `size_numF_le`, `size_numB_le`, `size_numΔ_le`, `size_numR_le`: their sizes (343·log₂n + 34, and so on; 41·log₂n + 882 + j for relation numerals).
- [x] `sat_addF`, `sat_mulF`, `sat_valF`, `sat_trF`: the translation of arithmetic formulas into ∈-formulas is correct.
- [x] `lev_trF`: the translation of a Σ_s or Π_s arithmetic formula lands at the stated Lévy level.
- [x] `exists_bijS_iff`, `sat_eqCardF`: "same cardinality" is expressed correctly inside a good universe.
- [x] `finite_size`: finitely many formulas of each size.

What this does **not** cover: Theorems 1 and 2 of the Zermelo note, and
anything about CH. The Zermelo line is in the CH master status because it
prices naming over V_{ω+ω}; none of these theorems mentions the continuum.

### 2b. One step of the finite ℵ_n proof (line 1). Partial.

[core-lean/FiniteAlephAmalgam.lean](core-lean/FiniteAlephAmalgam.lean): 340 lines, 14 theorems,
core Lean with no Mathlib, written by Codex (PR 120). Described in
[FINITE-ALEPH-LEAN-CHECK.md](../proofs/reviews/FINITE-ALEPH-LEAN-CHECK.md).

- [~] §4 of the finite ℵ_n note, the lower-quotient chain condition. In Lean: `mergeExtends`, `mergeOverExactPrefix`, `exactAmalgamationBase`, `exactAmalgamationAppend`, `signatureCompatibilityImpliesAgreement`, `appendSignatureMatching`, `compatibleInRawQuotient`, `antichainTransfers`. These prove that same-stem conditions amalgamate over an exact prefix and that an antichain in the quotient gives an antichain of signatures.
- Not in Lean: the conditions and orders are abstract types, and the facts about the actual forcing (admissibility is monotone, supports and side sets are closed under union, the allowed-label predicate) are hypotheses. The chain-condition count, Easton's lemma, normalisation and the theorem c = ℵ_n are not formalised.
- [x] Build receipt: [FINITE-ALEPH-AND-ZERMELO-LEAN-RECEIPT.md](reports/FINITE-ALEPH-AND-ZERMELO-LEAN-RECEIPT.md) (2026-12-09). Builds with Lean 4.32.2 (minimal `lakefile.toml` and `lean-toolchain` added next to it); all 80 public constants use at most `propext` and `Quot.sound`, 0 non-standard. The earlier count of 15 theorems included a docstring line that begins with the word "theorem"; there are 14.

### 2c. Totals

| | Lines | Theorems and lemmas | `sorry` | Added axioms |
|---|---|---|---|---|
| Zermelo naming (2a) | 2,819 | 141 | 0 | 0 |
| Finite ℵ_n order step (2b) | 340 | 14 | 0 | 0 |
| König c ≠ ℵ_ω (2d) | 102 | 11 | 0 | 0 |
| CH\* means CH (2e) | 751 | 39 | 0 | 0 |
| Freiling darts, ZFC part + Prop 2 + MDA₂ + Prop 2 from V = L (2f) | 1,564 | 94 | 0 | 0 |
| Gödel: V = L ⇒ CH, and `<_L` (2g) | 1,657 | 127 | 0 | 0 |
| Lemma M projections (2i) | 501 | 23 | 0 | 0 |
| Random real: Lemma 0 and null tests (2h) | 478 | 39 | 0 | 0 |
| Finite shadows: Lemma 1, Prop 2, Theorem 4 (2j) | 647 | 26 | 0 | 0 |
| Chain-name counterexample to Conj 5.2 (2k) | 377 | 15 | 0 | 0 |
| Laver interleaving, Lemma 1 (2l) | 614 | 38 | 0 | 0 |
| Zermelo levels inside V_{ω+ω} (2m) | 421 | 24 | 0 | 0 |
| **CH work, total** | **10,271** | **591** | **0** | **0** |

### 2d. König: c ≠ ℵ_ω (line 1). Complete.

[konig-lean/KonigContinuum.lean](konig-lean/KonigContinuum.lean): 102 lines, 11 theorems,
Lean 4.32.2 + Mathlib, written 2026-12-10 (Lean target 3, §5). Receipt and
theorem table: [konig-lean/README.md](konig-lean/README.md).

- [x] cf(2^κ) > κ for infinite κ, from König's theorem (`lt_cof_two_power`); so cf(𝔠) > ℵ₀.
- [x] **𝔠 ≠ ℵ_ω** (`continuum_ne_aleph_omega`), also |ℝ| ≠ ℵ_ω, and 𝔠 ≠ ℵ_o for every limit o of countable cofinality.
- [x] ℵ_ω < ℵ_ω^ℵ₀, so ℵ_{ω+1} ≤ ℵ_ω^ℵ₀ (the König step used in the ℵ_ω and ℵ_{ω+1} notes).
- [x] Build receipt (1686 jobs) and axiom audit: 11 constants, only `propext`, `Classical.choice`, `Quot.sound`; 0 non-standard.
- König's theorem itself (`Cardinal.sum_lt_prod`) is Mathlib's, not reproved here.

### 2e. CH\* means CH (line 7). Complete. Added 2026-12-10.

[rayo-lean-boolos/RayoBoolos/CHStar.lean](../../large-numbers/rayo-lean-boolos/RayoBoolos/CHStar.lean): 751 lines,
39 theorems and lemmas, in the `SF` syntax of `PureSetNumerals.lean`, on
Mathlib's `ZFSet` and `Cardinal.continuum`. Note: [CH-STAR-LEAN.md](reports/CH-STAR-LEAN.md).
The first Lean theorem here that mentions the continuum.

- [x] `size_CHstar`, `size_nameF`: the sentence `CH*` of CH-AND-NAMING §1 has 535 symbols; the CH-dependent naming formula has 1,147. The building blocks have 21, 92, 149, 306, 45. `ch-naming/lean_alpha_check.py` checks the Lean formulas are the script's, up to bound-variable renaming.
- [x] `sat_CHstar_iff`: in every family of sets that is transitive, closed under power set and contains ω, `CH*` holds iff `𝔠 = ℵ₁`. `sat_CHstar_univ`, `sat_CHstar_Vωω`: over all of `ZFSet` and over V_{ω+ω}.
- [x] `sat_nameF_iff`: the naming formula is true of `{∅}` iff CH, and of `∅` iff ¬CH.
- [x] `chain_union_le`: the union of a ⊆-chain of countable sets has at most ℵ₁ elements.
- [x] Build and axiom audit: clean `lake build` of `rayo-lean-boolos` (26 modules), the new module's public constants use only `propext`, `Classical.choice`, `Quot.sound` (size theorems: none). Receipt in [2026-12-10/](receipts/2026-12-10/).

### 2f. Freiling darts, the ZFC part (line 4). Complete for its scope.

[freiling-lean/](freiling-lean/README.md): 6 modules, 1,445 lines, 89 theorems and 5
instances, Lean 4.32.2 + Mathlib (+ Foundation for the fourth module), written 2026-12-10,
Σ¹₁ module and Proposition 2 module added 2026-12-11 (Lean target 6, §5). Receipt and
theorem table: [freiling-lean/README.md](freiling-lean/README.md).

- [x] Freiling's AX on any type ↔ ℵ₁ < #α; **AX ↔ ¬CH** for ℝ (`freilingAX_real_iff_not_CH`).
- [x] **Sierpiński: CH ↔ the plane = (countable vertical sections) ∪ (countable horizontal sections)** (`CH_iff_exists_sierpinskiSet`), and #α ≤ ℵ₁ ↔ the same for any α.
- [x] Lusin: analytic sets are null-measurable for every finite measure (`AnalyticSet.nullMeasurableSet'`). Not in Mathlib; proved here by inner regularity.
- [x] A Sierpiński set is never μ ⊗ μ-measurable (μ atomless, nonzero); under CH there is one in ℝ² (`exists_not_nullMeasurableSet_of_CH`); its two iterated integrals are 0 and 1 (`iterated_integrals_of_sierpinskiSet`).
- [x] **Proposition 1 (MDA₁)** (`mda1`) for any countable family of analytic names and any finite atomless μ, ν on Cantor space; DA₁ with fair coins (`da1_coin`).
- [x] **Σ¹₁-definable ⇒ analytic** (`analyticSet_defSet_of_isSigma11`, added 2026-12-11), on Foundation's second-order syntax and Tarski semantics (full set quantifiers over `Set ℕ`); arithmetical ⇒ Borel on the way (`measurableSet_defSet_of_isArith`). So Proposition 1 holds for the actual level-1 names: `mda1_sigma11_lightface` (all Σ¹₁ formulas of second-order arithmetic) and `mda1_sigma11_boldface` (all Σ¹₁ formulas in a real parameter). No paper step left in Proposition 1.
- [x] Build receipt (3056 jobs with Foundation 31bb585, 0 warnings) and axiom audit: 116 constants, only `propext`, `Classical.choice`, `Quot.sound`; 0 non-standard.
- [x] **Proposition 2 from a good Σ¹₂ well-order** (added 2026-12-11, `GoodWellOrder.lean`, 300 lines, 18 theorems). `V = L` is not available, so its one consequence used by the paper proof is a hypothesis (`GoodSigma12WellOrder`: a well-order of the reals with Σ¹₂ graph whose predecessors of `x` are uniformly the columns of a Σ¹₂(x) real). From it: any two reals are comparable under level-2 naming (`prop2`), DA₂ fails, ∫∫ 1[y ∈ f₂(x)] = 0 while μ{x : y ∈ f₂(x)} = 1 for every y (`prop2_integrals`), and CH (`continuumHypothesis`). Boldface (`V = L[a]`) form `prop2_boldface` = the converse half of Theorem 8. Level-2 names are real Σ¹₂ formulas of Foundation's second-order arithmetic with number constants. Rebuilt 3057 jobs; audit 178 constants, 0 non-standard. Not in Lean: that `V = L` gives such a well-order (needs `L`).
- [x] **MDA₂ from Σ¹₂ measurability** (added 2026-12-12, `Sigma12Measurable.lean`, 9 theorems). Hypothesis: every Σ¹₂ set of reals is measurable. Then almost every pair is mutually level-2 unnameable (`mda2`), and a good Σ¹₂ well-order refutes the hypothesis (`not_sigma12Measurable_of_good`). Both sides of level 2 are now in Lean, each from its own hypothesis. Audit 188 constants, 0 non-standard. Not in Lean: that large cardinals give Σ¹₂ measurability.
- [~] **Proposition 2 from `V = L`** (added 2026-12-14, `FromVEqL.lean`, 119 lines, 5 theorems). The well-order is Gödel's `<_L` of the reals (§2g), and from `VEqL.{0}` alone it is total, well-founded and has countable initial segments; so from `V = L` alone `{(x, y) : y <_L x}` is a Sierpiński set, darts at it have iterated integrals 0 and 1, and AX fails (`realLt_integrals`, `not_freilingAX_of_VEqL`). Proposition 2 for level-2 *naming* follows from `VEqL.{0}` plus one named hypothesis, `AddisonDefinability` (`<_L` has a Σ¹₂ graph and is good), via `goodSigma12WellOrder_of_VEqL` and `prop2_of_VEqL`. Not in Lean: Addison's theorem itself (needs the internal, absolute `L`; see CONSTRUCTIBLE-LEAN.md step 3). Rebuilt 3079 jobs with constructible-lean as a path dependency; audit 201 constants, 0 non-standard.

### 2g. Gödel: V = L implies CH. Complete for CH. Added 2026-12-12.

[constructible-lean/](constructible-lean/README.md): 9 modules, 1,657 lines, 127 theorems and
lemmas (7 modules, 1,166 lines, 80 before 2026-12-14), Lean 4.32.2 + Mathlib `905b958` only. Report: [CONSTRUCTIBLE-LEAN.md](reports/CONSTRUCTIBLE-LEAN.md).
The first `L` in this repository: built inside Mathlib's `ZFSet`, with formulas and
satisfaction at the Lean level, so no syntax is coded inside sets.

- [x] Definable powerset `Def`, hierarchy `L_α` (zero, successor, limit), transitivity, `L_α ⊆ V_α`, ordinals of `L_α` = ordinals `< α`, `|L_α| = |α|` for infinite `α`.
- [x] Mostowski collapse in `ZFSet`, Tarski–Vaught, satisfaction under `∈`-isomorphisms.
- [x] **Condensation for reals** (`constructibleRealsCountableLevel`, ZF): every constructible subset of ω is in `L_{ω₁}`.
- [x] **V = L ⇒ CH** (`continuum_eq_aleph1_of_VEqL`; `mk_real_eq_aleph1_of_VEqL : VEqL.{0} → #ℝ = ℵ₁`). `V = L` is the hypothesis `VEqL` ("every `ZFSet` is constructible"), which Lean neither proves nor refutes.
- [x] Build receipt (1,703 jobs) and axiom audit: 210 public constants, only `propext`, `Classical.choice`, `Quot.sound`; 0 non-standard.
- [x] **Gödel's well-order `<_L`** (added 2026-12-14, `Order.lean`, `Reals.lean`, 491 lines, 47 theorems): least level, then least defining code (formula number, then parameters in shortlex `<_L`). Well-founded and total on `L` (`wellFounded_LtL`, `LtL_trichotomous`); each `L a` an initial segment; on the reals every proper initial segment of a constructible real is countable (`countable_realLt`), and `VEqL → <_L` well-orders all of `ℕ → Bool` (`realLt_wellOrder_of_VEqL`). Rebuilt 1,706 jobs; audit 272 constants, 0 non-standard.
- Not yet: the inner-model form "`L ⊨ V = L + CH`"; GCH; Addison's theorem that `<_L` is good Σ¹₂ (the named hypothesis `AddisonDefinability` of `freiling-lean/FromVEqL.lean`; what its proof needs is listed in CONSTRUCTIBLE-LEAN.md, next steps, step 3).

### 2h. Random real: Lemma 0 and the null tests (line 3). Complete for its scope. Added 2026-12-12.

[random-real-lean/](random-real-lean/README.md): 4 modules, about 480 lines, 39 theorems,
Lean 4.32.2 + Mathlib 905b958 only (Lean target 7, §5). Report:
[RANDOM-REAL-LEAN.md](reports/RANDOM-REAL-LEAN.md).

- [x] Fair coins on 2^ω (`coin`), the flips `f_F`, `h_k`, `σ`; every flip preserves `coin`.
- [x] **Lemma 0** (`zero_or_one_of_flipInvariant`, `coin_zero_or_one`): a (null-)measurable set with `μ(C Δ f_F⁻¹C) = 0` for every finite `F` has measure 0 or 1, for any probability measure preserved by finite flips.
- [x] Theorem 2(b), measure part (`not_flipInvariant_of_complement_swap`): no set is flip-invariant and swapped with its complement by `σ`.
- [x] **Proposition 3 null tests** (`coin_inter_finite_eq_zero`, `coin_diff_finite_eq_zero`) and the countable-family form (`coin_ae_splits`).
- [x] Theorem 1 Step 3 (`coin_tailFlip_inter_pos`, `not_of_tailFlip`, `not_complement_of_tailFlip`).
- [x] Build receipt (2985 jobs, 0 warnings) and axiom audit: 62 constants, 0 non-standard.

### 2i. Lemma M projection lemmas (line 1). Complete for its scope. Added 2026-12-14.

[core-lean/LemmaMProjections.lean](core-lean/LemmaMProjections.lean): 377 lines, 17 theorems,
core Lean 4.32.2, no Mathlib (Lean target 4, §5). Report:
[LEMMA-M-PROJECTIONS-LEAN.md](reports/LEMMA-M-PROJECTIONS-LEAN.md).

- [x] §1.4: ≤_S on R ⋉ 𝐏 is a preorder; coordinates switched off by q carry no information.
- [x] Lemma 1.1(i): (q, p) ↦ q is a projection S → R.
- [x] **Lemma 2.1** (`lemma_2_1`): the identity R × 𝐏 → S is a projection.
- [x] **Lemma 2.2** (`lemma_2_2`): for q₀(t₀) = 0, σ is a projection (R↾q₀) × 𝐏^{(t₀)} → S↾(q₀, 1).
- [x] Order part of the projection lemma: dense sets pull back; projections compose.
- [x] `PatchLegal` discharged (2026-12-15): [lemma-m-lean/LemmaMSupports.lean](lemma-m-lean/LemmaMSupports.lean) (124 lines, 6 theorems, Mathlib) proves it for countable `R`-domains and field supports `< κ i` with `ℵ₀ < κ i`, giving Lemmas 2.1 and 2.2 with no other hypothesis. Audit: [lemma-m-lean/AuditLemmaM.out.txt](lemma-m-lean/AuditLemmaM.out.txt), standard axioms only.
- Not in Lean: the orders on the P_t stay abstract preorders. No forcing, genericity, closure, Corollary 2.3, Lemma M′ or Lemma 2.4.
- [x] Build receipt and axiom audit: [2026-12-14-lemma-m/](receipts/2026-12-14-lemma-m/). 84 constants, only `propext`, `Classical.choice`, `Quot.sound`; 0 non-standard.

### 2j. Finite shadows: Lemma 1, Proposition 2, Theorem 4 (line 6). Complete for its scope. Added 2026-12-14.

[finite-shadows-lean/](finite-shadows-lean/README.md): 3 modules, 647 lines, 26 theorems
and lemmas, Lean 4.32.2 + Mathlib 905b958 only (Lean target 5, §5). No unproved
hypotheses.

- [x] **Lemma 1 (Hall)** (`splits_iff_density`): a split with load `k` exists iff every set of slots `T` traps at most `k·#T` points. From Mathlib's Hall marriage theorem.
- [x] Upper bound of §7 (`splits_of_two_pencils`, `three_clouds_upper`): two separating centres and `n ≤ 4k²` give load `≤ k`, any number of centres.
- [x] **Theorem 4** (`three_clouds_theta_sqrt`, `real_three_clouds_theta_sqrt`): for `∞_x, ∞_y, O`, `√n/4 < f₃(n) ≤ ⌈√n/2⌉`; the grid `{(2^i,2^j)}` forces `t² ≤ k(4t−1)` (`grid_splits_le`). Over any char-0 field and `ℝ`. The slot encodings are checked against lines (`line2_eq_iff`, `pencilLine_eq_iff`).
- [x] **Proposition 2** (`prop2_two_clouds`): `lcm(1..2t) ∣ N+1` ⇒ load `≥ t/2` for the clouds around `(−1,−1)`, `(N,−1)` on `{0..N}²`; unbounded on grids (`two_clouds_grid_unbounded`).
- Not in Lean: projective invariance (other non-collinear triples), the exact grid load `⌈t²/(4t−1)⌉` (script), the `ln N` rate in Prop 2 (needs the prime number theorem).
- [x] Build receipt (1246 jobs, 0 warnings) and axiom audit: 62 constants, 0 non-standard.

### 2k. Chain-name counterexample to Conjecture 5.2 (line 3). Combinatorial core. Added 2026-12-15.

[core-lean/RigidChainName.lean](core-lean/RigidChainName.lean): 377 lines, 15 theorems,
core Lean 4.32.2, no Mathlib (Lean target 9, §5). Report:
[RIGID-CHAIN-NAME-LEAN.md](reports/RIGID-CHAIN-NAME-LEAN.md).

- [x] Prop 2.1(a), global (`chain_flip`): one null-to-(1,0) switch flips every later chain sum.
- [x] Prop 2.1(b), structured (`second_difference`, `not_constant`): the second difference across a split is (α z_a ⊕ α z′_a)(β u_{a+1} ⊕ β u′_{a+1}).
- [x] Prop 2.1(c), stage-rigid (`chain_split`, `tail_equiv_iff`): heads are tail-equivalent iff they agree on Q_{K′} and α at block K′−1.
- [x] Prop 2.2 (`chain_const_on_tree`, `chain_stable`, `tree_full_projection`): the name is constant on the no-adjacent-departure tree, which has full projection.
- Not in Lean: weights, the ideal, positive sets, KL and Theorems A, B, D; the passage to Corollary 2.3 is the paper's.
- [x] Build receipt and axiom audit: [2026-12-15-rigid-chain/](receipts/2026-12-15-rigid-chain/). 57 constants, only `propext`, `Classical.choice`, `Quot.sound`; 0 non-standard.

### 2l. Laver interleaving, Lemma 1 (line 3). Complete for its scope. Added 2026-12-15.

[laver-lean/LaverInterleave.lean](laver-lean/LaverInterleave.lean): 614 lines, 38 theorems,
Lean 4.32.2 + Mathlib 905b958 (Lean target 8, §5). Report:
[laver-lean/README.md](laver-lean/README.md). No unproved hypotheses.

- [x] The coding `b`, `F`; both interval patterns (`inter_finite_of_pattern`, `union_cofinite_of_pattern`).
- [x] **Lemma 1** (`exists_inter_finite`, `exists_union_cofinite`): every Laver tree has branches with `F(x) ∩ F(y)` finite, and branches with `F(x′) ∪ F(y′)` cofinite. The two-branch construction is in Lean.
- [x] Consequence (`not_measured`): for a nonprincipal ultrafilter, `A_U` contains no `[S]` and is disjoint from no `[S]`; instance with the full tree and `hyperfilter`.
- Not in Lean: definability of `A_U`, Laver measurability, Laver forcing, Theorem 2.
- [x] Build receipt (828 jobs) and axiom audit: [laver-lean/AuditLaver.out.txt](laver-lean/AuditLaver.out.txt), 101 constants, 0 non-standard.

### 2m. Zermelo levels inside V_{ω+ω} (line 7). Stage 1 of target 10. Added 2026-12-15.

[rayo-lean-boolos/RayoBoolos/ZermeloLevels.lean](../../large-numbers/rayo-lean-boolos/RayoBoolos/ZermeloLevels.lean): 421 lines, 24 theorems,
Lean 4.32.2 + Mathlib 905b958, in the `SF` syntax of `PureSetNumerals.lean`. Built Mathlib-only from
[zermelo-levels-lean/](zermelo-levels-lean/) (no Foundation needed). Report:
[zermelo-levels-lean/README.md](zermelo-levels-lean/README.md). No unproved hypotheses.

- [x] §2 Fact 1 of the Zermelo note: `levF k` defines `V_{ω+k}` inside `V_{ω+ω}` (`sat_levF`), of size exactly 387 + 88k (`size_levF`). `V_ω` is defined as the hereditarily finite sets, `∀x (x ∈ W ↔ Fin(x) ∧ x ⊆ W)` (`sat_vOmegaF`), with no transitive closures.
- [x] Relativisation (`sat_rel`, `size_rel_le`): bounding every quantifier by `x_w` costs at most 5× the size.
- [x] **Lifting names** (`names_nameUp`, `zermelo_levels`): a name of size n for m over `V_{ω+k}` gives one of size ≤ 5n + 88k + 404 over `V_{ω+ω}`, so `Z(5n + 88k + 404) ≥ N₁^{V_{ω+k}}(n)`. Also over the whole universe (`zermelo_levels_univ`).
- Not in Lean: the strict inequality of Theorem 1 and Theorem 2. Both need a satisfaction relation for `V_{ω+k}` coded as a set (§2 Facts 2–3) and finite type theory `L_ω`; neither exists in the repository yet.
- [x] Build receipt (991 jobs) and axiom audit: [zermelo-levels-lean/AuditZermeloLevels.out.txt](zermelo-levels-lean/AuditZermeloLevels.out.txt), 62 constants, 0 non-standard.

## 3. Checked by script, not by Lean

These are Python checks. They test finite cases or count symbols. They are
evidence, not proofs.

- [~] `ch-naming/ch_formula.py`, `ch-naming/both_sides.py`: symbol counts. CH in 535 Rayo symbols, the CH-dependent name in 1,147, and the counts for the Π²₁ sentences. Building blocks tested in V_4. (Line 7, line 1) The 535 and 1,147 counts and the meaning of both formulas are now in Lean (§2e); the Π²₁ counts of `both_sides.py` are not.
- [x] `lemma-m/projection_check.py`: projection Lemmas 2.1, 2.2 of the Lemma M note on finite toy posets; a mutant order fails. (Line 1) Now in Lean for arbitrary posets (§2i), with the support step as a named hypothesis.
- [~] `numerosity/laver_interleave_check.py`: Laver interleaving, Lemma 1 (320 trials); now in Lean (§2l). `numerosity/finite_checks.py`: finite numerosity facts. (Line 3)
- [ ] `killer-hunt/steering_check.py`: Theorem J (steering) on finite trees. (Line 3)
- [ ] `history-name/cheap_threshold_check.py`, `history-name/staged_tree_check.py`: history-name key lemma. (Line 3)
- [ ] `key-lemma-all-names/pair_compensation_check.py`, `uniform-key-lemma/collapse_repair_check.py`, `rigid-global-names/rigid_names_check.py`: key-lemma notes and the Conjecture 5.2 counterexample. (Line 3)
- [ ] `ch-shadows/*.py` (11 scripts): cloud decompositions, the three-cloud bound, four-cloud searches and certificates. (Line 6)

Each of these is a natural T1 Lean target, because the statement is already
finite and already pinned down by code.

## 4. What is missing, by line

The CH notes carry 479 labelled results (theorems, propositions, lemmas,
corollaries, claims and conjectures). The table counts those that have no
Lean proof yet, by line of work, with the tier of the gap (§1).

| Line | Notes in [`../proofs/`](../proofs/) | Not in Lean | Tiers |
|---|---|---|---|
| 1. The price of the continuum | `CH-PRICE-BOTH-SIDES.md`, finite-`ℵ_n`, `ℵ_{ω+1}`, `ℵ_{ω+n}`, `ℵ_{ω·2+1}` notes | about 90 | T1 for the order-theoretic steps, T2 for the ZFC halves of each route, T4 for the models |
| 2. CH as compression (J1) | `CH-AS-COMPRESSION.md`, `J1-STATUS-AND-CONDITIONAL-THEOREM.md`, Question F notes | about 120 | T2, T4 |
| 3. Nameable ultrafilters, numerosity, Cichoń | ultrafilter, numerosity, key-lemma notes | about 150 | T1 for finite combinatorics, T2, T4 |
| 4. Freiling's darts as naming | `FREILING-DARTS-AS-NAMING.md` | about 30 | T1 |
| 5. Reals that escape naming | `REALS-THAT-ESCAPE-NAMING.md` | about 10 | T2 |
| 6. Finite shadows of CH | `FINITE-SHADOWS-OF-CH.md` | 3 | T1 |
| 7. Zermelo naming and CH in symbols | `ZERMELO-UNIVERSE-NAMING.md`, `CH-AND-NAMING.md` | about 20 | T1, T2 |
| 8. Records across universes, Jensen | `SECOND-ORDER-RECORDS-ACROSS-UNIVERSES.md`, Jensen notes | about 40 | T3, T4 |
| 9. Predicativism and two notions of size | `LADDER-WITHOUT-COMPLETED-INFINITY.md`, `TWO-NOTIONS-OF-SIZE-AND-CH.md` | about 6 | T4 |

## 5. Reachable targets, in order

If the aim is more CH mathematics in Lean, these are the T1 items, best
first. Each is a separate piece of work.

1. - [x] **Build receipt for `FiniteAlephAmalgam.lean`.** An hour. It turns the one existing CH-price Lean file from "Codex says it compiles" into a receipt. Done 2026-12-09, together with the Zermelo files: [FINITE-ALEPH-AND-ZERMELO-LEAN-RECEIPT.md](reports/FINITE-ALEPH-AND-ZERMELO-LEAN-RECEIPT.md). Both build, 0 non-standard axioms.
2. - [x] **CH\* means CH.** Done 2026-12-10: `CHStar.lean`, see §2e and [CH-STAR-LEAN.md](reports/CH-STAR-LEAN.md). Prove that the 535-symbol sentence of CH-AND-NAMING.md holds in a good universe containing ℝ and its power set iff CH does, and that its size is 535, in the `SF`/`BF` syntax of `PureSetNumerals.lean`. This is the first Lean theorem here that would mention the continuum. Mathlib has `Cardinal.continuum` and `ZFSet`.
3. - [x] **König: c ≠ ℵ_ω.** Done 2026-12-10, §2d: `konig-lean/KonigContinuum.lean`, from Mathlib's `lt_power_cof_ord`. Short, and it closes the "ℵ_ω is impossible" claim of line 1.
4. - [x] **Lemma M, projection Lemmas 2.1 and 2.2** as abstract order theory, in the style of `FiniteAlephAmalgam.lean`. Done 2026-12-14, §2i: `core-lean/LemmaMProjections.lean`, see [LEMMA-M-PROJECTIONS-LEAN.md](reports/LEMMA-M-PROJECTIONS-LEAN.md). Also Lemma 1.1(i) and the preorder fact; the support step `PatchLegal` is proved in `lemma-m-lean/LemmaMSupports.lean` (2026-12-15).
5. - [x] **Finite shadows, Theorem 4** (three clouds, f₃(n) = Θ(√n)), then Lemma 1 (Hall) and Proposition 2. All finite; Mathlib has Hall's theorem. Done 2026-12-14, §2j: [finite-shadows-lean/README.md](finite-shadows-lean/README.md). All three, unconditional; projective invariance and the ln N rate stay on paper.
6. - [x] **Freiling, the ZFC part.** Done 2026-12-10: [freiling-lean/README.md](freiling-lean/README.md), §2f. Sierpiński's equivalence (¬CH iff the symmetric dart axiom) and Proposition 1 (MDA₁), with the Σ¹₁ ⇒ analytic bridge added 2026-12-11. Cardinal arithmetic and well-orders of ℝ. Also 2026-12-11: Proposition 2 from a good Σ¹₂ well-order taken as a hypothesis (§2f).
7. - [x] **Random real, Lemma 0** (a flip-invariant measurable subset of 2^ω has measure 0 or 1) and the null tests of Proposition 3. Done 2026-12-12: [random-real-lean/README.md](random-real-lean/README.md), §2h. Also Theorem 1 Step 3 and the measure part of Theorem 2(b).
8. - [x] **Laver interleaving, Lemma 1** of LAVER-COMPLEMENTATION.md: trees and interval codings only. Done 2026-12-15, §2l: [laver-lean/README.md](laver-lean/README.md). Both halves and the ultrafilter consequence, no hypotheses.
9. - [x] **Rigid global names:** the chain parity-of-ANDs counterexample to Conjecture 5.2. Done 2026-12-15, §2k: `core-lean/RigidChainName.lean`, see [RIGID-CHAIN-NAME-LEAN.md](reports/RIGID-CHAIN-NAME-LEAN.md). The finite combinatorics of Props 2.1 and 2.2; weights and KL stay on paper.
10. - [~] **Zermelo Theorems 1 and 2** (T2, but on top of Lean we already have): Z beats all finite orders; the truth step repeats inside V_{ω+ω}. Stage 1 done 2026-12-15, §2m: each `V_{ω+k}` is defined in `V_{ω+ω}` at size 387 + 88k, and names over `V_{ω+k}` lift at cost 5n + 88k + 404. Open: a set-coded satisfaction relation for `V_{ω+k}`, which both theorems need for their Berry step.
11. - [x] **Gödel: V = L ⇒ CH.** Done 2026-12-12, §2g: [constructible-lean/README.md](constructible-lean/README.md). `L` built in Mathlib's `ZFSet`, condensation for reals proved, CH from the hypothesis `VEqL`. Not on the original list (L was rated T4); next: GCH, then Addison's good Σ¹₂ well-order, which would turn Freiling Proposition 2's hypothesis into `V = L`. 2026-12-14: `<_L` done and wired into Proposition 2 (§2f, §2g); only `AddisonDefinability` is left.

Not planned: any Π²₁ route as a consistency theorem (T4), and
Theorem A (T4). The honest ceiling for the CH-price line without a forcing
library is the T2 layer: define Σ²₁ and Π²₁ sentences in Lean and prove the
ZFC implications, such as "σ⁽ⁿ⁾ ∧ c ≥ ℵ_n → c = ℵ_n" and Theorem 4.2 of the
ℵ_{ω+1} route. That would machine-check the half of each route that is a
proof in ZFC and leave the model construction on paper.

