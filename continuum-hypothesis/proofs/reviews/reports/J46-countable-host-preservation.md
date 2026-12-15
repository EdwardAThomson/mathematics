# J46 — Referee report on PR 233 (countable host preservation)

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

**Independent AI referee pass (Claude).** It is not human refereeing
and not formal verification. Nothing here upgrades any result to
verified.

- Reviewed file: `large-numbers/COUNTABLE-HOST-PRESERVATION.md`
- Branch `codex/countable-host-preservation`, reviewed commit
  **`2d85bd4f05139c31e496a680fa4bb6fedc1bbdf9`** (this equals the expected head).
- Method. The adversarial checklist in Appendix A was frozen before
  the detailed passes began. Pass 1 (§§2–4) was done twice. One run was
  mine. The other was an independent subagent that saw only the note and
  F §2, not my conclusions. Its findings are merged below and attributed.
  A second subagent ran the literature search (Pass 4). The original
  proof was not edited.
- Abbreviations. F = FINITE-SUCCESSORS-AFTER-OMEGA.md, R =
  ALEPH-OMEGA-PLUS-ONE-ROUTE.md, #112 = J2-STAGE-ONE-ITERATION-NOTES.md,
  #113 = J2-COHERENT-CERTIFICATE-GUARD-NOTES.md.

**Summary: 0 FAILS, 8 FIXes (all wording or a missing explicit lemma).**
Several inherited inputs are NOT CHECKED here. They are listed in §5.

---

## 1. Pass 1 — preservation (§§2–4)

| # | Claim | Verdict | Justification / repair |
|---|---|---|---|
| 1.1 | §2: χ(λ) is well defined, regular, and ω₁ ≤ χ < ρ | HOLDS | e is injective into ω, so the set {η : e(η) < e(λ)} is finite. Every candidate is ω₁ or a successor cardinal of L, so it is regular. Every host below λ = ρ⁺ is a successor cardinal, and ρ is a limit cardinal, so every such host is < ρ. |
| 1.2 | §2 priority observation | HOLDS | Let λ > p in the interval. If ρ is regular then χ = ρ ≥ p. If ρ is singular then p is among the maximised η. The second clause follows from the same argument with e(λ) > e(p) in place of minimality. **FIX 1:** say that "larger" means cardinal order. |
| 1.3 | §3: P_λ is < χ-closed, including with one field deleted | HOLDS | A run of length < χ has a supremum of cofinality < χ. Targets lie in E^λ_χ (or in E^λ_ρ when ρ is regular). Supports stay < λ by regularity. |
| 1.4 | §3 local lemma, regular ρ | HOLDS | The models are < ρ-closed and of size ρ, taken at cofinality-ρ points of a closed λ-chain. This uses only ρ^{<ρ} = ρ, which survives because no new < λ sequences are added. The spare and omitted targets have pairwise bounded intersections, and the bounds lie in M ∩ λ = δ. Supports in M are ⊆ M because ρ ⊆ M. |
| 1.5 | §3 local lemma, singular ρ, distributivity | HOLDS | Take M of size τ_l, closed under < τ_l sequences, with cf δ = τ_l ≠ χ. Nonreflection gives a club E ⊆ δ disjoint from S. Interleaving gives e_ξ < s_ξ < e_{ξ+1}, so every limit supremum lies on E, including at limits of cofinality χ. The endpoint δ misses S by its cofinality. The ω groups are joined by a ground ω-run. Both reviewers checked this independently. |
| 1.6 | §3 local lemma, singular ρ, omitted target via square coherence | HOLDS | δ ∈ T ⊆ S forces otp(C_δ) = ν₀, the constant slice value, with ν₀ < ρ and cf ν₀ = χ. So the χ-sequence in ν₀ lies in M. Every proper initial run is definable from some C_β = C_δ ∩ β ∈ M. No countable closure of M is needed, and none is available, since ρ^ω = ρ⁺. Limit suprema have cofinality < χ. **FIX 2** (subagent): replace "order type of C_δ is ≤ ρ" by "= ν₀ < ρ with cf ν₀ = χ". |
| 1.7 | §4 tail claim: finitely many factorizations | HOLDS | The successive priority minima p₁ > p₂ > … strictly decrease as ordinals, so the descent ends at a. Limit points do not matter. Traces: (i) α = ω² with e(ℵ_{ω·n+m}) = 2ⁿ3ᵐ and a = ℵ_{ω·3+5} gives 2 splits (subagent). (ii) I tested an adversarial e that makes ℵ_{ω·k+1}, k = N, N−1, …, successive minima. The chain is long but finite. α = ω^ω is identical. |
| 1.8 | §4: every factor is a ground subproduct with the claimed closure in the intermediate model | HOLDS | The factors are (p₁,K), P_{p₁}, (p₂,p₁), P_{p₂}, …, P_a. Each is an L-product over an L-set of hosts. After [p_k,K) there are no new sequences of length < p_k. So every run of length < p_{k+1} in (p_{k+1},p_k) is a ground run with a ground bound. No forcing notion is silently re-evaluated: the conditions are ground objects, because they are coded by ≤ ρ ordinals. |
| 1.9 | §4 cardinals, before any regularity is used | HOLDS | ω₁: countable closure. λ = ρ⁺ with ρ singular: König, using only countable closure. ρ regular: tail claim, then the Δ-system argument in the tail model, plus \|P_{<ρ}\| ≤ ρ^ω = ρ; so P_{≤ρ} is λ-cc. K: empty tail or König. K⁺: \|P\| ≤ K^ω = K. There is no circularity, because the tail claim uses only its own internal regularity. |
| 1.10 | §4 omission above a singular predecessor | HOLDS, **FIX 3** | b = χ⁺ is a host < ρ. Q = {η ∈ (b,ρ) : e(η) > e(b)} is < b-closed, which survives the tail. The leftover factor (hosts ≤ b, plus finitely many exceptions) has L-size ≤ b⁺·(finite) < λ, hence is λ-cc. Order: tail × Q × leftover, by the product lemma. **FIX 3:** the step "Q preserves T ⊆ E^λ_χ" is the one load-bearing step that §4 only gestures at ("the square initial-segment argument of §3"). State it as a lemma: *over a model with no new < λ sequences in which λ is regular, every ≤ χ-closed ground forcing preserves each stationary T ⊆ S.* Two independent proofs work. (a) Square coherence, as in 1.6, with the chosen lower bounds at every limit ≤ χ. (b) Continuous chains of < χ-closed models of size < λ, using μ^{<χ} < λ for μ < λ, which holds in the tail model. Proof (b) does not need T ⊆ S. The subagent proposed only (a) and remarked that ≤ χ-closure alone fails for arbitrary stationary sets. That is true only without the cardinal arithmetic, which is available here. |
| 1.11 | Hidden GCH / square / closure in intermediate models | HOLDS | Every arithmetic fact used (ρ^{<ρ}, τ^{<τ}, μ^{<χ}, \|P_{<ρ}\|, (b⁺)^ω) concerns exponents below the current cut, or is computed in L and transported by ground bijections. Square and diamond are used only as L-objects. |
| 1.12 | b = χ⁺ boundary | HOLDS | If χ = ω₁ then b = ω₂, which is a host. If χ is a host η then b = η⁺, which has a successor index below the limit ρ. Every host in (b,ρ) lies in Q or among the < e(b) exceptions, so nothing is missed. |

**Verdict A (local lemma): HOLDS**, subject to FIX 2.
**Verdict B (countable-host preservation): HOLDS**, subject to FIXes 1 and 3. This verdict does not depend on §§5–6.

## 2. Pass 2 — coding and realisation (§§5–6)

| # | Claim | Verdict | Justification / repair |
|---|---|---|---|
| 2.1 | Direct start at ω₂ | HOLDS | Under GCH in L, branches through 2^{<ω₁} give an almost-disjoint family of length ω₂ on ω₁. That family is used only for club codes at ω₂, and it is read in the sentence from the labelled L_K. **FIX 4:** §1 says "the first ω₁-sized coding family". Say instead "a family of ω₂ subsets of ω₁". |
| 2.2 | Ordinary sections, ρ a successor ≥ ω₂ | HOLDS | D_ρ = ρ⁺×ω×ω₁ supplies s = ρ⁺ sections. Sections are pairwise distinct by density at a fresh γ. B-families come from initial segments under the fixed ground h, as in F §4. |
| 2.3 | Chunk rule, ρ singular | HOLDS | The selection of η_i is arithmetic in the presentation, increasing and cofinal. In L, \|∏η_i⁺\| = ρ^ω = s. The branches have <_L-type s, so f(ξ,k) is defined. p_i is injective on prefixes, so distinct branches have disjoint tails past their splitting level. Shared early coordinates are harmless, because the output is a lim-sup. The saturated projection onto Add(ω₁,1)^n assigns private tails at fresh γ. The quotient is countably closed by the extend-or-conflict argument. This generalises R §3.2 from η_i = ℵ_{n_i} to arbitrary hosts without change. |
| 2.4 | Top-slot Suslin products survive the quotient | HOLDS, **FIX 5** | The cited fact is standard: countably closed forcing preserves Suslin trees, and also finite products of them, by the usual countable-model argument with nodes at level δ = M∩ω₁ generic over M. **FIX 5:** cite R §3.2 (lines 234–244) explicitly instead of writing "they survive the quotient". |
| 2.5 | Separation of the ordinary, chunk and top-slot requirements | HOLDS | Each requirement is a separate density or projection argument on the one bit forcing. "Joint independence between sizes is unnecessary" is correct: decoding at a host needs only pairwise distinctness at that size, and the trees need mutual genericity only within the finitely many top slots. |
| 2.6 | Switched order and transfer through projections | HOLDS (inherited F §3) | One deletion per omitted target. The bits are forced last. The bit forcing is countably closed and ω₂-Knaster by CH, so it preserves stationary subsets of every host ≥ ω₂. Stationarity in the bigger model descends to the projected model. |
| 2.7 | Club and switch codes; #112 at length K | HOLDS as used; #112 internals NOT CHECKED | The countable-support coding product is countably closed and ω₂-Knaster, and the real-coding product is ccc. #112 needs K regular with cf K > ω and K^ω = K, and both hold for every α here. Marker states persist through ccc forcing. |
| 2.8 | Lemma M | N/A | 233 has no bottom Lemma M cascade, and the F §6 transcript challenge T is correctly dropped. This is a genuine simplification over F, R, #226 and #228. |
| 2.9 | First erroneous host in cardinal order | HOLDS | Hosts are cardinals, so any nonempty set of erroneous hosts has a cardinal-least element. Every decoder at host λ (sections at ρ, chunks at η_i < ρ, the ground family at ω₂) reads only raw bits of strictly lower hosts, and those bits are correct. Priority numbers play no role. |
| 2.10 | Arbitrary wrong guesses, including errors at infinitely many hosts | HOLDS | Only the least error is used. Entries outside the labelled D_λ are ignored. A false one is answered by alternative 1, because its target is stationary. A false zero is answered by alternative 2 with the scheduled real r_t, whose decoded club is the true one because all lower bits are correct. |

**Verdict C (coding and realisation): HOLDS on paper**, with FIXes 4 and 5. It inherits F §§3–6, R §3.2, #112 §§2–5, #113 §§3–4 and CH-PRICE §5k (see §5 below).

## 3. Pass 3 — logic and scope

| # | Claim | Verdict | Justification / repair |
|---|---|---|---|
| 3.1 | Lower census is Σ²₁, including at limits | HOLDS | Base case: the domain is countable. Successor γ+1: a well-order with every proper initial segment of size ≤ ℵ_γ. Limit β: a countable cover indexed along a cofinal sequence. This is correct because β is countable, so cf ℵ_β = ω, and a countable union of sets of size < ℵ_β has size ≤ ℵ_β. Well-foundedness of a set-of-reals relation is stated as "no real-coded descending ω-sequence" (DC), so the matrix stays first-order over reals. The pass-4 subagent independently confirmed the Σ²₁ baseline. |
| 3.2 | Upper sentence is Π²₁ | HOLDS | It is ∀U,J,W ∀x ∃s ∀D. As in F §6, choice collects the refutations of every s into one challenge set, which then moves ahead of ∀x. No existential set quantifier and no uniform satisfaction predicate appear. The decoders (bounded intersection, lim-sup chunks, Jech unions over ground dense conditions) quantify only over reals and labels. |
| 3.3 | Labelled hierarchy, alignment, transcript | HOLDS as used; #113 internals NOT CHECKED | The new element is countably many labels, coded by one real, and tested by induction along the fixed order (ω at 0, next L-cardinal at successors, supremum at limits). Inside ZFC this induction is legitimate because the order is provably a well-order. **FIX 6:** state that alignment at limit labels is automatic from alignment below. |
| 3.4 | Soundness in arbitrary ZFC models vs realisation | HOLDS | Soundness uses only the true pattern W: alternative 1 fails against a club challenge, and alternative 2 would produce a real club missing a stationary target. So alternative 3 gives an injection of ℝ into K. Soundness does not need the B-families to be almost disjoint, because the decoded club is tested directly. Realisation is the separate argument of 2.9–2.10. |
| 3.5 | α = 2, ω, ω², ω³, ω^ω | HOLDS | α = 2: one host ω₂ with ρ = ω₁ and K = ω₃ from sections at ω₂, which recovers the ℵ₃ route. α = ω: hosts ℵ_n and K = ℵ_{ω+1} from chunks over ℵ_n, with no singular-predecessor host. α = ω², ω³, ω^ω: singular-predecessor hosts occur at every ℵ_{β+1} with β limit, and the K slots come from chunks. The traces of 1.7 apply. |
| 3.6 | Awkward presentation | **FIX 7** (scope) | Let ≺ be the recursive order that agrees with the usual order on ω while no ZFC-proof of 0=1 has code ≤ max(x,y), and reverses it otherwise. Arrange two terminal points so the type is ω+2 if Con(ZFC). Under ¬Con(ZFC) the tail past the least proof is an ω*-block, so the order is ill-founded. Hence ZFC ⊬ WO(≺), and over ZFC, WO(≺) is equivalent to Con(ZFC). For this presentation, the construction yields only ZFC + WO(≺) ⊢ A → c = ℵ_{ω+1}. The consistency half needs a model of WO(≺), so it is **Con(ZFC + Con(ZFC)) → Con(ZFC + A)**, not Con(ZFC) → Con(ZFC + A). §6 already restricts the unconditional scheme to presentations that ZFC proves well-ordered. **FIX 7:** §1 should repeat that restriction next to the displayed theorem, and state that the external-assumption version also changes the consistency hypothesis. The scope is then "α with some recursive presentation that ZFC proves well-ordered", roughly the ordinals below the proof-theoretic ordinal of ZFC. Every ordinal the note names is far below that. |
| 3.7 | Where recursiveness is used | — | Recursiveness is used in exactly two places. (i) Parameter-freeness: the order enters the sentence as a numeral. (ii) ZFC ⊢ WO, which makes "α" meaningful in every model. Nothing in §§2–5 uses recursiveness. Each of the following is computable from any real copy of the order: the priority e, the finiteness of lower priorities, the cofinal η_i, the census paths and the labels. |

**Verdict D (Π²₁ sentence and soundness): HOLDS**, with FIXes 6 and 7.

**Verdict E (full pricing theorem): HOLDS on paper, conditional on the inherited inputs listed in §5.** The statement should carry FIX 7's scope sentence. This is an AI referee pass, not verification.

**Verdict F (uniformity for arbitrary constructible codes): HOLDS IN OUTLINE, NOT CHECKED line by line.** Replace the numeral by a real a ∈ L coding a well-order of type α(a)+2. Every step in §§2–6 then runs with a as input: the priorities, χ, the chunk selection, census, labels and decoders. All ground choices are made in L. The construction is a single definable recursion in L with input a, so T + V=L plausibly proves the forcing statement uniformly in good a. Soundness is internal, since "a codes a well-order" is a hypothesis inside the model. Two caveats.
1. **a ∈ L is genuinely used.** Ground choices are read from the labelled L_K, so the argument says nothing for nonconstructible a.
2. **Parameter-freeness.** One obtains Π²₁(a) sentences. A parameter-free sentence needs a to be defined inside the sentence, for example by a formula over HC^L, as PR 235 proposes. Only countably many α arise this way.

This verdict says only that 233's proof is not blocked from being uniform. It does not assess PR 235's reduction, and it does not assume 235 is correct.

**Verdict G (subsumption of #226 and #228): YES at the level of statements, if 233 is correct.** #226 claims c = ℵ_{ω·n+m} for n, m ≥ 1, which is α = ω·n+m−1 ≥ ω. #228 claims ℵ_{ω²+1}, which is α = ω². Both have natural presentations that ZFC proves well-ordered. 233 neither uses nor depends on them. It uses no Lemma M bottom and no block induction, and its raised-cofinality idea generalises #228's fixed χ_r = κ_{r−1} to a priority choice. The sentences differ, so any symbol counts or specific sentences in #226/#228 are not subsumed. Neither #226 nor #228 has been refereed. Whether to keep them as alternative proofs is an open choice.

## 4. Pass 4 — literature and significance (subagent search, web only)

- **Prescribed continuum constructions (weaker).** Harrington 1977: a Δ¹₃ well-order with c large. Fischer–Friedman–Zdomskyy: Δ¹₃ well-orders with c = ℵ₃, coded by stationary sets plus almost-disjoint coding, which is the closest architectural match. Asperó–Friedman 2012. These control the value of c and the definability of a well-order. None makes one second-order sentence *imply* the value.
- **Second-order complexity of c (closer).** Woodin's Σ²₁ absoluteness (CH + large cardinals) rules out forceable Σ²₁ sentences implying ¬CH, so Π²₁ is the lowest possible level. This does not apply over L. The known sentences pinning c = ℵ₂ (ψ_AC, (*), MRP/BPFA, Caicedo–Veličković, Asperó–Larson–Moore) are first-order over H(ω₂), not lightface Π²₁ over ℝ. **Nothing was found for ℵ_n with n ≥ 3, or for ℵ_{α+1} with α infinite.**
- **Preservation tools.** Abraham–Shelah 1983 (fat-set club shooting). Cummings–Foreman–Magidor 2001 (nonreflecting sets from square at successors of singulars), which matches §3. Friedman–Wu–Zdomskyy (Δ₁ NS via club shooting over L). Ya'ar, arXiv 2209.10247 (iterated club shooting at many cardinals), the closest analogue. Easton's lemma is the template for §4. The priority-based factorisation itself was not found in print.
- **Undermining results:** none found. This is a search result, not a novelty claim. Three primary sources were checked only through abstracts or citing papers.

**FIX 8:** add a short literature paragraph (CFM for §3, Easton's lemma as the template for §4, FFZ for the coding layer, Woodin for why Π²₁ is the right level).

## 5. Inherited inputs (NOT CHECKED in this pass)

- #112 §§2–5 (stage-one iteration, Suslin switches, Baumgartner specialization). Re-read and found to HOLD as used in PR 231 (J-PR225); not re-derived here.
- #113 §§3–4 (Valid/Align guard), extended here to countably many labels (see 3.3).
- CH-PRICE §5k (injective Δ rule).
- F §6's quantifier normal form, which 233 cites rather than restates.
- Standard theorems: Jensen square and diamond in L, Jech trees, Baumgartner, the Δ-system lemma.

## 6. Strongest objection

The omission step at a singular predecessor (§4, last paragraph) asserts that the ≤ χ-closed factor Q preserves the stationary target T ⊆ E^λ_χ "by the same coherence argument", without a stated lemma. It holds, and there are two independent proofs (see 1.10). But it is the single place where the new countable-host lemma rests on an argument that is pointed to rather than written down. For χ > ω₁ it also needs either the square-approachability of S or the cardinal arithmetic of the tail model. If either were missing, the lemma would fail.

## 7. Recommended next action

Apply FIXes 1–8 in a follow-up PR stacked on `codex/countable-host-preservation` (wording only, plus the explicit lemma of FIX 3). Then a second independent referee pass is wanted on §5's chunk generalisation and the #113 guard with countably many labels, before any status file lists the pricing theorem as AI-refereed. PR 235 should be refereed separately against Verdict F.

---

## Appendix A — frozen checklist (frozen before the detailed passes)

P1 preservation: χ and priorities; termination; ground factors; local
lemma (regular and singular); cardinals before regularity; omission and
b = χ⁺; hidden arithmetic. P2 coding: start at ω₂; chunk rule; Suslin
quotient; separation of requirements; codes and #112; first error in
cardinal order; infinitely many errors. P3 logic: Σ²₁ census; Π²₁ normal
form; labels and alignment; soundness vs realisation; test ordinals and an
awkward presentation; use of recursiveness. P4 literature.
Every item was addressed above, except the inherited internals in §5.
