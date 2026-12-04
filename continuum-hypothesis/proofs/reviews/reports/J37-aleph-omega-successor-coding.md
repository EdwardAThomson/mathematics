# Codex report J37: PR #121, aleph-omega successor bundled coding

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J37 (run as a Claude thread, not Codex, as J36 was)
- PR: #121   Route to: the CH-price line (the #121 author thread is closed); master status §7
- Note: large-numbers/reviews/ALEPH-OMEGA-SUCCESSOR-BUNDLED-CODING-NOTES.md at main `663984a` (note last changed in `550da28`)
- Brief: none. Items are the note's sections, as the J37 row says: §§1–4 in full, §5 as far as §1's statement needs it (read in full anyway), §6 (the obstructions), and a literature check.
- Date: 2026-12-01
- Sources actually read: the #121 note in full; the J36 report (model for this one) and the #117 note §§2–4 for the persistent-side stem order; `J2-COHERENT-CERTIFICATE-GUARD-NOTES.md` (#113) §§3–4 (the guard, Align, Lemma 23). Literature: one web search confirmed the bibliographic data of the paper the note links (Shelah–Stanley, JSL 1995, arXiv math/9311204); its contents were **not** read. Jensen–Solovay almost-disjoint coding, Jensen's coding theorem (Beller–Jensen–Welch), König's theorem, and the closure/chain-condition preservation lemmas are from memory, against standard textbook statements.

Paper review only. No Lean. The note was written on a `codex/` branch, so this is a review by a different model from the author's. No repairs are made here.

## Summary

**What the note proves.** Over a ground V ⊨ ZFC + GCH, with θ_i = ω_i, μ = ℵ_ω, I = ℵ_{ω+1}: for any single A ⊆ μ in V there is a two-step forcing P ∗ Q such that

1. P is a full-support product of countably many finite cascades of persistent-side coding steps; it is countably closed, preserves all cardinals and all cofinalities, and has a dense suborder of size ≤ I;
2. Q is the Solovay almost-disjoint coding of one Y ⊆ ω₁, σ-centered of size ℵ₁;
3. in V[G][H] a real r recovers A, using only the fixed ground almost-disjoint families (L-least families if V has L's cardinals up to I), through a countable recursion whose transcript is unique and can be challenged by one universal set-of-reals quantifier;
4. "c ≥ ℵ_{ω+1}" is Π²₁ (negation of a Σ²₁ census for c ≤ ℵ_ω).

**What it does not prove.** It is **not** a continuum result at ℵ_{ω+1}. In V[G][H] CH holds (P adds no reals; Q is ccc of size ℵ₁), so the model has c = ℵ₁. Nothing codes I many independent payloads, no marker or stationarity system for ℵ_{ω+1} is built, and P is not claimed to be I-cc. The certificate statements in §1 bullet 3 and §5 are syntax for a hypothetical later model with c ≥ ℵ_{ω+1}; no such model is constructed. §6 records obstructions, not theorems about every possible route. The note says all of this itself, except the c = ℵ₁ point (FIX A).

**Verdict: the bounded coding result holds. 0 FAILS.** The cardinal-preservation proof (§§3–4) is correct and short: the signature count at each finite cut is done in V and is θ_{j−1}^ω = θ_{j−1} < θ_j because there are only countably many slots, and ℵ_{ω+1} survives by a clean König argument. The conclusion is very likely folklore (item L); the note's value for the project is §5's decoding syntax and §6's obstructions.

| Item | Result | Verdict | One line |
|---|---|---|---|
| 1 | §1 statement and scope | HOLDS, with FIX A | Proved as stated; add that CH holds in the final model, so the #113-style certificate clause is conditional syntax. |
| 2a | §2 ground families B_(i,η) (η < θ_{i+1}) and a_ξ (ξ < ω₁) | HOLDS | Branches of 2^{<θ_i}; common initial segments have size < θ_i, bounded in regular θ_i. |
| 2b | §2 one coding step: < θ_i-closure, density, recurrence | HOLDS | Fewer than θ_i bounded intersections are bounded in regular θ_i; recurrence is absolute. |
| 2c | §2 cascade C_m and full-support product P countably closed | HOLDS | Iteration of < θ_i-closed steps; countable full-support product of countably closed posets. |
| 2d | §2 ground forms dense; dense suborder of size ≤ I | HOLDS | Decide fields bottom-up; ≤ θ_{m+1} forms per cascade; ∏ θ_{m+1} = μ^ω = I. |
| 3a | §3 T_j < θ_j-closed; exact lifting; normalized forms dense in the actual quotient | HOLDS | Bases ≥ θ_j form an initial segment of each cascade; lift-then-normalize, as J36 item 2c. |
| 3b | §3 signature count θ_{j−1}^ω = θ_{j−1} | HOLDS | Countably many slots, ≤ θ_{j−1} stems each; CH for j = 2. |
| 3c | §3 equal signatures ⇒ compatible in the quotient (projection exactly a) | HOLDS | Same-stem side-set union; admissibility by monotonicity of the prefix; no new stem points. |
| 3d | §3 quotient θ_j-cc; P preserves θ_j regular for each finite j ≥ 2 | HOLDS | Pigeonhole on ground signatures in V[G_{T_j}], where θ_j is still regular. |
| 4a | §4 ω₁, μ and I = μ⁺ preserved | HOLDS | No new ω-sequences, so (μ^ω)^{V[G]} = (μ^ω)^V; a collapse of I gives μ^ω = μ, against König. |
| 4b | §4 cardinals and cofinalities ≥ I⁺; all cofinalities | HOLDS | Dense suborder of size I gives I⁺-cc; every ground regular stays regular. |
| 5a | §5 Q codes Y; decoding r → Y → X_(m,1) → A_m → A | HOLDS | Standard Jensen–Solovay; recurrence displayed in §2 runs upward in each slice. |
| 5b | §1/§5 canonical choice of families in L | HOLDS | (2^{θ_i})^L = θ_{i+1}^L = θ_{i+1} when V has L's cardinals there. |
| 5c | §5 Transcript(U,r,K), uniqueness, ∀K(Transcript → Test), Lemma 23 move | HOLDS | Unique by recursion on rows; ∃x∀K ⇔ ∀K*∃x by choice over the reals, exactly #113 Lemma 23. Conditional on U (FIX A). |
| 5d | §5 guard extended to labels of all finite L-cardinals, μ and I; alignment | HOLDS (sketch) | #113's argument with countably many labels; Align at I vs μ gives κ_I = ℵ_{ω+1}. Not written out, not needed for §1. |
| 5e | §5 Σ²₁ census for c ≤ μ; c ≥ ℵ_{ω+1} is Π²₁ | HOLDS | c ≤ ℵ_ω ⇔ ∃n c ≤ ℵ_n (König); the census is uniform in n. |
| 6a | §6 at cf ω, stationary = contains a tail | HOLDS | Every cofinal ω-sequence is a club. |
| 6b | §6 smaller L hosts give only μ (host, target) pairs | HOLDS | Σ_{ρ<μ} |P(ρ)∩L| = μ < I. Rules out an injection of indices only, as the note says. |
| 6c | §6 host I: a club has size I; countably many size-≤μ fragments cover only μ | HOLDS | Arithmetic correct. The requirement "witnesses of size ≤ μ" is stated, not derived (see Outside 2). |
| 6d | §6 branch family of the tree ∏_{i<k} θ_i defeats countable protection at base μ | HOLDS | B_b ⊆ ⋃_k B_{b_k}; protecting {b_k} blocks every new point of B_b. |
| 6e | §6 citation of the coding-the-universe paper | FIX B | The linked paper is Shelah–Stanley (JSL 60, 1995; arXiv math/9311204), not "Stanley". Content claim (scales at singulars) not checked. |
| L | Literature: coding one A ⊆ ℵ_ω by a real with cardinals preserved | see item L | Folklore-level; for V = L[A] subsumed by Jensen's coding theorem. No novelty claimed by the note beyond "new paper proof". |

Counts over 21 rows (L excluded): **19 HOLDS (one a sketch), 1 HOLDS with a FIX, 1 FIX, 0 FAILS, 0 NOT CHECKED.**

## Item 1: statement and scope (§1)

**Verdict:** HOLDS, with FIX A
**Where:** §1, the three bullets and the paragraph "The forcing applies to one arbitrary old A".
**Finding:** Bullets 1 and 2 are proved in §§2–5 (items 2–5a). Bullet 3's first sentence is item 5b. Its second sentence ("admits a unique decoding transcript over the real-labelled constructible codes of #113, with only a universal set-of-reals challenge") is item 5c. That clause is about a structure U that labels L_λ for some λ > I by reals, so it needs c ≥ ℵ_{ω+1}. In V[G][H] c = ℵ₁: V ⊨ GCH, P is countably closed so adds no reals, and Q is ccc of size ℵ₁, so it has ℵ₁^ℵ₀ = ℵ₁ nice names for reals. So no valid U of the required length exists in the model the note builds. The clause is correct as a statement about the decoding syntax, and §5 says "for a valid U in the range c ≥ ℵ_(ω+1)", but §1 does not say that the range is empty in this model.
**Fix:** FIX A. After §1's last paragraph add: "In V[G][H] CH holds (P adds no reals, Q is ccc of size ℵ₁). The transcript and certificate clauses of bullet 3 and §5 are therefore syntax for a later model with c ≥ ℵ_{ω+1}; they are vacuous in this one."
**Consequence:** none for §§2–4. It fixes how the status files may describe #121.
**Confidence:** high.

## Item 2: the bundle of finite cascades (§2)

**Verdict:** HOLDS (rows 2a–2d)
**Where:** §2 and "Ground forms and size".
**Finding.**

(a) Under GCH the binary tree 2^{<θ_i} has θ_i nodes and 2^{θ_i} = θ_{i+1} branches. Each branch has θ_i nodes, so its image is unbounded in regular θ_i; two branches share a proper initial segment, of size < θ_i, hence bounded. The index set θ_{i+1} matches the targets: A_m ⊆ θ_{m+1} at base θ_m, then X_(m,i+1) ⊆ θ_{i+1} at base θ_i. An almost-disjoint family of size ℵ₁ on ω exists in ZFC.

(b) A condition at base θ_i is (s, F), s a bounded stem of size < θ_i, F ⊆ target of size < θ_i; extension end-extends s, enlarges F, and new stem points avoid B_(i,η) for η ∈ F. A descending sequence of length < θ_i has a lower bound by unions (regularity bounds sizes). For η in the target, protecting η makes X ∩ B_η ⊆ s. For η not in the target and (s,F) given, B_η ∩ B_η' (η' ∈ F) is bounded for each of fewer than θ_i indices, so their union is bounded and B_η has fresh points above it and above sup s. This uses only that θ_i is regular in the local extension, which holds because the earlier steps of the cascade have larger bases and are < θ_{i+1}-closed. The displayed recurrence concerns fixed ordinal sets and is absolute to any outer model.

(c) C_m is an iteration of length m with the step at base θ_i < θ_i-closed in the extension by the earlier steps, so C_m is countably closed. A full-support product of countably many countably closed posets is countably closed. Projection to each factor is complete.

(d) Normalization goes bottom-up in iteration terms backwards: the layer-1 fields are names over the prefix at bases ≥ θ₂, which is < θ₂-closed, so their (countable) values can be decided; then layer 2 over the prefix at bases ≥ θ₃; and so on. Deciding a higher layer strengthens the prefix that forced the lower decided values, so those stay forced. (The note's wording "< θ_i-closed" for the prefix before layer i is enough, since a size-< θ_i field needs only < θ_i steps after its size is decided.) Full support lets ground choice do every slice at once. Count per cascade: stems θ_i^{<θ_i} = θ_i, side sets θ_{i+1}^{<θ_i} = θ_{i+1}, finitely many fields, so ≤ θ_{m+1}. Product: ∏_m θ_{m+1} = μ^ω, and μ < μ^ω ≤ (2^μ)^ω = (μ⁺)^ω = μ⁺ by König and GCH. So μ^ω = I and the dense suborder has size ≤ I.
**Consequence:** §3 (signatures are ground stems), §4 (I⁺-cc).
**Confidence:** high.

## Item 3: preservation at every finite cut (§3)

**Verdict:** HOLDS (rows 3a–3d)
**Where:** §3 throughout.
**Finding.**

(a) In each cascade the steps at bases ≥ θ_j are an initial segment of the iteration, so restriction to them is a complete projection with exact lifting (keep the old omitted suffix names). T_j, the full-support product of these prefixes (trivial for m < j), is < θ_j-closed. Density of normalized forms in the actual quotient: for p with p↾T_j ∈ G and b ≤ p↾T_j, lift b to (b, p's suffix), normalize to q' ≤ that; then q'↾T_j ≤ b. The set of such restrictions is a ground set dense below p↾T_j, so G meets it. This is J36 item 2c.

(b) Slots (m,i) with i ≤ m, i < j: countably many. At each, ≤ θ_i ≤ θ_{j−1} ground stems. So ≤ θ_{j−1}^ω = θ_{j−1} signatures by GCH (CH when j = 2). The signatures are ground objects and T_j adds no sequences of length < θ_j, so the same enumeration bounds them in V[G_{T_j}].

(c) Given normalized p, z in the quotient with equal signatures, pick a ∈ G_{T_j} below both restrictions. Define y with upper part a and, at each omitted slot, the common stem and the union of the two (ground) side sets, filling slots in decreasing base. Admissibility: at slot (m, j−1) the target is decided by the upper part and a ≤ both restrictions; at a lower slot, y's prefix extends p's prefix (same stem, larger side set is an extension), so it forces p's side set into the target, and likewise for z. Unions have size < θ_i. No new stem points, so no avoidance clause can fail. y ≤ p, z, and y↾T_j = a ∈ G. Unlike #117 §4, no auxiliary poset or Easton transfer is needed: there is no lower forcing before T_j here, and the count is done in V.

(d) An antichain of size θ_j in the quotient refines (by 3a) to normalized conditions with pairwise distinct signatures, impossible since θ_j is regular in V[G_{T_j}] and there are θ_{j−1} signatures. T_j preserves θ_j regular by closure, the quotient by θ_j-cc.
**Consequence:** §4.
**Confidence:** high.

## Item 4: the singular and its successor (§4)

**Verdict:** HOLDS (rows 4a, 4b)
**Where:** §4.
**Finding.** (a) ω₁ by countable closure; each θ_j by item 3; μ as a supremum of cardinals. For I: P adds no ω-sequences of ordinals, so (μ^ω)^{V[G]} = (μ^ω)^V, which has V-size I. If |I| = μ in V[G], then V[G] ⊨ μ^ω = μ, contradicting König since cf μ = ω. So I is still μ⁺, hence regular. (b) The dense suborder of size I gives the I⁺-cc, so cardinals and regularity ≥ I⁺ are preserved. Every V-regular cardinal (ω, the θ_j, I, those ≥ I⁺) stays regular, and then cf^{V[G]}(α) = cf^V(α) for every α. The note's disclaimer that P is not claimed I-cc is correct and matters (Outside 1).
**Consequence:** bullet 1 of §1.
**Confidence:** high.

## Item 5: real coding and decoding syntax (§5)

**Verdict:** HOLDS (rows 5a–5e; 5d is a sketch)
**Where:** §5.
**Finding.**

(a) Q: conditions (t, F), t finite ⊆ ω, F finite ⊆ Y; new points avoid a_ξ for ξ ∈ F. Size ℵ₁, σ-centered by stems, so ccc and preserves everything. For ξ ∉ Y, a_ξ minus finitely many other a_η is infinite, so r ∩ a_ξ is infinite; for ξ ∈ Y it is finite. Decoding: Y, unpair to X_(m,1), apply the §2 recurrence m times to get A_m, take the union (A_m = A ∩ θ_{m+1}, so ⋃A_m = A).

(b) If V has L's cardinals up to I, the L-least families are definable, and L ⊨ 2^{θ_i} = θ_{i+1} supplies exactly θ_{i+1} branches. Each family has hereditary size θ_{i+1} < μ, a countable sequence of them μ.

(c) Transcript(U,r,K): K a set of reals of tagged labels (m,i,ζ), typed by ordinal range; base row checked against r and the a_ξ; each adjacent row checked by "η ∈ row i+1 iff row i ∩ B_(i,η) is bounded", which is ∃ label β ∀ label ζ (…), so number and real quantifiers only. Rows are determined successively, so the transcript is unique, and it exists as a set of reals in ZFC. Hence ∀K(Transcript → Test) is equivalent to Test on the true transcript. Moving ∀K (paired with a club challenge) across an existential real: ∃x∀K φ ⇔ ∀K*∃x φ(x, K*_x), using choice to gather one counterexample per real. This is #113 §4's Lemma 23 as written there.

(d) The guard of #113 §3 with a real coding the countable sequence of labels for all finite L-cardinals, μ and I: the well-foundedness, level and satisfaction tests are unchanged; λ > I because I's label is required; L-noncardinal witnesses below I lie in L_I; universal Align challenges (no injection κ_{j} → κ_{j−1}, and none from κ_I into μ) give κ_j = ℵ_j by induction and κ_I = ℵ_{ω+1}, since κ_I ≤ ℵ_{ω+1} always. This is described, not written out, which is acceptable because §1's result does not use it.

(e) c ≤ ℵ_ω iff c ≤ ℵ_n for some n (cf c > ω). "c ≤ ℵ_n" has the Σ²₁ census of CH-PRICE Corollary 2; the note's version packs the recursive witnesses for all n into one set of reals with number-quantified n and real-coded finite paths, which is uniform and Σ²₁. Its negation, c ≥ ℵ_{ω+1}, is Π²₁.
**Consequence:** the decoding layer any later ℵ_{ω+1} sentence would reuse.
**Confidence:** high for (a)–(c), (e); medium for (d), as a sketch.

## Item 6: obstructions (§6)

**Verdict:** HOLDS (rows 6a–6d); FIX B (row 6e)
**Where:** §6.
**Finding.**

(a) In an ordinal of countable cofinality any strictly increasing cofinal ω-sequence is closed (it has no limit points below its supremum), so it is a club. If S omits an unbounded set, a cofinal ω-sequence inside the complement is a club missing S. So stationary = co-bounded, and stationary sets are closed under intersection. Correct, and it kills the literal transfer of #113/#117's disjoint stationary targets to host μ.

(b) For ρ < μ, |P(ρ) ∩ L| ≤ some θ_j < μ, so all (host < μ, constructible target) pairs number μ < I. This blocks an injection of I slots, and the note correctly does not claim more.

(c) A club in regular I has size I; countably many fragments of size ≤ μ have union of size ≤ μ. Arithmetic correct. See Outside 2 for the premise.

(d) The tree ∏_{i<k} θ_i has μ nodes; levels sent to disjoint bounded intervals tending to μ give, per branch b, a countable cofinal B_b, with |B_b ∩ B_b'| finite for b ≠ b'. Number of branches ∏_i θ_i = μ^ω = I (> μ by König). With b_k agreeing with b through level k, every point of B_b lies in some B_{b_k}, so a condition protecting {b_k : k < ω} can add no new point of B_b, and b would decode as "in the target". So the regular-base density argument fails for this family with countable protection. Correct; it is about this natural family, as stated.

(e) The linked JSL article is *A combinatorial forcing for coding the universe by a real when there are no sharps*, by **Saharon Shelah and Lee J. Stanley** (JSL 60, 1995; arXiv math/9311204). The note says "the class coding construction of Stanley".
**Fix:** FIX B. Replace "of Stanley" by "of Shelah and Stanley (JSL 60, 1995)". The claim that it uses scales at singular cardinals was not checked against the paper.
**Consequence:** none mathematical.
**Confidence:** high for (a)–(d); high for the attribution in (e) (bibliographic record checked), not checked for its content.

## Item L: literature check

**Finding.** The §§1–4 conclusion (one A ⊆ ℵ_ω coded by a real over GCH, preserving cardinals and cofinalities) is, as far as I know, folklore. Its parts are standard: Jensen–Solovay almost-disjoint coding of a subset of ω₁ by a real (1970); the same coding one cardinal up at a regular θ with < θ-sized side sets under GCH; and countable bundling of the reals. In the special case V = L[A], it is subsumed by Jensen's coding theorem (Beller–Jensen–Welch, *Coding the Universe*, 1982; simplified by Friedman, arXiv math/9211204), which codes the whole universe by a real with cofinalities preserved (a class forcing, so not the stage needed here, as the note says). I found no paper stating exactly this countable-bundle product, and did not search hard: one web search, plus memory. The note claims only a "new paper proof", which is fair. For the status files: count §§1–4 as a correct, probably known, internal step; claim nothing new for it.
**Confidence:** medium (from memory; one search).

## Outside the brief

1. **What would be needed for c = ℵ_{ω+1}.** The finite-n route used an I-cc product of I blocks and per-block stationary markers. Here P is a single bundle with I⁺-cc only, and §6 shows the marker step has no direct analogue at μ. So #121 does not reduce the ℵ_{ω+1} question to a known lemma; the open items are exactly §6's last paragraph (a marker system for I blocks with small witnesses, or an I-to-μ compression theorem, plus global preservation). The status files should keep "c = ℵ_{ω+1}: open".
   **Confidence:** high.

2. **The "witnesses of size ≤ μ" premise in §6 (c) is not argued.** In a model with c ≥ ℵ_{ω+1}, a set of reals can code a club in I directly, so size I is not obviously fatal to a certificate. The obstruction is real for the literal #113/#117 design, where club witnesses sit in a ground host and are counted against it, but the note does not say which step forces size ≤ μ. A later thread should state that requirement before treating (c) as a barrier.
   **Confidence:** medium.

3. **Comparison with #117.** §3 here is simpler than #117 §4 because no forcing precedes the cut, so the signature count can be done in V; the Easton/product-lemma transfer that J36 checked is not needed. Correct, not a gap.
   **Confidence:** high.
