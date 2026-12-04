# Codex report J5: PR #53, the aleph-two and aleph-three prices

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J5
- PR: #53   Route to: the thread that owns PR #53
- Note: large-numbers/CH-PRICE-BOTH-SIDES.md at commit 43ed9099f0a14b2ff86913ad039d5a744360c12b
- Brief: large-numbers/reviews/CH-PRICE-REFEREE-BRIEF.md, items 12 and 13 at the same commit. Queue read at 88ded23477bab70fefc82304e3385f5e8ce35715, claim recorded at 1e9f42a30dd161dd8beff2b08a55bd83a7024ea3.
- Date: 2026-11-30
- Sources actually read: note §§2, 5i–5k and J2's source caution. [Fischer–Friedman, *Cardinal characteristics and projective wellorders*, §§4–5](https://www.logic.univie.ac.at/~dsyfriedman/papers/joint.vera.pdf), especially Lemmas 9–14. [Fischer–Friedman–Zdomskyy, *Cardinal characteristics, projective wellorders and large continuum*, September 2012 preprint, §2](https://www.dmg.tuwien.ac.at/zdomskyy/coding_ma_final_2012.pdf), including Proposition 2.3 and the printed Claim 2.5, plus the journal bibliographic record. [Jech, *Set Theory*, §31](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/31-proper_forcing.pdf), Theorem 31.19, and §13, the condensation and diamond arguments. The limited related-work search is described in 12e.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 12a | Lemma 23 | HOLDS | The bad witnesses assemble into one set of reals, including with additional fixed parameters. |
| 12b | Theorem 24(1) | HOLDS | Two different reals cannot use the same block once the stationary sets are fixed externally. |
| 12c | Theorem 24(2) and the coding of σ_L | FIX | The S-proper chain condition is in the literature. Reserve a stationary set, handle generic-dependent choices, and specify an absolute decoding of the L-data. |
| 12d | Relation to Theorem 22 | HOLDS | The repaired construction removes the extra consistency assumption for the price, while the BPFA implication is a separate result. |
| 12e | Exact antecedents | NOT CHECKED | A close published forcing antecedent is identified. Priority for this particular Π²₁ consequence remains unchecked. |
| 13a | Theorem 25(1) | HOLDS | The exact ambient kill pattern pins the same ordered tree, so different bit patterns cannot use the same block. |
| 13b | Theorem 25(2) and the coding of σ³ | FIX | FFZ supplies global witnesses. Specify the outer model-code guard and use MA to package the global data as a real. |
| 13c | FFZ stationarity preservation | HOLDS | FFZ Proposition 2.3 directly gives the required preservation, and the ccc stage preserves it. |

Counts: 5 HOLDS, 2 FIX, 0 FAILS, 1 NOT CHECKED across eight assigned rows.

## Item 12: The aleph-two route (§5j)

### 12a. Lemma 23

**Verdict:** HOLDS
**Where:** §5j, “Lemma 23 (normal form).”
**Finding:** For fixed parameters, if every real s admits a counterexample set Q_s, choice yields a single family, coded as a set of pairs of reals. The converse substitutes its s-section into the original universal clause. A finite tuple of real witnesses or set-of-real challenges can be combined using tags. Real parameters universally quantified ahead of the witness pose no problem because a family can be chosen for each fixed parameter in the proof of equivalence.
**Consequence:** This moves the ambient club challenges in §§5j–5k into the leading universal block once the objects those challenges address have been decoded at the correct ordinals.
**Confidence:** high, by the direct choice argument.

### 12b. Theorem 24(1)

**Verdict:** HOLDS
**Where:** §5j, “Send x to the least δ_x with a certificate.”
**Finding:** Given a certificate evaluated against the true L-data, its block δ determines x exactly as the set of n for which S_{δ,n} is nonstationary in V. The equality holds because the positive bits exhibit V-clubs and the negative bits meet every V-club. The least admissible δ then gives the injection. Even without cardinal preservation, the ordinal ω₂^L has V-cardinality at most ℵ₂. The identification of the canonical data used here needs the fix in 12c.
**Consequence:** The upper bound follows from the intended certificate semantics. The definability claim additionally needs the decoding argument.
**Confidence:** high, by the direct collision argument.

### 12c. Theorem 24(2), forcing and decoding

**Verdict:** FIX
**Where:** §5j, “a well-founded model of V = L of size ℵ₁” and “The key point is preservation.”
**Finding:** Fischer–Friedman Lemmas 12 and 13 explicitly supply the S-proper chain condition and preservation of CH at shorter stages. Lemma 14 supplies canonical almost disjoint stationary sets with agreement between suitable models. The sketch still needs a fixed stationary set that is forced to survive, because admissibility of the block's real and its bits can depend on the generic. At the formula level, the fact that a collapse is L_γ does not make its internal definition of the least whole stationary sequence correct. In the intended cardinal-preserving model an ℵ₁-sized L_γ cannot contain that length-ω₂ object. A code for an ordinal also needs a specified way to recognize its intended index and check the ambient clubs at the right ordinal.
**Fix:**

1. Use the Fischer–Friedman Lemma 14 sequence ⟨S_β : β < ω₂^L⟩. Its construction uses a fixed canonical L-diamond sequence and the L-least subset of ω₁ coding each β. Distinct codes first differ at some countable ordinal, so their diamond-guessing sets have bounded intersection. Reserve S₀, and use S_{δ,n} = S_{ω·(δ+1)+n}. Use each block at one scheduled stage, with one total name for a real x at the beginning of the block. Add a Cohen real, shoot clubs for its assigned bits and almost disjointly code one subset of ω₁ carrying the ordinal code and club sequence. The countably many operations per block can be flattened as a countable-support iteration of length ω₂.
2. To prove preservation of a particular S, a club-shooting step for another set is S-proper whenever S is still stationary. For countable elementary M containing the relevant parameters, M∩ω₁ lies above the bound on the intersection. Meet the dense sets by end-extension and append M∩ω₁. The argument works for S₀ along the full iteration, so Lemmas 11–13 give ω₁ preservation, the ℵ₂-cc and CH at the proper initial stages. For a generic-dependent negative bit n, restrict at the start of its assigned block to a condition forcing n ∉ x. Before the block every step uses a different stationary-set index, and below that condition every later step avoids S_{δ,n}. The S-proper iteration argument in this cone preserves S_{δ,n}. This proves the ambient preservation where the negative bit is actually asserted.
3. Use a ground-model schedule in which each pair (β,i) occurs cofinally often, with i indexing the chosen names over the previously constructed stage β. Ignore slots too early for their names. With ordinal-labelled iterands of size at most ℵ₁ and normalized names on antichains of size at most ℵ₁, stages below ω₂ have dense presentations of size at most ℵ₂. In L, the count uses (ℵ₂)^ℵ₁ = ℵ₂. It bounds the lists of names for reals by ℵ₂ as well. A nice name at the final stage uses at most ℵ₁ conditions with countable supports, hence has bounded support and appears on an earlier list. Distinct Cohen stages give ω₂ distinct reals. Ordinary almost disjoint coding on ω₁ has a ccc poset of size ℵ₁ and produces the required real code.
4. A common replacement for the model-code step in both proofs is as follows. For the route to ℵ_k, k ∈ {2,3}, universally quantify a set of reals U coding a well-founded extensional membership relation with domain **all** reals, plus a tagged constructible hierarchy and its satisfaction data. Guard on valid codes for L_λ containing its kth uncountable cardinal. Validity uses real and number quantifiers only. Well-foundedness rules out descending ω-sequences of real labels. For the hierarchy tag, require the zero, limit and definable-subset successor rules over the coded membership relation and that every node occurs at some level. Formula numbers and finite tuples of labels suffice to check Tarski recursion for those structures. The collapse is then an actual L_λ.
5. In the range c ≥ ℵ_k, any valid code has λ ≥ c as ordinals, since |L_λ| = |λ| = c. In particular λ ≥ ω_k^L. All constructible witnesses that an ordinal below ω_k^L is equinumerous with a smaller one belong to H_{ω_k^L}^L = L_{ω_k^L}. Thus the internally recognized first k uncountable cardinals are correct if the kth is present. A valid U exists in that range, for instance one labelling L_{c+ω} by the reals, with c here the initial ordinal. Optionally impose alignment with V through further universal challenges rejecting any coded injection from the jth L-cardinal into the preceding one, for j = 1,…,k and with ω as the predecessor when j = 1. In the candidate extensions all these checks pass. Below the range c ≥ ℵ_k, the desired upper bound is automatic.
6. For k = 2, use the canonical family from Lemma 14 evaluated over the represented L_{ω₂^L}. In a club certificate use the L-least subset of ω₁ coding δ as the ordinal tag, with a fixed constructible pairing for the clubs, and compare that tag to the canonical code read from U. The AD family itself can be chosen canonically in L_{ω₂^L}. Each membership or club check is then over real labels of identified ordinals. For each valid U and each x, require a real witness against all ambient club challenges C. Move C out with Lemma 23, naming each challenge set by its real witness. A fixed global certificate works against every challenge in the intended extension, and choosing one genuine U in the upper-bound argument recovers 12b. This is a Π²₁ route after adjoining c ≥ ℵ₂, also Π²₁ by the census argument in Corollary 2. It preserves the price claim with a precise formulation of the sentence.

**Consequence:** The model and upper-bound argument support a ZFC-strength route once the bookkeeping and logical encoding are supplied. They do not follow merely from the original sentence's assertion about a well-founded model of V = L.
**Confidence:** high for the published iteration lemmas and the cone preservation. High for the set-sized code argument at the level of a paper proof.

### 12d. Relation to Theorem 22

**Verdict:** HOLDS
**Where:** §5j, “The large cardinal in Theorem 22 came from the choice of coding,” and “Where this leaves the CH comparison.”
**Finding:** The price minimizes over all routes. Once the repaired construction works, the extra consistency hypothesis used to put τ_M in a model is unnecessary for that minimum. Theorem 22 still makes a separate claim about τ_M and BPFA. The lower bound on the complexity comes from Theorem 1 because c = ℵ₂ implies ¬CH. This subitem does not independently review Moore's theorem, which is assigned elsewhere.
**Consequence:** The consistency-strength and definability comparisons survive the change of certificate. The naturalness comparison depends on the actual sentences chosen.
**Confidence:** high for the implication between price claims.

### 12e. Literature overlap

**Verdict:** NOT CHECKED
**Where:** §5j, the bracketed forcing-sketch references.
**Finding:** Fischer–Friedman §§4–5 is a direct and stronger antecedent for the forcing technology. Its c = ℵ₂ construction destroys selected canonical constructible stationary sets, localizes the code, and encodes it into a real. The present route uses global recovery of the kill pattern for single reals and a Π²₁ census argument. [Asperó–Friedman, *Definable well-orders of H(ω₂) and GCH*](https://doi.org/10.2178/jsl.7704030) and [Friedman–Holy–Lücke, *Large cardinals and lightface definable well-orders, without the GCH*](https://doi.org/10.1017/jsl.2013.41) are related definable-well-order results encountered through abstracts. The Harrington–Shelah attribution was not pinned to a particular treatment of this route. No priority conclusion for the explicit Π²₁ implication follows from this search.
**Consequence:** Credit Fischer–Friedman directly for the forcing ingredients and avoid a novelty claim about the exact census sentence on the strength of this search.
**Confidence:** high for the close forcing precedent, low for a priority claim.

## Item 13: The aleph-three route (§5k)

### 13a. Theorem 25(1)

**Verdict:** HOLDS
**Where:** §5k, “The last clause pins T_n down.”
**Finding:** Both sides of the ambient stationarity test identify T_n exactly with the nonstationary indices in its block. An explicit common L-bijection between the tree-node universe and ω₁ then fixes the order on that node set. Require a cofinal branch of order type ω₁ and a specializing map to ω injective on chains. A common block for distinct x yields different FFZ bit patterns, since Δ is injective on interleaved ordered pairs. For some n the same tree would have both incompatible witnesses. Least block gives the injection into ω₃^L.
**Consequence:** The upper bound uses a global two-sided stationarity test and canonical tree order. A one-sided club certificate or merely model-internal stationarity cannot replace that test.
**Confidence:** high, by the explicit collision argument.

### 13b. Theorem 25(2), ambient certificates and their complexity

**Verdict:** FIX
**Where:** §5k, “The structure is a universally quantified code Q for L_γ” and “MA codes the specializing maps and branches by reals.”
**Finding:** FFZ's construction supplies global witnesses even though its headline definition of the well-order is localized. The preliminary stage supplies the W tags, the club sequences and the X codes for Z. At a programmed comparison stage Q⁰_α actually specializes or adds the branch, and each witness survives the subsequent forcing. FFZ uses ordered pairs. To use the displayed sentence, each x needs a later real in the FFZ order. The order is by first stage and then name, and the cofinal bookkeeping includes Cohen forcing at successor stages, so there is a later partner. Assigning either position in an ordered comparison and using an at-most-two-to-one bound is also sufficient. The note's universal L_γ clause still needs a validity and adequacy test before any of its internal decisions can be used as ambient data.
**Fix:** Use the k = 3 version of the model-code test in 12c with cardinal alignment. Read the FFZ families from their fixed definitions over L_{ω₃^L} and L_{ω₂^L}, and use the same canonical tree order and block indices as FFZ. Require α > 0, and use W_{ω·α} or an equivalent canonical ordinal tag. In the FFZ extension put the ω₁-codes X_{ω·α+n}, the specialization and branch witnesses, and any necessary packing tags into one subset of ω₁ using a constructible pairing. MA_{ℵ₁} for the usual σ-centered almost disjoint forcing encodes this exact subset into a real. To see the recoding assertion, meet the dense requirements to protect finite intersection for index bits in the target and to give arbitrarily large intersections for bits outside it. The first AD layer is then a real-to-ω₁ decoding and the second uses the FFZ B family to recover ω₂-sized club data by bounded intersection in ω₁. This keeps the payload independent of the particular real labels in U. Check the ambient clubs with the same universal challenge as in 12c. The final model satisfies those negative clauses by 13c and the positive ones by the decoded witnesses. Conjoin c ≥ ℵ₃ via Corollary 2.
**Consequence:** The FFZ model supports the proposed ℵ₃ route after the formula-level fix. This uses the actual mixed-support preliminary stage. It does not require the analogous higher-cardinal amalgamation in J2.
**Confidence:** high for the global forcing witnesses and the MA recoding. The formula argument is at the level of a paper proof with finite tags specified by role.

### 13c. Preserving the remaining stationary sets

**Verdict:** HOLDS
**Where:** §5k, “The point to check is the countably closed first stage.”
**Finding:** Proposition 2.3 in FFZ gives exactly the ambient preservation of S_{ω₁·(ω·α+n)+γ} when γ is outside the corresponding T. The proof chooses a point of the target stationary set avoiding the other coordinates of a suitable model, fuses while holding the countable coordinates fixed and appends the point to the club coordinates. Propositions 2.2, 2.3 and 2.6 give cardinal preservation of P₀. In the ccc quotient, for a name for a club in the regular ω₂, take for every β a maximal antichain deciding a member above β. The possible decisions are countable and bounded, and closure points of the resulting ground-model bounding function form a ground-model club forced into the named club. A stationary set preserved by P₀ therefore survives the ccc quotient. The proof invokes the published FFZ preservation result, with the preprint reading caution below.
**Consequence:** There is a direct source for the global negative tests in §5k. Countable closure alone would be insufficient.
**Confidence:** high for the match to the source proposition and the ccc argument. This review does not independently certify every displayed line of the source proof.

## Outside the brief

**Verdict:** FIX
**Where:** The cited FFZ preprint, Claim 2.5 and the closing use of genericity in Proposition 2.3.
**Finding:** The cited version has the direction issue flagged in J2. In the extension convention z ≤ w, the frozen z entry extends r's entry and the amalgam uses z. The subsequent support equality also requires copying all club entries, whereas the displayed clause singles out coordinates in K. The density witness already defines u by copying all of z's club entries. In the closing contradiction, genericity of q is available for r ≤ q, so the printed r ≤ p is too broad.
**Fix:** When quoting the proof locally, read the frozen comparison in the direction of strengthening r, require the club copies on the full club support as in the displayed construction of u, and take a condition r ≤ q in the last step. The journal text was not available for comparison in this audit.
**Consequence:** Cite Proposition 2.3 for the ℵ₃ application and avoid copying the preprint displays verbatim as an amalgamation lemma.
**Confidence:** high for the preprint reading issues. No claim is made about whether the final journal version already addresses them.
