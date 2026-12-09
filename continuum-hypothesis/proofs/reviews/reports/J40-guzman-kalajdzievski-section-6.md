# Codex report J40: PR #148, the Guzmán–Kalajdzievski input

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J40
- PR: #148   Route to: the thread that owns PR #148
- Note: large-numbers/NAMEABLE-ULTRAFILTER-AND-A.md at commit 9a34be61152d9d5707981c8a54a91bb076a28570ad (blob e80bb7c9fac003300976f3cf75e7a9318a63ae9e)
- Brief: large-numbers/reviews/CODEX-REVIEW-QUEUE.md, J40 items (a)–(c), at the same commit
- Date: 2026-12-04
- Sources actually read: the note §§1–3, the queue row, and NAMEABLE-ULTRAFILTER-CICHON.md §2 for the preservation-to-definition step. [Guzmán–Kalajdzievski, journal PDF, Adv. Math. 386 (2021) 107805](https://www.matmor.unam.mx/~oguzman/u%20y%20a.pdf), §6 final Theorem 71 on printed p. 36, its preceding discussion, Definition 58, Corollary 66, Propositions 70, 36, 43 and 55, and the introduction. Compared [arXiv:2012.02306v2](https://arxiv.org/pdf/2012.02306), §6, Theorem 71 on printed p. 38. [Moore–Hrušák–Džamonja, Parametrized diamond principles](https://pi.math.cornell.edu/~justin/Ftp/diamonds.pdf), Definition 6.5, Theorem 6.6 and Remark 6.7, and Theorem 7.2. Also read [Jech, Set Theory, Theorem 31.19](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/31-proper_forcing.pdf#page=7), the proper-iteration CH and initial-stage density statements in [Proper forcing and countable support iterations, Proposition 3.45](https://utheses.univie.ac.at/thesis/64289#page=59), and [Schilhan, Coanalytic ultrafilter bases, Theorem 1.1 and its construction](https://arxiv.org/pdf/1912.09138).

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| a | GK §6 final theorem and hypotheses | FIX | Theorem 71 supplies the proper P-point-preserving MAD killer. The full CH-only iteration is not its stated conclusion. |
| b | MHD and Proposition B | FIX | Theorem 7.2 gives the MAD implication. Theorem 6.6 requires the two-atom product condition as well as properness. |
| c | Theorem A (§1 proof) | FIX | The conclusion follows by an explicit GCH-ground iteration with both types of iterand and name bookkeeping. |

## Item a: GK §6 final theorem and hypotheses (§§1, 3)

**Verdict:** FIX

**Where:** §3, “GK §6 (the `𝔲 < 𝔞` model) could not be read past Claim 62”.

**Finding:** Read the final theorem directly in both versions. The first sentence of journal Theorem 71 is: “Every MAD family can be destroyed with a proper forcing that preserves all P-points from the ground model.” The journal statement concludes relative consistency of ω₁ = 𝔲 < 𝔞 = 𝔠. The arXiv v2 statement instead displays ω₁ = 𝔲 < 𝔞 = ω₂. Neither theorem statement specifies a run over an arbitrary CH-only ground, the length and support, and both equalities 𝔞 = 𝔠 = ω₂ together. The §6 prose describes countable-support iteration for the nearby Mathias-based calculation, then switches to the Miller variant for P-point preservation. It does not spell out CH-only bookkeeping for the P-point-preserving iteration. No diamond assumption is used in the one-step theorem. CH and p = c occur in the discussion of existence of Laflamme families, and the preliminary Cohen forcing in the proof is an auxiliary argument, not an iterand.

The Laflamme case uses Fσ(𝒜) followed by the appropriate PT(U_gen(𝒜)), with Propositions 70 and 43 giving preservation. In the non-Laflamme case Corollary 66 specifies a cone of the §5 forcing Fσ * PT(U_gen), covered for preservation by Propositions 55 and 43. The preservation statement concerns every P-point from before the **whole** composite step. It does not say that the intermediate generic ultrafilter survives the PT step that diagonalizes it.

**Fix:** Cite Theorem 71 for the simultaneous proper destruction and preservation theorem and give the explicit iteration over L in item c. Replace the proposed CH-only source attribution by the actual statements in the two versions. CH at individual intermediate stages suffices for the small-iterand count. Use GCH in L for the ω₂-length enumeration of candidate family names, without asserting a CH-only iteration theorem from this citation.

**Consequence:** The unread one-step input is confirmed. The full model for Theorem A follows with the stated bookkeeping rather than a stronger attribution to GK.

**Confidence:** High for the wording and scope of the published theorem and preprint, and the separation between the two kinds of step.

## Item b: MHD and Proposition B (§2)

**Verdict:** FIX

**Where:** §2, “Proposition B” and the proof paragraph beginning “MHD: in such models”.

**Finding:** MHD Theorem 7.2 directly proves ◇(𝔟) ⇒ 𝔞 = ω₁. Theorem 6.6 concerns a proper countable-support iteration of length ω₂ of Borel orders, read via their Borel codes, with each order forcing-equivalent to its product with the two-atom Boolean algebra's positive part. For a Borel invariant under those hypotheses, the theorem gives the equivalence between forcing that the invariant is at most ω₁ and forcing its parametrized diamond. The eventual-domination invariant for 𝔟 is Borel. Remark 6.7 discusses how the formulation can be relaxed, including the requirement that the choice of iterands does not depend on the initial sequence of binary choices. Borelness and properness alone are not all the hypotheses in the cited statement. No ground CH assumption is in that statement.

**Fix:** State Proposition B for the MHD Theorem 6.6 class with its product and iteration hypotheses, or separately verify an applicable version of Remark 6.7. For an iteration in that class forcing the existence of the stated Δ¹₂(a) ultrafilter, PR 70's implication forces 𝔟 = ω₁. Apply Theorem 6.6 in its stated forcing form and then Theorem 7.2. When invoking a particular iteration as an example, identify why the hypotheses apply to that presentation.

**Consequence:** The obstruction holds in the verified MHD setting. Theorem A uses GK independently of this obstruction.

**Confidence:** High for the exact cited hypotheses and the implication for 𝔞.

## Item c: Theorem A's application (§1)

**Verdict:** FIX

**Where:** §1, “Run the Guzmán–Kalajdzievski construction over `L`” and the final paragraph of the proof.

**Finding:** The argument has the right ingredients and the conclusion follows over L. Specify the iterands and the name schedule. Each of the two GK forcings has a dense presentation of size at most the intermediate continuum: Fσ filters have real codes and the initial σ-closed factor adds no reals, so one can decide the second field, a subtree on a countable node space, to an old tree code. The same bound holds in the needed cone. Use the usual small-proper-iterand theorem under CH: countable-support proper initial segments below ω₂ have dense subsets of size ≤ ω₁ and retain CH, and the full iteration is ω₂-cc (Jech, Theorem 31.19). At a given initial stage candidate ω₁-enumerations of reals have names coded using ≤ ω₁ conditions from its dense presentation. There are at most 2^ω₁ = ω₂ such names in L. Schedule each initial-stage name after its stage, with repetitions arbitrarily late. For example, assign distinct ω₂ stages to the ≤ ω₂ many triples of prefix, name index and repetition, always above the prefix and repetition ordinal. Names forced to be MAD on only some conditions can be handled by the iterand name choosing the proper killer on the MAD branch and a suitable default otherwise.

In the endpoint extension an ω₁-sized family can be given an enumeration name supported on ≤ ω₁ coordinates, by taking maximal antichains of size ≤ ω₁ to decide its ordinal-indexed bits. Hence a purported MAD family of that size belongs to a bounded initial stage. Its maximality in the endpoint implies its maximality in that stage because an old almost-disjoint witness would persist. It is destroyed by the appropriate later iterand, and the witness persists. Choosing a killer for an arbitrary intermediate MAD family at unused steps also adds a fresh real there. A dense presentation for the full iteration has size at most ω₂, by taking the union of the bounded initial-segment presentations since every condition has bounded support. Properness and the ω₂-cc preserve ω₁ and ω₂, and the real-name count under GCH bounds the final continuum by ω₂. Consequently 𝔞 = 𝔠 = ω₂.

For the ultrafilter, use GK Proposition 36 for limit preservation. Proper countable covering over L sends any countable list of ground base elements into a ground countable set of such elements. A pseudointersection in the ground P-point then proves the generated ultrafilter remains a P-point. Schilhan Theorem 1.1 supplies a lightface Π¹₁ base in L and hence a Σ¹₂ definition of the ground P-point. For old witnesses this definition is absolute by Shoenfield. Conjoining constructibility with the Σ¹₂ formula and quantifying over an old subset gives a Σ¹₂ definition of the new generated ultrafilter. Applying the same definition to the complement gives Δ¹₂. The ground base has size ω₁ and no nonprincipal ultrafilter has a countable base, so 𝔲 = ω₁.

**Fix:** Replace the generic description of every iterand as one Fσ(𝒜) step by the Laflamme and non-Laflamme cases above, and insert the GCH name-count, absorption and killing argument. Cite GK for the two proper one-step constructions and Shelah preservation rather than for a CH-only fully specified iteration. Give the lower bound on 𝔲 when concluding equality.

**Consequence:** Theorem A is supported as a relative-consistency result at ZFC strength with these proof additions. Proposition B's scope correction is separate.

**Confidence:** High for the preservation and definability argument and the standard small-iterand bookkeeping over L. The exact publication priority for the combined lightface corollary is outside this review.

## Outside the brief

No additional items were reviewed.
