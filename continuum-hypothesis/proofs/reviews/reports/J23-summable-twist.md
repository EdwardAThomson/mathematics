# Codex report J23: PR #85, ultrafilter survival modulo the summable ideal

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J23
- PR: #85   Route to: the thread that owns PR #85
- Note: large-numbers/SUMMABLE-TWIST-AFTER-SPLITTING.md at commit 8e2905d35e48c044fcf72d12c23313808dff65bc (blob 793863cb63283af1c28450eb388eb3af63f6ea73)
- Brief: large-numbers/reviews/SUMMABLE-TWIST-REFEREE-BRIEF.md, items 1–8
- Date: 2026-12-01
- Sources actually read: the note and brief, CH-MASTER-STATUS.md §3, ULTRAFILTER-PROGRAMME-PLAN.md, KILLER-HUNT.md (including the J33 review conclusions), NUMEROSITY-AND-CH.md §2.4, SPLITTING-REAL-AND-ULTRAFILTERS.md Proposition 5 and Theorem 7, SPLITTING-FORCING-AND-ULTRAFILTERS.md Lemma 1.1 and Propositions 3.3–3.4, [Schilhan, Some combinatorial properties of splitting trees](https://arxiv.org/pdf/2106.07511) definitions, Theorem 1.3, the continuous-reading discussion and Lemma 2.6, [Zapletal, Forcing Idealized](https://www.cambridge.org/core/books/abs/forcing-idealized/basics/5265DEE6B7DC0062DA4D8E4A9488B9D8) §2.1 excerpt, and [Jensen's lectures](https://www.math.uni-bonn.de/~raesch/jensen/jensen/pdf/Singapore_Lectures_final_version.pdf) Lemmas 15 and 18–20. Spinas' characterization and the pointer to Zapletal Proposition 2.1.6 were checked through Schilhan, rather than from the original proofs. Used the classical well-founded-tree representation of analytic sets and Shoenfield absoluteness from memory.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 1 | Lemma 1.1 | HOLDS | Blocking gives a homeomorphism and full projection at each sufficiently late block. |
| 2 | Theorem 1.2(a) | FIX | The filter and density arguments work. Specify lightface data and effective witness selection for the definability claim. |
| 3 | Theorem 1.2(b) | HOLDS | A positive Borel counterpiece would contain a stronger splitting tree. |
| 4 | Remark 1.3 | HOLDS | The splitter defeats all ordinary L-generators. The boldface statement permits L[x_G] itself. |
| 5 | Proposition 1.4 | HOLDS | Thin to vanishing block weights and use one charged deviation per finite dyadic class. |
| 6 | Proposition 2.2 | HOLDS | Nonintersected pairs supply full projection, with pairing shifted for odd checkpoints. |
| 7 | Lemmas 2.3–2.5a and Proposition 2.5 | HOLDS | Baire, front counting, Chernoff and the common-complement bounds apply as stated. |
| 8 | Proposition 3.1 and (*) | FIX | The counting inequality holds, but the cheap-history estimate is not a consequence of the stated independence. |

## Item 1: Product coordinates and splitting (§1.1)

**Verdict:** HOLDS

**Where:** §1.1, “Lemma 1.1.”

**Finding:** Each finite block allows exactly the patterns named by its zero position or the no-zero symbol. Both coding directions are continuous, as each output coordinate uses a finite block. A splitting tree has no terminal nodes and every local witness extends to an infinite branch. At a block, full projection on I_j gives the zero bit at each n∈I_j, and gives the one bit by selecting any other position. Conversely, coverage on the binary coordinates of the entire block supplies every required zero position. A cofinite set of binary coordinates contains all but finitely many whole blocks. At a binary stem inside a block, use a later block boundary on a branch when invoking complete-block coordinates.

**Consequence:** The product-coordinate criterion used by the steering and deviation trees is the correct notion of splitting below T.

**Confidence:** High, by checking both directions of the coding and the two binary values.

## Item 2: Survival, recursion and definability (§1.2)

**Verdict:** FIX

**Where:** §1.2, Theorem 1.2(a), from “P(ω)/I is σ-closed” to the end of part (a)'s proof.

**Finding:** With the order read as decreasing modulo I, each finite intersection of a decreasing positive sequence differs from its last member by only a finite union of finite-weight sets, so is positive. Finite disjoint pieces of weight ≥1 give a positive diagonal lower bound, even modulo Fin. Every proper stage of the ω₁-recursion is countable. The decreasing positive base produces a proper filter disjoint from I, and the requirement for each X decides it in L. The stage corresponding to every continuous reading on q supplies one deciding extension of q. Continuous reading below every p≤T makes the collection of deciding conditions dense below T, for every given name. The all-branches assertion there is Π¹₁ in the codes: a counterexample is a real branch with arithmetic infinite-cost test. It therefore applies to the generic branch as well.

The sentence “the recursion is Δ₁ over L_(ω₁)” needs specified effective choices, and lightface definability needs the fixed data to be parameter-free. Arbitrary unspecified choices of lower bounds or KL witnesses do not establish that complexity assertion. An arbitrary constructible block sequence used as an uneliminated real parameter would only give the relativized result.

**Fix:** For the lightface counterexample take an arithmetically defined interval partition, for example use b_j=2^(j+2) and fix the finite binary prefix below b₀. Give the point 0 weight 0 and use 1/n for n≥1. The finite prefix does not affect the ideal or proof. Enumerate real codes in the canonical good order and interpret invalid task codes as a fixed default task. Continuity and admissibility of a reading code can be checked using finite-front tables and natural-number moduli. At a successor choose the canonical least *certified* witness, including a countable ordinal ranking of a recursive-in-the-parameters tree representing a branch of infinite cost, so that validity of the certificate is arithmetic or bounded in the supplied objects. Such a ranking exists in L_(ω₁) for each valid all-branches witness. At limits choose a canonical countable enumeration of earlier stages and the explicit diagonal by finite least choices, or choose the canonical least certified positive lower bound. Least certified choices are Δ₁ over L_(ω₁) using the Δ₁ predecessor map, and Δ₁ recursion records countable histories there. Equivalently, a Σ¹₂ witness codes a well-founded countable constructible segment and a correct initial computation containing the choices and their predecessor sets. This yields a lightface Σ¹₂ definition of X∈U₀ in L; X∉U₀ is witnessed by ω∖X∈U₀, giving Δ¹₂. In the extension interpret the ground predicate only on A∈L, and use Shoenfield on those A. The definition ∃A∈L [φ(A)∧A∖X∈I] is then Σ¹₂, and its complement is given by the same definition applied to ω∖X once F_I is an ultrafilter. Ideal membership for a fixed old A is absolute, so the resulting filter stays proper.

**Consequence:** Theorem 1.2(a)'s survival and local Conjecture 11 conclusion hold with the stated definability choices. The proof uses the specifically constructed U₀, not a definability assertion for an arbitrary ground ultrafilter.

**Confidence:** High for the closure, recursion and density, and for the lightface projective bound once the witnesses and parameters are pinned.

## Item 3: Idealized forcing and the sharp kill (§1.2)

**Verdict:** HOLDS

**Where:** §1.2, Theorem 1.2(b), “Suppose r≤p and positive A⊆A₀”.

**Finding:** The correct σ-ideal is the family of non-ω-splitting sets: a countable union remains in the ideal by taking the union of the countably many countable test families. Schilhan's Theorem 1.3 quotes Spinas' analytic characterization, and Schilhan's §1 gives the dense-body idealized-forcing equivalence including the pointer to Zapletal. B is Borel by continuity and the summability test. If the Borel counterpiece [r]∖B were positive, Spinas gives a splitting subtree s≤r whose branches all lie in that counterpiece. Then s forces its generic outside B, contradicting r's assertion. Consequently [r]∩B is positive since [r] is, and a splitting subtree in it gives the prohibited KL witness. Apply this to both sides. If a member C of U₀ modulo I decided the name, its intersection with A₀ is a positive subset of A₀ in U₀ and would decide it in the same direction, a contradiction.

**Consequence:** The negative side of the dichotomy concerns all positive ground subsets of the designated A₀ and all stated ground ultrafilters containing it.

**Confidence:** High, by the checked characterization and the direct contradictory-subtree argument.

## Item 4: Local versus boldface (§1.2)

**Verdict:** HOLDS

**Where:** §1.2, Remark 1.3.

**Finding:** If an ordinary ground nonprincipal ultrafilter generated an ultrafilter over L[x_G], one side of x_G would contain some infinite old member modulo Fin. This contradicts the splitter property, the argument of PR 76 Proposition 5. The generated object in the positive construction uses the summable ideal instead. In the boldface assertion, the constructibility parameter can be x_G itself. The splitting forcing has the generic-real presentation (as in the idealized equivalence), so L[G]=L[x_G], and there an ultrafilter generates itself.

**Consequence:** The local target at a=0 is refuted under the positive hypothesis. There is no boldface counterexample from this model.

**Confidence:** High, by the modulo-Fin check and the distinction between allowed parameters.

## Item 5: Thinning and the one-deviation tree (§1.3)

**Verdict:** HOLDS

**Where:** §1.3, Proposition 1.4, “Thin it.”

**Finding:** One default bit-side has infinite total weight across the finite regions. To see the thinning directly, at stage m take a tail on which all individual weights are ≤1/(2m). In each region retain all its points if it weighs below 1/(2m), and otherwise accumulate until its retained weight is between 1/(2m) and 1/m. Truncating divergent nonnegative block weights at the fixed 1/(2m) leaves a divergent series, so a finite batch gives retained weight at least 1. Repeat on intervals of later block indices. The final per-block weights tend to 0, and their sum diverges. Thus all positive dyadic classes are finite, with weights bounded by their class cap. Zero-weight indices are free, and the finitely many earlier or oversized regions can be discarded. Above a finite node, only finitely many classes have met its prescribed coordinates. Every value of a sufficiently late block is then possible with its one permitted class departure. The protected default contributions are zero, and the charged deviations sum to a finite bound. For disjoint finite input groups the projection argument uses one changed input block in the requested group with other groups at default; finitely many already intersected groups can be ignored. For the stated bounded-incidence extension, charge an input deviation by the sum of the retained weights of all regions it can affect. That charge tends to zero when each input affects a uniformly bounded number of regions and each region reads finitely many inputs. The same dyadic one-departure argument now bounds the total charge.

**Consequence:** The block-local and disjoint finite-group versions work at product cones. This does not rely on arbitrary subconditions having a global product default.

**Confidence:** High, by the explicit thinning and projection test.

## Item 6: Parity pinning (§2.1)

**Verdict:** HOLDS

**Where:** §2.1, Proposition 2.2.

**Finding:** Extend the stem past a complete pair and keep parity-sum zero on each subsequent pair. Both parities occur in every interval, so any specified zero-position value in an untouched pair can be matched by its partner. Above a node the partially used pair can be ignored for a cofinite projection claim. At the even checkpoints beyond the stem the partial parity has the constant stem value. If only the odd regions are positive, shift the pairs to (2m+1,2m+2) and use odd checkpoints. Discarding the finite regions below the chosen boundary changes only finitely many points.

**Consequence:** The pinned product remains a splitting condition and the desired bit is decided on a positive subcollection of regions.

**Confidence:** High, by covering arbitrary future block values and tracking the checkpoints.

## Item 7: Game, history sizes and probability bounds (§§2.2–2.3)

**Verdict:** HOLDS

**Where:** Lemmas 2.3, 2.4 and 2.5a, and Proposition 2.5.

**Finding:** Along a branch the monotone cost supremum agrees with full branch cost, since any finite set of points is decided by some common finite node by continuity. The sublevel sets of that supremum are closed. Baire yields a nonempty relative cone of bounded cost if their union is the full body, and the dual open dense high-cost sets give the comeager assertion. Full projection on I_(k−1) gives at least |I_(k−1)| distinct histories. For each fixed set C of N histories, the relevant count for neither/all lies in a Bin(|R|,2^(−N)) law. The ratio of largest to smallest harmonic weight on the region is ≤2, so violation of a 2^(2−N) weighted fraction requires a count above twice its mean. The usual Chernoff bound is exp(−2^(−N)|R|/3); at most P^N choices and two tails give the stated union bound, below 1 under Lemma 2.5a's size assumption. Finite objects witnessing the bound exist in L. For all sufficiently large k the projected histories include an applicable N-subfamily, and 2^(2−|I_(k−1)|)≤1/(k−1)^2 by the stipulated block growth, with the finite initial terms immaterial. The all-history intersection has the same argument.

**Consequence:** The no-common-complement result rules out only this zero-cost defence. It leaves the bounded-cost steering defence possible.

**Confidence:** High, by checking the constants, finite-union error bound and known Baire/Chernoff steps.

## Item 8: Branch counting and the sketched cheap-history estimate (§3)

**Verdict:** FIX

**Where:** §3, Proposition 3.1 and “To use this, link d_k to a_k.”

**Finding:** The displayed inequality in Proposition 3.1 is correct. Select one branch through each of the n_K distinct level-K histories. They remain distinct at later levels, so at most d_k of them can be cheap there, and summing nonnegative costs yields the bound after division by n_K.

The claim bounding a_k exponentially in the number of cheap histories is not implied by N-independence. Here is a countertest to that local inference. Fix finite P≥N. In the same finite probability experiment as Lemma 2.5a, include each point of each W(c) independently with probability p=1/2−1/(8N). For any N-subfamily the common-intersection and common-complement probabilities are p^N and (1−p)^N. Both are strictly below 4·2^(−N), since (1+1/(4N))^N≤e^(1/4). Each individual history includes an expected fraction p<1/2 of R's weight. Take R=[m,2m) for sufficiently large m. For each of the finitely many constraints, the variance of its random harmonic mass is at most ∑_{n∈R}1/n²=O(1/m), whereas w(R) tends to log 2. Chebyshev and a finite union bound give an outcome satisfying all N-independence bounds while *every* history is cheap for A∩R=R. The experiment may be performed independently at arbitrarily large distinct successive regions for a sequence N_k→∞. Thus D=N_k cheap histories coexist with a_k bounded below by 1/4 on every such region. These are large sets of points and cannot be discarded as a summable exceptional collection. This countertest concerns the inference from the stated independence and cheapness alone. It does not identify the particular least W_k or construct a winning defence with A=⋃R_k. There is also a formal scope gap from a bound proposed only for D≤N_k to the stated unrestricted inequality d_k≤b_k.

**Fix:** Retain Proposition 3.1, and remove (*) and the “only super-slow divergence” conclusion from established results unless an additional justified estimate is supplied for the specific chosen maps or for the hypothesized winning defences. The finite-path and survival conclusions do not use this estimate.

**Consequence:** The auxiliary quantitative restriction is unresolved. The two sides of Theorem 1.2 and J33's proof of its positive hypothesis are unaffected.

**Confidence:** High for the counting proof and the countertest to the local inference. No verdict is claimed on a stronger result for the specified least maps under additional global hypotheses.

## Outside the brief

**Verdict:** HOLDS

**Where:** §3, Remark 3.2, and the brief's literature question.

**Finding:** Schilhan's Lemma 2.6 gives mutual genericity for finite tuples with respect to the finite-node product of the original tree, ordered by extension. This is Cohen forcing on that tree's body, rather than a claim that the splitting real is Cohen in the ambient Cantor space. Such genericity cannot establish that the infinite-cost set is dense in each candidate subtree without proving the needed density or category statement first. I found related preservation and definability work, including [Schilhan, Coanalytic ultrafilter bases](https://ucrisportal.univie.ac.at/en/publications/coanalytic-ultrafilter-bases/), but no verified earlier result for this specific modulo-summable preservation construction in the limited sources checked.

**Consequence:** Lemma 2.6 does not by itself decide the finite-path game. The limited comparison does not establish priority.

**Confidence:** High for the Lemma 2.6 scope, with the wider literature question unresolved.
