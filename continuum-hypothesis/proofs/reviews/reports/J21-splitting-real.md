# Codex report J21: PR #76, splitting reals and nameable ultrafilters

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J21
- PR: #76   Route to: the thread that owns PR #76
- Note: large-numbers/SPLITTING-REAL-AND-ULTRAFILTERS.md at commit 5cb1a7b266f4f3a988725b1434756679b6d73f96
- Brief: large-numbers/reviews/SPLITTING-REAL-REFEREE-BRIEF.md, items 1–8
- Date: 2026-12-01
- Sources actually read: the pinned note and brief; CH-MASTER-STATUS.md §3; RANDOM-REAL-AND-ULTRAFILTERS.md Thm 1 Step 1 and Remark 6; NAMEABLE-ULTRAFILTER-CICHON.md Lemma 2 and Thm 2; NUMEROSITY-AND-CH.md §2.4; [Schilhan 1912.09138, §6](https://arxiv.org/pdf/1912.09138#page=8); [Guzmán–Kalajdzievski 2012.02306, Prop 36 and §5](https://arxiv.org/pdf/2012.02306#page=18); [Jech, Set Theory, Thm 15.46](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/15-applications_of_forcing.pdf#page=25). Shoenfield absoluteness, Borel reading of random names, standard Borel disintegration, and measured-space isomorphism used from memory; the last two are used only for standard Borel probability spaces.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 1 | Lemma 1 | FIX | The analytic piece contains the ultrafilter side of the splitter. |
| 2 | Theorem A | HOLDS | Cone isomorphism preserves the extension and transports the name. |
| 3 | Corollary 2 | HOLDS | The four explicit maps give the required flip on the indicated cones. |
| 4 | Proposition 3 | HOLDS | Almost containing an infinite old set is incompatible with its transported assertion. |
| 5 | Propositions 4–5 | HOLDS | A ground generator cannot decide any real splitting the whole ground. |
| 6 | Proposition 6 | HOLDS | The two Borel examples are positive for the ideal and have the strong finite intersection property. |
| 7 | Theorem 7 | FIX | Qualify the definability clause with a ground definability hypothesis and account for the ideal code. |
| 8 | Proposition 8 | FIX | Bound ranks of the Borel codes and remove the atom set from a continuous-part null set. |

## Item 1: Lemma 1 (§1)

**Verdict:** FIX
**Where:** §1, “Lemma 1 (reduction to M[x])”
**Finding:** Shoenfield between the all-ordinal inner models and the ambient universe gives the same membership answer on their reals. The restriction is a set in each model by Separation and retains every Boolean filter axiom for its reals. If a ground generator existed, its decision of x would give almost containment of an old infinite member on one side. The equality of first uncountable ordinals follows from Schilhan Cor 6.4. The proof of (c) as stated omits the requirement x ∈ U. A splitter and its complement are both splitters, and exactly one belongs to U.
**Fix:** Put y equal to x or its complement, whichever belongs to U. Then y is in an analytic piece coded in M of the Shoenfield representation. The countable witness sequence in the ambient universe is bounded below the shared ω₁, giving a countable rank cut in M. The piece is contained in the interpreted U by the tree representation.
**Consequence:** Proposition 6(a) uses y in place of x; it still has a splitter in the piece.
**Confidence:** high; the choice of side is the only issue in the reduction.

## Item 2: Theorem A (§1)

**Verdict:** HOLDS
**Where:** §1, “Theorem A (flip symmetry kills)”
**Finding:** A condition in the generic can force the definition to give an ultrafilter and decide which of x and its complement belongs to it. Replacing the name by its complement preserves the flip property. The induced filter under the cone isomorphism, with upward closure in the full forcing understood, yields the same extension because both the map and its inverse are ground objects. Thus the definition with identical ground parameters picks the same ultrafilter in both readings, while the two name values are complements modulo finite. This contradicts nonprincipality. In (b), the restriction argument of Lemma 1(a) works for any all-ordinal intermediate model containing a, so applies to M[G] independently of the special notation M[x]. Schilhan Thms 6.1–6.3 use the corresponding symmetry mechanism; his results also treat further forcing and are stronger in that direction.
**Consequence:** The flip criterion rules out every ambient Δ¹₂(a) ultrafilter in the stated situation.
**Confidence:** high; the forcing and absoluteness steps have the needed parameters.

## Item 3: Corollary 2 (§1)

**Verdict:** HOLDS
**Where:** §1, “Corollary 2 (the instances)”
**Finding:** Cohen preserves p under a full tail flip. For random, writing C for the chosen cylinder, both p ∩ C and its inverse image under the cylinder-preserving flip have measure greater than μ(C)/2, so their intersection has positive measure and its image lies below p in the measure algebra. The cylinder follows from density along dyadic cylinders. The free-bit Silver flip fixes the partial condition and toggles the accumulated parity past that bit. In the Mathias row every stem below q omits b, and every stem below q′ contains b; insertion and deletion preserve end-extension and the same reservoirs. The resulting infinite sets differ exactly by b, so eventual parity is complemented.
**Consequence:** All four rows instantiate Theorem A.
**Confidence:** high; each cone and its image satisfy the forcing's order.

## Item 4: Proposition 3 (§1)

**Verdict:** HOLDS
**Where:** §1, “Proposition 3 (a flip-symmetric name is a splitter)”
**Finding:** A condition forcing failure to split a fixed infinite ground X can be strengthened to decide the bad side. Transfer by a flip below that condition then makes X almost contained in both complementary sides, which is impossible for infinite X.
**Consequence:** The symmetry criterion applies to genuine splitters.
**Confidence:** high; both alternatives for failure of splitting are covered.

## Item 5: Propositions 4 and 5 (§2)

**Verdict:** HOLDS
**Where:** §2, “Proposition 4” and “Proposition 5”
**Finding:** If even one ultrafilter from M generated an ultrafilter in the outer model, the latter would decide x, and one of its old base members would be almost contained in the corresponding side. A splitter over M prevents this for every such ultrafilter, independently of whether it is the restriction of the nameable one. When the original generator is in L it belongs to every L[a], so the same argument gives the stronger no-splitter statement in Prop 4. Guzmán–Kalajdzievski Prop 36 and §5 support the cited preservation setup, including Sacks/Miller preservation as stated there and a preserved ground P-point in the small-ultrafilter model. Item 2 of Prop 5 concerns generic extensions or generic filters for flip-symmetric presentations, so follows from Theorem A; the other excluded reals use the note's black boxes.
**Consequence:** This is the requisite local Conjecture 11 implication at the fixed parameter a. It cannot rule out a generator over L[b] for some different b.
**Confidence:** high for the local implication and source-statement-level model applications.

## Item 6: Proposition 6 (§2)

**Verdict:** HOLDS
**Where:** §2, “Proposition 6 (the piece method cannot work)”
**Finding:** Inclusion of the analytic piece in a countable union of coded nonsplitting Borel sets is Π¹₁ in the codes: failure is nonemptiness of their analytic/Borel intersection with the complement. It would exclude a splitter from the piece, including the ultrafilter side chosen in item 1. For the density-one family, choose an omitted point for each member of a repeated list of the X_n, increasingly far out so the omissions have density zero, and reserve an additional point in the corresponding X_n outside the omissions. This can be done by alternating choices beyond all earlier choices. For the tree family choose omitted and reserved points in fresh, distinct blocks. The resulting branch omits at most one point per block and splits each X_n. At every tree node both values remain possible at any coordinate in a later block, so the node's cone covers a cofinite set. Finite intersections of branches omit at most the number of branches per block, leaving infinitely many points. The resulting proper filter can include the cofinite sets. For all sufficiently long blocks the mirror and original requirements cannot both hold, so their bodies are disjoint.
**Consequence:** Ideal positivity alone does not contradict containment in an ultrafilter.
**Confidence:** high; the witnesses can be constructed in the model of the given countable family.

## Item 7: Theorem 7 (§2)

**Verdict:** FIX
**Where:** §2, “Theorem 7 (twisted survival)”
**Finding:** The extension to V of the analytic ideal is still an ideal, since failure of downward closure or finite-union closure would have a Σ¹₂ witness in the analytic code. Each old A ∈ U₀ stays outside I by absoluteness. Upward closure is immediate, intersections follow from the displayed containment, and no finite set can belong: A minus a finite set in I would imply A ∈ I. Part (b) uses the ultrafilter side of x, so every infinite old X ⊆ A has infinitely many points in the corresponding I-small difference. Part (c) follows by taking X = A. The issue is (a): the good well-order does not define an arbitrary U₀ or eliminate an arbitrary real ideal code from the parameters. Take V = M = L and I = Fin. Then F_I = U₀ for every old nonprincipal ultrafilter. There are uncountably many such ultrafilters (extend the Fréchet filter with one of uncountably many pairwise almost disjoint infinite sets), but only countably many lightface formulas. In particular the unqualified assertion is false for some such U₀ even when the ideal code has no parameter.
**Fix:** Require U₀ to have a Σ¹₂(a) ground definition, and allow the analytic ideal code c as an extra real parameter. Then the old witness test A ∈ L[a] and the ground formula transfer by Shoenfield, while A minus X ∈ I is analytic in c. The result is Σ¹₂(a,c), and Δ¹₂(a,c) if F_I is an ultrafilter, by complement. For the exact Δ¹₂(a) conclusion require a parameter-free analytic presentation of I or a Σ¹₂(a) singleton definition for a suitable code c. In the application a fixed arithmetic presentation of the summable ideal and the canonical ground recursion are the relevant hypotheses. Also, the hitting condition of (b) alone only supplies infinitely many points on the small-set side; the subsequent discussion should require infinitely many on the other side separately.
**Consequence:** The definable ground ultrafilter application survives, while the claim for an arbitrary old ultrafilter does not. This does not obstruct the local counterexample once its ground definition and fixed ideal are supplied.
**Confidence:** high; the finite-ideal counterexample is immediate and the strengthened hypotheses suffice.

## Item 8: Proposition 8 (§3)

**Verdict:** FIX
**Where:** §3, “Step 1” and “Step 2”
**Finding:** The pushforward real avoids every old null Borel set and gives the corresponding random extension, including the possible atomic case. A null set in that extension has a name for its Borel code. The relation evaluating arbitrary Borel codes is not uniformly Borel without a rank restriction, so the asserted joint measurability and ensuing disintegration formula need one. At Step 2 the union of a continuous-part null set with the atoms can have positive μ_s measure.
**Fix:** By the truth lemma choose a condition in the s-generic forcing the code to be valid and μ_s-null. Ccc bounds the countably many possible ranks of this name below that condition by a single countable ground ordinal. Read the name by a Borel map and use the empty code off the condition or on the null exceptions. Evaluation for codes of a fixed bounded rank is Borel by recursion on the rank, so the resulting Borel subset of pairs (y,t) has μ_y-null sections ν-almost everywhere. Disintegrating and using concentration on f-fibres makes its pullback along t ↦ (f(t),t) null. Use the resulting ground null Borel code directly; the membership relation for this bounded-rank Borel evaluation is absolute. Finally, if r is not an atom, **remove** the atom set from each continuous-part null set before applying μ_s-randomness. The remaining set is μ_s-null, and r is outside the removed atom set anyway. Normalize the nonzero atomless part and use the Borel isomorphism on a conull Borel domain, which contains r by the same reasoning.
**Consequence:** The parameter census follows with the stated technical corrections.
**Confidence:** high for the corrections given standard random Borel reading, disintegration and the atomless measured-space isomorphism.

## Outside the brief

**Verdict:** FIX
**Where:** §1, immediately after Lemma 1, “By Vopěnka’s theorem”
**Finding:** The cited theorem gives a generic over HOD of the ambient model, with the appropriate parameter relativization. It does not identify that HOD with L[a]. See Jech Thm 15.46.
**Fix:** Delete the set-forcing-over-L[a] assertion or explicitly require a ground-presentation hypothesis for that discussion. The literal reduction to L[a][x] uses only Shoenfield.
**Consequence:** Propositions 4–5 and the later actual set-forcing construction do not require the erroneous identification.
**Confidence:** high; the source theorem has a different ground.
