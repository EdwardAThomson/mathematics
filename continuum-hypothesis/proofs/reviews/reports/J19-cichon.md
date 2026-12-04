# Codex report J19: PR #70, nameable ultrafilters and Cichoń's diagram

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J19
- PR: #70   Route to: the thread that owns PR #70
- Note: large-numbers/NAMEABLE-ULTRAFILTER-CICHON.md at commit fb04f71fdf4009c630e24b867f09ae38ea477476
- Brief: the eight status rows of the note's §4, as specified by the queue
- Date: 2026-12-03
- Sources actually read: the pinned note and NAMEABLE-ULTRAFILTERS-SYNTHESIS.md; the J17 and J18 checks; [Schilhan, *Coanalytic ultrafilter bases*, Thms 1.1 and 1.4, Cor 6.4, Def/Thm/Question 7.1](https://arxiv.org/pdf/1912.09138); [Schilhan, *Tree forcing and definable maximal independent sets in hypergraphs*, JSL 87 (2022), Thms 1.3 and 5.4](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/5B542C4198AF482778DC4EE0A3A3EAC6/S0022481222000366a.pdf/div-class-title-tree-forcing-and-definable-maximal-independent-sets-in-hypergraphs-div.pdf); [Guzmán–Kalajdzievski, §5, Prop 55 and Cor 56](https://arxiv.org/pdf/2012.02306); [Bräuninger–Mildenberger, Thm 1.1, Lemma 3.2 and quoted Thm 3.3](https://home.mathematik.uni-freiburg.de/mildenberger/postings/paperspdf/simple_final_2026_06_15arxive.pdf); [Halbeisen, Lemma 23.5](https://people.math.ethz.ch/~halorenz/publications/pdf/cst.pdf#page=427); [Mildenberger, *Finding generic filters by playing games*, PDF p. 23](https://home.mathematik.uni-freiburg.de/mildenberger/postings/paperspdf/reap_archive2009.pdf); [Switzer, *Higher dimensional cardinal characteristics for sets of functions II*, §4.9](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/higher-dimensional-cardinal-characteristics-for-sets-of-functions-ii/608D96907A7FFF373965C3457F284EDA); [Sobota–Zdomskyy, *Convergence of measures in forcing extensions*, p. 18](https://dmg.tuwien.ac.at/zdomskyy/measures_forcing_01.pdf#page=18); [Khomskii, *From the Baire category theorem to proper forcing*, §2](https://www.math.uni-hamburg.de/personen/khomskii/ST2013/bogotalecture.pdf#page=9). Standard CH in L[a], the classical Sacks-model diagram and Sacks P-point iteration preservation are used as standard facts.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 1 | Theorem 1, local left-hand witnesses | HOLDS | Three exclusions give the unbounded family and both covers from the same L[a]. |
| 2 | Unequal ω₁ case | HOLDS | There is a Cohen generic over the countable collection of old dense sets. |
| 3 | Lemma 2, generated filter definability | HOLDS | Ground membership and the defining predicate combine at Σ¹₂. |
| 4 | Miller model | HOLDS | P-point survival and the documented Miller values give the row. |
| 5 | Theorem 2, four right-hand patterns | FIX | Give the ω₂-stage absorption and the simple-P-point implication for the two model-C citations. |
| 6 | Splitting number not forced | HOLDS | Model C has an ultrafilter with s=ℵ₂. |
| 7 | Proposition 3, equivalence for u | HOLDS | Schilhan's two papers give the equivalence and the already-recorded answer. |
| 8 | Proposition 4, splitting test and r | HOLDS | The conditional is the definition of reaping applied to the old ℵ₁ family. |

## Item 1: the local witnesses (§1)

**Verdict:** HOLDS  
**Where:** “Theorem 1 (left half).”  
**Finding:** The absence of a dominating real over L[a] is exactly unboundedness of its reals under eventual domination. L[a] has ℵ₁ reals when it computes ω₁ correctly. Non-Cohen and non-random over L[a] each mean belonging to an old coded meagre or null Borel set respectively. More explicitly, meeting every old dense open subset of Cohen forcing is equivalent to hitting each corresponding old dense open subset of Cantor space, and complements and countable unions give the meagre Borel tests. Thus both old code families cover the ambient space, and the same covers give upper bounds for both additivities. The usual countable lower bounds give the equalities. The diagram inequalities used in §1 are valid, as are p ≤ t ≤ h ≤ b and the MA consequence. The reviewed dependencies are J17's domination/Cohen arguments and J18's random argument; Schilhan Cor 6.4 supplies the latter two exclusions independently.  
**Consequence:** The five displayed left-hand values and the promised witnesses all follow for the very same parameter a.  
**Confidence:** High, by the explicit family witnesses and the reviewed kill theorems.

## Item 2: the small ω₁ case (§1)

**Verdict:** HOLDS  
**Where:** “The case ω₁^{L[a]} < ω₁.”  
**Finding:** An ordinal below the ambient ω₁ is countable there. CH in L[a] makes its collection of Cohen dense sets countable externally, since such sets have real codes. Construct a branch meeting them in the ambient universe. This gives the forbidden Cohen real.  
**Consequence:** No definable free ultrafilter falls in this case.  
**Confidence:** High, as in J17 Item 8.

## Item 3: definability of the generated ultrafilter (§2)

**Verdict:** HOLDS  
**Where:** “Lemma 2 (ground P-points stay nameable).”  
**Finding:** For a ground ultrafilter, finite intersection closure means the generated filter is already the upward closure of its members. One may equivalently use almost containment, since the free ground ultrafilter is unchanged by finite modification. The formula y∈L[a] is Σ¹₂(a). Shoenfield preserves the defining Σ¹₂(a) formula at each old y. The existential over y stays at Σ¹₂(a); complementation gives the dual definition once the generated filter really is an ultrafilter. No preservation follows from the definability argument alone. Schilhan Thm 1.1 supplies the initial lightface P-point over L.  
**Consequence:** The preservation statements in the model rows suffice for definability in those extensions.  
**Confidence:** High, by direct complexity and absoluteness.

## Item 4: the Miller model (§2)

**Verdict:** HOLDS  
**Where:** “Model B: the ω₂ Miller model.”  
**Finding:** For a single Miller forcing, Halbeisen's Lemma 23.5 states the required preservation in terms of ground generation. Mildenberger explicitly states the countable-support preservation and the length-ω₂ Miller conclusion. Over L, the surviving lightface ground P-point gives the desired ultrafilter. The length-ω₂ model has d=c=ℵ₂ and both uniformities ℵ₁ (Switzer §4.9 and the cited standard Miller model); a later stage's unbounded real defeats any alleged dominating family of size ℵ₁ captured by an earlier stage. The cofinality values follow from d≤cof(M)≤cof(N)≤c. The base gives u=r=ℵ₁, and s≤non(M) gives s=ℵ₁. Sobota–Zdomskyy give the ancillary g=c=ℵ₂ comparison. Here the asserted d concerns the iteration, not one Miller step.  
**Consequence:** This row supplies the intermediate right-hand pattern.  
**Confidence:** High on the stated model, using the published preservation and diagram facts.

## Item 5: right-hand patterns and the u<s constructions (§2)

**Verdict:** FIX  
**Where:** “Model C: a u < s model” and the Model C row in Theorem 2.  
**Finding:** The row is achievable over L. In Guzmán–Kalajdzievski's construction, Proposition 55 gives preservation of ground P-points and Corollary 56 gives the countable-support iteration. A new pseudointersection of the intermediate ultrafilter is unsplit by the earlier reals. An alleged ℵ₁-sized splitting family is captured before a later step in the ω₂-length construction over GCH, giving s=ℵ₂ at c=ℵ₂. The Bräuninger–Mildenberger result separately states c=ℵ₂ and preservation of the ground P-point, and constructs a simple P_{ℵ₂}-point. Their stated preservation lemma alone is not the reason s is large; the simple point supplies it. The L and Sacks rows use their standard diagrams and the same ground-generation lemma.  
**Fix:** Include the absorption/unsplit argument for the first citation, and cite the second paper's main theorem as well as its Lemma 3.2(A). In the second model, for any family of fewer than ℵ₂ candidate splitters choose their sides in the simple P_{ℵ₂}-point. A tail generator of its descending cofinal base is almost contained in every chosen side, by regularity of ℵ₂. It defeats the whole candidate family. Either construction over L then gives the lightface ultrafilter by Lemma 2. The inequalities s≤non(M),non(N),d force the right-hand entries up to c.  
**Consequence:** All four announced patterns remain supported; no arbitrary right-half pattern-independence claim is established.  
**Confidence:** High for the existence and preservation sources and the explicit inference from simple generation.

## Item 6: the splitting number (§3)

**Verdict:** HOLDS  
**Where:** “s: not forced.”  
**Finding:** The checked model C has s=ℵ₂ and a lightface Δ¹₂ ultrafilter by Lemma 2. The inequalities used above are consistent with that row: every nonmeagre or nonnull family of binary reals splits each fixed infinite set because nonsplitters of that set are meagre and null, and a dominating family yields interval splitters as in J18 Item 6.  
**Consequence:** The existence of such an ultrafilter does not force the splitting number to ℵ₁.  
**Confidence:** High, by the model and the direct splitting tests.

## Item 7: the equivalence around the ultrafilter number (§3)

**Verdict:** HOLDS  
**Where:** “Proposition 3.”  
**Finding:** Schilhan's *Coanalytic ultrafilter bases*, Theorem 1.4 gives the existence equivalence for a fixed real parameter, in particular Δ¹₂(a) versus a Π¹₁(a) base. The converse construction need not retain the same ultrafilter. The elementary direction is existential quantification over the coanalytic base. Since the assertion u>ℵ₁ concerns the whole universe independently of which ultrafilter is obtained, both directions persist with that assertion conjoined. The correction already in the note is accurate: JSL 2022 Theorem 1.3 and the explicit splitting-iteration formulation in Theorem 5.4 give Δ¹₂ and u_B=ℵ₁<r=u=ℵ₂. The unparameterized form answers the old question even at lightface. Historical open wording is treated as corrected and is not a finding.  
**Consequence:** The equivalence is correct, and its upper-side consistency is already established externally.  
**Confidence:** High, by the primary statements.

## Item 8: the conditional reaping argument (§3)

**Verdict:** HOLDS  
**Where:** “Proposition 4” and “Conversely, any model with.”  
**Finding:** Under the proposed universal killing test, the given ultrafilter means no real splits all infinite sets of L[a]. That is exactly the assertion that the old family is reaping, and its size is ℵ₁ by Item 1. The converse witness mechanism is valid: r>ℵ₁ makes this old family too small to reap, and thus yields one splitter over that same L[a]. Such a real prevents any ground nonprincipal ultrafilter from generating, by the direct side-decision argument. Schilhan JSL 2022 Theorem 5.4 supplies the announced countermodel to the positive universal test with a lightface ultrafilter; the old positive implication remains correct as a conditional.  
**Consequence:** The reduction is sound and does not compete with the already-recorded negative answer.  
**Confidence:** High, by the definition of r and the primary source.

## Outside the brief

No additional result was audited.
