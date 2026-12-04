# Codex report J29: PR #103, perfect-tree codings

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J29
- PR: #103   Route to: the thread that owns PR #103
- Note: large-numbers/reviews/J1-PERFECT-TREE-CODING-NOTES.md at commit 5cb1a7b266f4f3a988725b1434756679b6d73f96
- Brief: large-numbers/reviews/J1-PERFECT-TREE-CODING-REFEREE-BRIEF.md, items 1–7
- Date: 2026-12-01
- Sources actually read: pinned note, brief, PR 100 and its J28 report, PR 95 witness setup, PR 119 scope warning; [S. Friedman, *Minimal coding*, introduction and §1, pp. 233–240](https://www.logic.univie.ac.at/~dsyfriedman/papers/minimal.coding.pdf), especially p. 239 (scanned) and p. 240; [Jech, *Applications of Forcing*, §15](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/15-applications_of_forcing.pdf). Standard factorization, measure Fubini and Shoenfield used in their standard forms.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 1 | Friedman's source theorem and the ω₁ forcing | HOLDS | The quotations hold; §1 gives a set forcing of size ℵ₁ and supplies the needed finite-cone fusion. |
| 2 | Minimality and Cohen/random exclusions | HOLDS | Minimality gives one rung and rules out the two generics over its own ground. |
| 3 | Single-use apparatus base | FIX | Pointwise constructibility of all prefixes does not reconstruct their sequence without a uniform decoder. |
| 4 | Composition, block witnesses and breaks | HOLDS | Intermediate models and two-step composition give the block criterion and constancy up to a break. |
| 5 | Good initial stages and locally generic universes | HOLDS | The break test is exact and one fixed L[x] as ground yields witnesses at all lengths. |
| 6 | Anatomy, twists and rigidity | FIX | Core implications hold with a recoverable twist and an explicitly interpreted iteration; fixed-bit overwrite is not a bijection. |
| 7 | Question R and its scope | FIX | R detects a specific ω-block obstruction; neither answer classifies all forcing-flat universes. |

## Item 1: Friedman's source theorem and the ω₁ forcing (Pass 1)

**Verdict:** HOLDS
**Where:** “Source facts” and “The case A ⊆ ω₁ is treated first”.
**Finding:** The introduction states cardinal/cofinality preservation, A definable from the real, and minimality for sets of ordinals, with the separate Cohen-class corollary giving an L-minimal non-set-generic real. In §1, R* is a set of perfect trees in L[A] of cardinality ≤ℵ₁ under its CH; Extendibility (p. 238) makes ranks cofinal in ω₁, giving equality. The displayed closure rules (*) and (**) on pp. 235–236 allow restrictions and finite unions. On p. 239 Friedman’s Fusion gives a common condition for any sequence of open n-dense requirements. For a name f∈ω^ω, choose D_n to decide f on the first-n-split cones. Each requirement is n-dense because one may refine the finitely many cones separately and take their finite union. This is precisely the finite-decision mechanism used for the ordinal-valued name on p. 240. A common refinement gives finite sets of candidates, of size at most 2^n, for f(n). For any prescribed increasing widths tending to infinity, at step n decide the entire finite block of indices whose allowed widths are between 2^n and 2^(n+1), using the 2^n cones. This yields the Sacks slalom formulation for the §1 set forcing, without a corresponding conclusion about all higher coding or an ω₁-length limit.
**Consequence:** The two expected tags for this literal §1 forcing can be upgraded with the stated source and argument.
**Confidence:** High. Checked the primary source including the scanned fusion and end-of-section pages.

## Item 2: Minimality and Cohen/random exclusions (Pass 1)

**Verdict:** HOLDS
**Where:** Lemmas 1.1–1.2 and “What Prop 6 … needs is more”.
**Finding:** For any new real x, R∈V[x] implies V[x]=V[R], so the old ground admits a chain of length 1 as soon as R is new, but not length 2. Cohen halves are mutually generic. For random use the product measure on the two halves and Fubini, giving that the second half is random over the extension by the first, hence outside it. Minimality at the first half contradicts that. If the minimality ground is larger than L, a real generic over L need not be generic over it; this argument by itself cannot give the stronger exclusion.
**Consequence:** A forced block needs separate control of the initial base and limit extensions when used to exclude L-generics.
**Confidence:** High, by the explicit degree calculation and standard product-measure iteration.

## Item 3: Single-use apparatus base (Pass 2)

**Verdict:** FIX
**Where:** Proposition 2.1, “a_α ∈ L[p_{α+1}] … so ⟨a_α⟩ ∈ L[⟨p_α⟩]”.
**Finding:** SU puts each prefix and each real in the apparatus model. It does not choose, there, the intended prefix from all the sequences constructible from its apparatus. Pointwise membership in a transitive ZFC model does not generally put the indexed sequence in it: a countably closed generic subset of ω₁ can have all proper initial segments in the ground while itself being new. This is a countertest to the inference, not an (IT) counterexample satisfying σ.
**Fix:** State a uniform decoding hypothesis: one rule available in L[⟨p_α⟩] recovers a↾α from (α,p_α), for example because the apparatus has an explicit tagged prefix field. Then Replacement recovers the sequence and the equality follows. Even literal SU alone gives all reals by IT1, so condition (b) of good base fails, whether or not the apparatus base equals W.
**Consequence:** The apparatus still cannot be good under SU and IT1. Equality and the trivial argument for (a) require the extra decoder.
**Confidence:** High for the logical distinction and the repair.

## Item 4: Composition, block witnesses and breaks (Pass 2)

**Verdict:** HOLDS
**Where:** Lemma 2.2, Theorem 2.3 and Lemma 2.4.
**Finding:** For β≤β′≤γ, W_β′ is an intermediate model generated by the indicated set. Quotient genericity and two-step iterations give both directions needed in Lemma 2.2. At a forcing-built block the original sequence is strongly new over W_β by IT3; the r-coded fibre maps have inverses and yield equality of earlier intermediate extensions. The image sequence is in that same generic extension. A first failure cannot be a successor by finite composition; a later base below the break has no earlier failure by the intermediate-model theorem and cannot pass through the break by composition. The ω₁ sentinel is handled by the same no-earlier-failure argument.
**Consequence:** A witness is obtained for the block’s own λ. This gives no inference from a single short block to every countable λ.
**Confidence:** High, using the specified intermediate-model and recursion hypotheses.

## Item 5: Good initial stages and locally generic universes (Pass 2)

**Verdict:** HOLDS
**Where:** Proposition 2.5 and Corollaries 2.6–2.7.
**Finding:** For W_β=L[x], H_N follows by joining x with the given real in H. By IT1, no break means any real is in a later forcing extension of W_β. At a break δ, a code of the whole prefix in a single extension would give the forbidden intermediate W_δ. Hence absence of the specified λ-witness forces ν(β)≤β+λ for each β containing r. In the ω case, the next proper limit above any β is β+ω. The locally generic argument fixes a common L[x] for every stage, then uses quotient genericity between two stages and applies Theorem 2.3. The suggestion that this is strictly beyond the full set-forcing case is explicitly unproved.
**Consequence:** The all-length exclusion via locally generic stages survives. The one-break criterion remains length-specific.
**Confidence:** High for the stated implications; no example separating local and whole genericity was sought.

## Item 6: Anatomy, twists and rigidity (Pass 3)

**Verdict:** FIX
**Where:** Propositions 3.1–3.3 and the displayed example “bit-twist”.
**Finding:** At a break no earlier real ground L[x] inside W_β can build W_δ by forcing, since W_β would be an intermediate model. The absence of L-Cohen/random reals uses PR 100 Proposition 6; the blanket almost-disjoint consequence should have J28’s presentation qualification. For Prop 3.2, with R in the enlarged base, mutual recoverability of each term and its prefix yields the claimed strong newness and the block stays inside the same forcing extension. Overwriting one fixed bit is not invertible on all reals, so it is not an example of the displayed assumption. In Prop 3.3, the first genuinely changed coordinate of a purported twist with unchanged earlier prefix cannot be another generic for the same forcing by rigidity. With a well-defined iteration of names and real-generated factors, induction identifies all coordinates of any purported full generic. The unique-generic definability in (3) follows only under the stated uniform Π¹₂ characterization with correctly coded parameters and scope.
**Fix:** Use a coordinate-indexed family of maps from the enlarged base with inverses on their ranges, such as a fixed-bit flip; if the example must encode R on the face of the result, choose disjoint body cones at each stage as in the actual forcing argument. Explicitly require total uniform names for the actual iterands under arbitrary prefixes, the usual ground iteration representation, and a countable-length code in r. Restrict the rigidity claim to changing a genuine stage generic for the same forcing and predecessor.
**Consequence:** The verified block repair is a criterion at that block’s length and assumes the enlarged generic extension is inside W.
**Confidence:** High for the algebra of the inverse maps and rigidity induction; the exact scope of the Π¹₂ characterization is checked separately in J31.

## Item 7: Question R and its scope (Pass 3)

**Verdict:** FIX
**Where:** “Question R (the residual)”, “A no kills the family”, and Remark 3.4.
**Finding:** An actual Q_β-generic block above a base containing r gives an ω-witness. That implication does not exclude flatness at a longer λ. Conversely failure to be generic for the prescribed Q_β says nothing by itself about other forcings over W_β or larger bases. Also Q_β belongs to the stage determined by a↾β but its genericity is a property of the candidate block in the given ambient model, not of that prefix alone. Remark 3.4 explicitly reports a limited literature sample and does not establish a classification of all rigid constructions.
**Fix:** State R as a necessary obstruction for ω-flatness in the stated stage family (at all relevant β with r∈W_β), and keep possible noncanonical or longer blocks separate. Replace the first sentence of Remark 3.4 by “Q_β is determined by the prefix, but whether the block is generic is an additional assertion.” Avoid “no kills the family” except for the corresponding ω-flat configuration.
**Consequence:** Theorem A’s failure length may exceed ω, so the broad exclusion does not follow from these ω-block observations.
**Confidence:** High on the quantifier and forcing scope; no new candidate construction was attempted.

## Outside the brief

No further item was audited.
