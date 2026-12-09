# Codex report J31: PR #107, rigid Jensen blocks

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J31
- PR: #107   Route to: the thread that owns PR #107
- Note: large-numbers/reviews/J1-RIGID-JENSEN-BLOCKS-NOTES.md at commit 5cb1a7b266f4f3a988725b1434756679b6d73f96
- Brief: large-numbers/reviews/J1-RIGID-JENSEN-BLOCKS-REFEREE-BRIEF.md, items 1–8
- Date: 2026-12-01
- Sources actually read: Pinned J31 note and brief; pinned PR 103 and PR 95 notes at the touched joins; J29 report; [Abraham 1984](https://people.math.wisc.edu/~awmille1/old/m873-09/bib/abraham2.pdf), §§2–3; [Kanovei–Lyubetsky 1408.3901](https://arxiv.org/abs/1408.3901), §§6–7, and abstracts [1702.03566](https://arxiv.org/abs/1702.03566) and [1905.11241](https://arxiv.org/abs/1905.11241); [Friedman 1990](https://www.logic.univie.ac.at/~dsyfriedman/papers/pi.1.2.singleton.pdf) and [introductory account](https://www.logic.univie.ac.at/~dsyfriedman/papers/pi.1.2.singleton.intro.pdf); [Friedman, Minimal coding](https://www.logic.univie.ac.at/~dsyfriedman/papers/minimal.coding.pdf), §1; [Fuchs–Gitman–Hamkins](https://ndl.ethernet.edu.et/bitstream/123456789/67593/1/490%202018.pdf#page=121), Theorem 2.3; [Fuchs–Hamkins–Reitz](https://arxiv.org/abs/1107.4776), ground definability.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 1 | Literature | FIX | The set forcing descriptions check out. Qualify the scope of the Friedman and literature claims. |
| 2 | Rigidity and ω₁ | FIX | Assume the Jensen tree poset has size at most ℵ₁ in W_α. |
| 3 | The unique Π¹₂ block | FIX | Pin the uniform relativized level predicate and state the ω₁ comparison. |
| 4 | Bukovský covering | HOLDS | Uniform covering by some regular uncountable ground cardinal is the right test. |
| 5 | Encoding by halves | FIX | Require disjoint bodies and import the old iterands by evaluated names. |
| 6 | Infinitely many new terms | FIX | Justify that B is a set in the stated extension. The finite-prefix induction then works. |
| 7 | Residual and absorption | FIX | Finite-prefix stabilization gives pointwise absorption only. |
| 8 | Minimal coding §1 | HOLDS | The size is exactly ℵ₁ and the finite-cone fusion proves the Sacks property. |

## Item 1: Literature (Finding 1.1)

**Verdict:** FIX
**Where:** Pass 1, Abraham 1984, Kanovei–Lyubetsky products and Friedman 1990.
**Finding:** Abraham constructs a countable-support set iteration over L, with uniqueness in the immediate successor extension (Lemma 2.4). The cited Kanovei–Lyubetsky forcings are finite-support set products over L, including products of cloned factors. Thus intermediate prefix models of any such ambient set extension are set-generic by the intermediate-model theorem. Applying PR 103 Corollary 2.7 also requires its stated iteration and base hypotheses. Friedman 1990 constructs a Π¹₂ singleton of constructibility degree strictly below 0# using class forcing. The introduction confirms the class-forcing construction. The pages checked in those two sources do not establish that this particular real belongs to no set-generic extension of L. The 1989 Minimal coding corollary gives a real for which non-set-genericity is explicit. The external literature checked here provides no rigid nongeneric block, but does not establish an exhaustive claim.
**Fix:** State the results of the cited constructions and the additional hypotheses for Corollary 2.7. Distinguish the paper's class-forcing construction from the separate non-set-generic claim. Supply a proof or a specific citation for the 1990 real, or leave its non-set-genericity unverified. Describe the search for rigid blocks as limited to these references.
**Consequence:** The cited set-generic examples do not supply a rigid nongeneric ω-block in the intended (IT) setting.
**Confidence:** Medium, including the scope of the checked sources.

## Item 2: Rigidity and ω₁ (Lemma 1.1)

**Verdict:** FIX
**Where:** Pass 1, the estimate on the family of maximal antichains.
**Finding:** CH and ccc make maximal antichains countable but do not bound how many there are without bounding the poset. For the tree forcing in (IT), its conditions are coded by reals, and CH then gives |[P_α]^{≤ω}| ≤ ℵ₁ in W_α. If ω₁^{W_α} is countable in W, Rasiowa–Sikorski in W gives a generic through each of two conditions with disjoint bodies, hence two distinct generic reals.
**Fix:** Add |P_α|^{W_α} ≤ ℵ₁^{W_α} for the filter statement, and explicitly take disjoint-body cones in the perfect-tree application so that the reals differ.
**Consequence:** The desired conclusion holds for the intended Jensen forcing.
**Confidence:** High.

## Item 3: The unique Π¹₂ block (Lemma 1.2)

**Verdict:** FIX
**Where:** Pass 1, relativized sealed levels and uniqueness in intermediate models.
**Finding:** For the standard construction, the Δ₁ definition of the level sequence over HC and the sealed-level branch test are in Kanovei–Lyubetsky, §§6–7 (Proposition 6.2, Lemma 7.1 and Corollary 7.2). The relativized definition should be made uniform in (x,u) for the chosen Jensen forcing. Real indexes and membership in the level can be checked using real codes for countable well-founded initial segments with the canonical construction certified there. The branch test then has the Π¹₂ form that every valid coded initial segment has a tree in its certified level through the candidate. At the actual prefix, Lemma 1.1 gives ω₁^{L[x,y↾n]} = ω₁^W, and any intermediate W′ containing W_{β+ω} has that same ω₁. So the test at that prefix uses the same canonical levels. Induction at a first differing term reduces uniqueness to rigidity over this actual prefix.
**Fix:** Name the precise standard construction and give the uniform HC definition after relativization. Prove the same level test in W′ at actual prefixes before using rigidity.
**Consequence:** The rigidity induction is sound once the stated projective definition is pinned down.
**Confidence:** High for the induction; medium for transcription of the chosen canonical definition.

## Item 4: Bukovský covering (Remark 1.3)

**Verdict:** HOLDS
**Where:** Pass 1, the statement and finite-stage application of the covering characterization.
**Finding:** The covering family lies in the ground, its values bound each f(i) by a set of ground cardinality less than κ, and the domain is a ground set. In the standard theorem one chooses κ regular uncountable in the ground. The existential formulation permits this choice, since any set forcing is κ-cc for a sufficiently large regular κ. Finite iterations of the ccc Jensen iterands are ccc and give uniform ω₁-covering.
**Consequence:** A failure to be a set extension first appears at the ω-limit in this comparison.
**Confidence:** High.

## Item 5: Encoding by halves (Theorem 2.1)

**Verdict:** FIX
**Where:** Pass 2, the split, imported iterand and decoding steps.
**Finding:** In a subposet of perfect trees, mere incompatibility in the subposet need not imply disjoint branch sets. Proper disjoint splits are available from the splitting nodes and closure under restriction. At each finite prefix Q′ needs the name for the poset computed internally in L[x,ẏ↾n]. This may be presented by translating the old names through the relation that each finite new generic induces the old finite generic, or defining the same evaluation directly in that inner model. The standard factorization then yields (1) without properness. The disjoint split gives R ∈ L[x,y], and the intermediate-model argument gives (2) under the stated stronger hypothesis that R belongs to no set extension of L[x].
**Fix:** Choose the canonical pair with disjoint bodies, specify the names recursively in the larger base, and use the standard dense branch recovery for tree posets closed under node restriction to identify the finite extension with the branch model.
**Consequence:** The proposed non-rigid encoding survives. The conditional ccc and rigidity assertions stay separate.
**Confidence:** High.

## Item 6: Infinitely many new terms (Theorem 2.2 and Corollary 2.3)

**Verdict:** FIX
**Where:** Pass 2, defining B and compressing its finite prefixes.
**Finding:** The proof needs B in N[G], not an externally selected subsequence. In a set-forcing extension N is definable there from a ground parameter by ground definability. Membership in N[y↾n] is uniformly definable from that ground and the finite prefix, for example by the standard real-generated intermediate extension construction using the complete Boolean algebra and a name for y. Separation yields B. At each finite skip the ground extension stays equal; at each retained n_k both prefix models add the same y_{n_k}, giving the displayed equality by finite induction. The recoding using r and the finite history is in N[G] and preserves newness. In Corollary 2.3 one must have the witnessing set extension itself inside W and the nontrivial iterands really add their branch.
**Fix:** Add ground definability and the uniform intermediate-extension statement before forming B. State the explicit N[G] ⊆ W hypothesis in the encoded application. Keep the λ > ω argument conditional on uniform reconstruction at intermediate limits.
**Consequence:** The load-bearing ω case is repairable by standard set-forcing facts; it yields no unconditional longer-length claim.
**Confidence:** High.

## Item 7: Residual and absorption (Question R* and Proposition 3.1)

**Verdict:** FIX
**Where:** Pass 3, the inference from stabilized finite-prefix models to the full block and the surrounding scope claims.
**Finding:** For m past B, the displayed induction does show that all finite-prefix models past m coincide. It does not show that the full sequence belongs to that model. A sufficient condition for the latter is a uniform definition of all the terms there. R* is a necessary exclusion test for ω-witnesses obtainable from the stated blocks over the relevant bases. It neither exhausts all possible ω-witnesses nor tests all countable lengths in Question F. For the disputed inference alone, let c be Cohen over N and use c(n) to choose between two fixed distinct N-reals for y_n. Then B is empty and every N[y↾n] equals N, while y computes c and is missing from N. This tests the inference, not the existence of an (IT) model with R*.
**Fix:** End the unconditional part of Proposition 3.1 at finite-prefix stabilization and pointwise membership. Retain the full-block inclusion only under a uniform reconstruction hypothesis. Restrict the class-forcing claim to the excluded set-generic constructions that actually supply an admissible ω-block with infinitely many new terms.
**Consequence:** Theorem 2.2 and the necessary ω obstruction survive. Proposition 3.1's claimed full-block absorption still needs an additional hypothesis.
**Confidence:** High.

## Item 8: Minimal coding §1 (Pass 3, item 6)

**Verdict:** HOLDS
**Where:** Friedman, Minimal coding, §1, especially rules (*) and (**) and Fusion on p. 239.
**Finding:** The perfect trees are reals of L[A], giving the size bound by CH. Rank extension produces conditions of unboundedly many, hence ℵ₁ many, ranks. Node restrictions and finite unions in §1 allow simultaneous refinements below the finitely many splitting cones while maintaining the fusion levels. For a width tending to infinity, group the input coordinates into successive finite intervals with width at least the number of cones at the corresponding stage. Decide the name on the whole interval in each cone and fuse. The finitely many values per position give the required ground slalom.
**Consequence:** Upgrade Sacks property to proved for the §1 set forcing, as also checked in J29. No higher coding stage is needed for this verdict.
**Confidence:** High.

## Outside the brief

No further item was audited.
