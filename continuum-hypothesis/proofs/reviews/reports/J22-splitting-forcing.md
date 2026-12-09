# Codex report J22: PR #77, splitting forcing and nameable ultrafilters

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J22
- PR: #77   Route to: the thread that owns PR #77
- Note: large-numbers/SPLITTING-FORCING-AND-ULTRAFILTERS.md at commit 5cb1a7b266f4f3a988725b1434756679b6d73f96
- Brief: large-numbers/reviews/SPLITTING-FORCING-REFEREE-BRIEF.md, items 1–9
- Date: 2026-12-01
- Sources actually read: the pinned note and brief; CH-MASTER-STATUS.md §3; SPLITTING-REAL-AND-ULTRAFILTERS.md Thm A and Thm 7; [Schilhan 2106.07511, Defs 1.1–1.2, Thms 1.3, 2.8 and §4](https://arxiv.org/pdf/2106.07511); [Shelah, *Vive la Différence I*, Def 2.11 and the fusion proof in §2.13](https://shelah.logic.at/files/130108/vive.pdf#page=6); [Schilhan 2009.06445, Prop 4.3, Cors 4.19–4.20](https://arxiv.org/pdf/2009.06445); [Spinas's *Splitting Squares* Oberwolfach account](https://ems.press/content/serial-article-files/46028#page=22) for the stated partition result, not for a direct proof of minimality. The final Spinas article was not checked directly. The Cohen product lemma, random product-measure iteration by Fubini, and Shoenfield absoluteness used from memory.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 1 | Facts F1–F4 | HOLDS | Primary sources support all four, including recovery of the generic from a new real. |
| 2 | Proposition 1.2 | HOLDS | The even half of either putative generic gives a proper smaller extension. |
| 3 | Proposition 2.1 | HOLDS | On bodies, a permuted cylinder pulls back to a finite union of cylinders. |
| 4 | Lemma 2.2 and Corollary 2.3 | FIX | The condition must force the ultrafilter axioms as well as membership. |
| 5 | Proposition 2.4 | FIX | Use later-block coverage, and require the linked-family assertion in both cones. |
| 6 | Proposition 2.5 | FIX | The top flip works, but its illustrative half-block restriction is not a condition. |
| 7 | Theorem B | HOLDS | The current or previous block carries the required fixed positive fraction. |
| 8 | Theorem B′ | HOLDS | Shoenfield supplies an old witness, and the witness property is Π¹₁. |
| 9 | Propositions 3.3 and 3.4 | FIX | Round block mass upward in 3.3; the summable hitting tree in 3.4 works as written. |

## Item 1: Facts F1–F4 (§0)

**Verdict:** HOLDS
**Where:** §0, “Facts used”
**Finding:** Putting A_k = {0,1} in Shelah's definition of Q(A) recovers the cofinite covering requirement, with the function recording a witness threshold at each node removable by choosing the least threshold. His fusion argument establishes properness and bounding. Schilhan 2009.06445 Prop 4.3 supplies continuous reading on a strengthened splitting condition. Its Cor 4.19 gives explicitly that for each new real y there is a ground continuous code f with f(y) = x_G; Cor 4.20 states minimality for intermediate ZFC models. Thus the introduction of 2106.07511 can be read with the stronger real form needed in Prop 1.2. The numbering in the accessible 2009.06445 is Cor 4.20 for the minimal extension and Cor 4.19 for the real recovery; its Lemma 4.21 is a different result. Schilhan 2106.07511 Thm 2.8 states failure of the weak Sacks property below every condition. Spinas's Oberwolfach account supports the partition-theorem attribution, while the actual minimality inference here is sourced directly to Schilhan.
**Consequence:** The black boxes used for the generic extension and in Prop 1.2 are available.
**Confidence:** high in all four facts from the named statements and proofs; the source history for the final Spinas article was not independently checked.

## Item 2: Proposition 1.2 (§1)

**Verdict:** HOLDS
**Where:** §1, “Proposition 1.2”
**Finding:** A ground bound for a new function prevents it dominating every ground function, by increasing the bound by one. Properness preserves ω₁. The Cohen real's even and odd coordinates are generics for the corresponding Cohen product. For the random case the coordinate split preserves the product probability measure; Fubini gives a random first coordinate and a random second coordinate over the first-coordinate extension. This uses the product-measure algebra or equivalent iteration, without assuming that rectangles are dense in the product-measure algebra. Either even-coordinate real is new over M and its odd coordinate is new over the even-coordinate model. By F3, the even coordinate constructs x_G over M. The generic filter is determined by the branch: the conditions either refining a given ground tree or avoiding its body are dense, using the cone at a node outside the given tree for the latter. Hence M[x_G] = M[G], contradicting the nontrivial odd-coordinate extension.
**Consequence:** The three named kinds of real do not occur over M in the splitting extension.
**Confidence:** high; all three deductions use the stated sources with their intended forcing interpretations.

## Item 3: Proposition 2.1 (§2)

**Verdict:** HOLDS
**Where:** §2, “Proposition 2.1 (automorphisms)”
**Finding:** Pass to prefix trees of the transformed closed bodies. Each nonempty cylinder section pulls back to a finite union of cylinder sections for coordinate permutations, and a single nonempty component gives cofinite coverage. A permutation sends cofinite subsets to cofinite subsets. Bit flips only exchange the roles of the two values at the affected coordinates. The inverse transformations have the same properties. Thus the transformations induce ground order automorphisms, with the induced action on branch names.
**Consequence:** The coordinate maps used in the orbit argument and local flip are genuine automorphisms.
**Confidence:** high; both operations preserve the exact splitting-tree definition.

## Item 4: Lemma 2.2 and Corollary 2.3 (§2)

**Verdict:** FIX
**Where:** §2, “Lemma 2.2 (orbit test)” and “Corollary 2.3”
**Finding:** If r lies below p and γ(p), the generic below r and its inverse image are generic below p and produce the same extension. Therefore the same formula with the same ground parameters defines the same subset of its reals. Their two values of the branch name are x and γ⁻¹(x). However, the assertion that the definition yields an ultrafilter in a particular M[G] does not itself give the ultrafilter axioms in every generic below a condition forcing a particular membership answer. A truth-lemma refinement to a condition forcing those axioms can destroy compatibility with a given γ.
**Fix:** Require p to force both that the ground-parameter definition gives a nonprincipal ultrafilter and that the specified side belongs to it. Use the same hypothesis in Cor 2.3. Then any r below both p and γ(p) forces the intersection in the ultrafilter and for σ_A forces the complement of A in it. The tail-flip incompatibility and the stated existential conclusion follow. The dense supply of such deciding conditions is relative to a cone forcing the ultrafilter assertion, or can be stated along the actual generic.
**Consequence:** The orbit obstruction works for conditions forcing the full definability and ultrafilter assertion.
**Confidence:** high; transported generics alone do not transfer a statement from an unrelated extension.

## Item 5: Proposition 2.4 (§2)

**Verdict:** FIX
**Where:** §2, “Proposition 2.4 (rigid conditions exist)”
**Finding:** Beyond every block touched by a finite node, each coordinate can receive either value, preserving cofinite coverage. The stronger proof wording “for n beyond |t|” can fail in the partly read block if t already uses its omission. Each pair of branches meets in each block since its size is at least three. In particular eventual complements cannot both be branches below T. The analytic linked-family test is Π¹₂: failure has two reals with analytic witnesses for membership and a finite intersection. Shoenfield transfers it. The general-name sentence must put both values into the same family. Literally requiring only q to force membership is insufficient: use two cones deciding different single omissions in the first block, exchanged by swapping those positions, and a name for the even numbers in one cone and the odd numbers in the other. The first cone forces membership in the linked singleton family of the even numbers.
**Fix:** Use the cofinite later-block argument. In (c) for an arbitrary name require both q and q′ to force membership in the same coded family (it is enough if T does), and state the claim for cone maps giving two valid generic evaluations. This covers the relevant ground isomorphisms. For (d) record that no finite-intersection contradiction arises from the direct overlap in Lemma 2.2; this is not a sufficiency criterion for ultrafilter existence.
**Consequence:** The rigid condition for the branch itself is valid, and the linked-family extension holds with both membership premises.
**Confidence:** high; coverage and intersection are blockwise, and both forcing premises are explicit.

## Item 6: Proposition 2.5 (§2)

**Verdict:** FIX
**Where:** §2, “Proposition 2.5 (local flips for other names)” and the paragraph immediately following it
**Finding:** In any untouched pair, the unique omission can be at the specified coordinate or in its partner block. This gives cofinite coverage. Equal block sizes make each tail swap an automorphism preserving P₂, and it changes the selected blocks to their complement except for finitely many initial pairs. The illustrative first-half/second-half “extension” offered afterward forbids an omission at infinitely many coordinates, which are then fixed to 1, so it is not a splitting condition as described.
**Fix:** Retain the proposition and delete the illustrative restriction. The conclusion about P₂ is a flip at its top, and the displayed proof makes no assertion of a flip below every refinement.
**Consequence:** The local flip is sound; the stated illustration does not decide the hereditary issue.
**Confidence:** high; the displayed tree and the illustrative restriction have different covering behavior.

## Item 7: Theorem B (§3)

**Verdict:** HOLDS
**Where:** §3, “Theorem B (density zero cannot be the twist)”
**Finding:** W_A is ground, being computed from A, rational δ, and the ground partition. Select unbounded m with |A ∩ m| ≥ δm; their corresponding j are unbounded. If the current-block term is less than δm/8, the preceding block has at least (7δ/8)m − b_(j−1) points. For large j, b_(j−1) ≤ (3δ/4)b_j, so this is at least (δ/8)b_j, witnessed at m′ = b_j for the preceding block index. Thus W_A is infinite even if the success alternates between the two block positions. The splitter cuts W_A into two infinite parts. Witness endpoints on either part are unbounded, giving limsup at least δ/8 for the corresponding side in A. The partition is fixed independently of A and so the one set Y defeats all old potential generators simultaneously. Neither side of Y can belong to F_Z when the family is U₀ disjoint from Z.
**Consequence:** Density-zero survival is excluded for every splitter over M, regardless of its forcing presentation.
**Confidence:** high; the constants and both subsequences check directly.

## Item 8: Theorem B′ (§3)

**Verdict:** HOLDS
**Where:** §3, “Theorem B′”
**Finding:** For fixed W, the claim that every infinite S ⊆ W gives a positive restriction is Π¹₁: combine the universal real quantifier with the Π¹₁ ideal-complement test. The additional existential W makes the witness assertion Σ¹₂. Shoenfield gives an old witness when needed and the witness property holds in the ambient model, including its new infinite subsets. Fin uses singleton blocks, and the exact fixed positive fraction from Theorem B verifies the stated witness property for Z.
**Consequence:** The block obstruction extends to the stated class of analytic ideals.
**Confidence:** high; both uses of absoluteness have the required complexity.

## Item 9: Propositions 3.3 and 3.4 (§3)

**Verdict:** FIX
**Where:** §3, “Proposition 3.3” and “Proposition 3.4”
**Finding:** The 3.3 rounding error per block can add up across an arbitrarily large group, so the displayed lower bound on the group sum needs a direction for the rounding. For the tree, each positive band is finite since a_j → 0, and a finite node can have used the allowance in only finitely many such bands; their union is finite. Thus every sufficiently late coordinate can be chosen or omitted. Every branch has finite mass by the geometric series and the finite weight of any finitely many exceptional indices above 1. For 3.4, use the splitting tree from item 5: its complement omits at most one point of each block, so its harmonic sum is bounded by the stated reciprocal endpoint series. Lemma 1.1 gives infinitely many hits of every old infinite X, in fact with infinite complement in X as well. This works over the ground and is independent of 3.3.
**Fix:** Use positive integers for the harmonic weights, ignoring 0 or assigning it an arbitrary finite weight. For each k ≥ 1 and j ∈ G_k, take all of I_j if s_j ≤ 1/k; otherwise choose points until first reaching 1/k. Then min(s_j,1/k) ≤ a_j ≤ 1/k + 1/b_j and Σ_(j∈G_k) a_j ≥ 1/k, with no accumulation of downward error. Allow the finitely many a_j > 1 as free coordinates or use all integer bands. State later-band coverage of each node as above.
**Consequence:** The block-witness obstruction to the summable ideal is valid after this proof adjustment. Prop 3.4 gives precisely the necessary small hitting set for the summable ideal; an ultrafilter surviving modulo the ideal still needs the separate survival argument.
**Confidence:** high; the upward rounding, finite-band coverage, and reciprocal bound are explicit.

## Outside the brief

**Verdict:** NOT CHECKED
**Where:** §3, Theorem B and the summable-ideal discussion
**Finding:** Exact literature priority was not established. Schilhan 2106.07511 §4 distinguishes preservation of suitably reinterpreted Borel unions as P-points in the splitting iteration from ordinary preservation of ground P-points, which a splitting real itself prevents. That discussion does not directly settle the summable-ideal quotient considered here.
**Consequence:** No priority claim or stronger quotient preservation statement follows from this audit.
**Confidence:** high in the source distinction, undetermined for priority.
