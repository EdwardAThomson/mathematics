# Codex report J33: PR #109, steering defence and the killer hunt

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J33
- PR: #109   Route to: the thread that owns PR #109
- Note: large-numbers/KILLER-HUNT.md at commit 8e2905d35e48c044fcf72d12c23313808dff65bc (blob 9bb038683909aa8ca415f9dbbe67da314f963dab)
- Brief: large-numbers/reviews/KILLER-HUNT-REFEREE-BRIEF.md, items 1–10
- Date: 2026-12-01
- Sources actually read: the note and brief, CH-MASTER-STATUS.md §3, ULTRAFILTER-PROGRAMME-PLAN.md, the relevant portions of SUMMABLE-TWIST-AFTER-SPLITTING.md §§0–3, KEY-LEMMA-ALL-NAMES.md §0, the product convention in RIGID-GLOBAL-NAMES.md §0, the PR 76 Proposition 5 and Theorem 7 and PR 77 Theorem B passages, [Schilhan, Some combinatorial properties of splitting trees](https://arxiv.org/pdf/2106.07511) §§1–2, and [Laguzzi–Mildenberger–Stuber-Rousselle, On splitting trees](https://arxiv.org/pdf/2004.10840) §§1–2. Ran the repository script from the pinned revision.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 1 | (R1) below arbitrary p | HOLDS | Any fixed nonempty front cone gives a positive piece when the bounded-read set is positive. |
| 2 | Theorem J, recursion and cost | HOLDS | Stages protect disjoint points, and the branch restrictions are clopen stage predicates with summable exception budgets. |
| 3 | Theorem J, splitting | HOLDS | A fresh pair of consecutive steps above the node realizes every value in the second step's blocks. |
| 4 | Theorem 1 | FIX | The greedy level sequence can lose almost all weight. Derive the result from the independently proved Theorem 2. |
| 5 | Theorem 2 | HOLDS | Finite fixed types and an exact case split furnish unrestricted protected weight. |
| 6 | Theorem 3 | HOLDS | Canonical paths inside the arbitrary condition replace all product concatenations. |
| 7 | Corollary 4 | HOLDS | Theorem 3 supplies exactly the uniform ground-model hypothesis of PR 85 Theorem 1.2(a). |
| 8 | Comparison with history and density-zero arguments | FIX | The common-complement and density comparisons stand. The asserted bound from the sketched cheap-history estimate is unsupported. |
| 9 | Literature match | NOT CHECKED | Related splitting fusions were located. Priority for this specific argument was not established. |
| 10 | Finite steering script | HOLDS | All 16 runs had zero protection errors and zero projection failures. |

## Item 1: (R1) relative to p (§0)

**Verdict:** HOLDS

**Where:** §0, “(R1) relative to p.”

**Finding:** For any fixed node on the finite block front, each point of the bounded-read set is forced on its cone to exactly one bit by the definition of the reading length. The two subsets partition the positive set, so at least one is positive. Restriction to a node is a splitting condition. If no bounded-read set is positive, removing any one leaves a positive tail, since the finite-sum sets are closed under finite unions.

**Consequence:** The tail used in each finite type argument is positive.

**Confidence:** High, by compactness, the defining modulus, and the ideal property.

## Item 2: Theorem J, recursion, closure and cost (§1.2)

**Verdict:** HOLDS

**Where:** §1.2, “Recursion (in L)” through “Cost.”

**Finding:** At level k_t the front of p is nonempty and finite. Each node has a continuation to K ≥ k_t, and the given steering map on F_K can be composed with a fixed such continuation. Thus E_t is defined even on nodes reached by an arbitrary former deviation. The hypothesis gives the prescribed finite weight δ_c with a trimmed bound 2δ_c. Equivalently, if trimming is left to the recursion, take K also large enough to remove the finitely many points of weight greater than δ_c. The sets G_t have reading lengths in disjoint successive bands and each class stops in finitely many steps because the minimum contribution per step is δ_c. A violation of the free-step quota is seen at a finite level, so the set of allowable branches is closed in [p]. It is nonempty by following the canonical extensions. Taking its prefix tree recovers that body. At protected steps the steering assertion applies to the actual starting node of the branch. All wrong points are in at most two G_t per class, with total error at most 4∑(c+1)^(−2) < 8.

**Consequence:** The proposed tree and positive old set meet the KL cost requirement once splitting is checked.

**Confidence:** High, by tracking the level and cost inequalities and the domain of every extension map.

## Item 3: Theorem J, splitting (§1.2)

**Verdict:** HOLDS

**Where:** §1.2, “q is splitting.”

**Finding:** For an arbitrary prefix u, follow a compatible allowable branch to a step boundary at or past u, then go canonically. For any sufficiently late block j, let j lie in [k_(t+1), k_(t+2)), with both steps t and t+1 strictly later in class index than the class meeting u. The start node z at k_t may be reached canonically after the previous prefix. The inequality j ≥ k_(t+1) ≥ θ_t ≥ thr_p(z) allows a p-branch from z realizing any given value in I_j. Use that branch only through k_(t+2) and go canonically afterwards. Only t and t+1 can spend allowances in those new classes. They require at most two allowances even when in the same class. The argument works independently for each j beyond one finite cutoff, including block boundaries. Every partial binary-block node is covered by moving to a later block boundary on an existing branch.

**Consequence:** The body in item 2 really is a splitting condition below p. This uses full projection separately at each future block, which is exactly the required quantifier, rather than a simultaneous projection condition.

**Confidence:** High, by the explicit two-step branch construction.

## Item 4: Theorem 1 and chained levels (§1.3)

**Verdict:** FIX

**Where:** §1.3, case (a), “choose levels … one at a time.”

**Finding:** The fixed-node unreachable case is sound. In case (a), each forbidden set is of finite weight, but at successive chosen levels the forbidden set changes. This does not imply the chosen sequence accumulates weight δ. For example, on a full product with a distinguished zero and another symbol, for k ≥ 3 let Q_k(e)=0 exactly when the first floor(k/2) symbols are not all zero and the last symbol is zero. Its least reading length is k. Each fixed node can reach 0 at all sufficiently large levels, yet if the current front is at depth l, the all-zero node cannot reach 0 whenever floor(k/2) ≤ l. The displayed full-front greedy method therefore requires each next k ≥ 2l+2. With disjoint R_k of weights between 1/(2k) and 1/k, the sum of the selected level weights is bounded by 1/K from an initial K, even though the total weight diverges. Such finite R_k can be chosen successively from sufficiently far harmonic tails.

**Fix:** Remove the direct greedy proof and derive the theorem from Theorem 2 at product cones or Theorem 3 at arbitrary splitting conditions. That use is noncircular: the default-type proof of Theorem 2 establishes (Steer) with one level k, then applies Theorem J. It never uses Theorem 1 or the greedy accumulation.

**Consequence:** Theorem 1 and its one-bit applications survive. The issue does not enter Theorems 2 or 3.

**Confidence:** High, by the countertest to the stated accumulation and the proof dependency.

## Item 5: Theorem 2 and its case split (§2)

**Verdict:** HOLDS

**Where:** §2, “Fix a default” and Theorem 2.

**Finding:** Work beyond the stem's block boundary, as in the standing product convention. Each level gives finitely many maps from its front to two bits, so at least one class of points with long reading length remains positive. Fix the chosen types before splitting cases. If every K admits a k>K with bit 0 reachable from every front node, one k suffices, since its fixed type has arbitrarily large finite weight. Otherwise some K has a bad front node for each k>K. Exact negation plus the finite front yields a single such node w₀ for unboundedly many k. At those k all level-k continuations of w₀ have chosen bit 1. In either case choose a finite positive-type set of the needed trimmed weight, extend each node at level k along the default long enough to reach the maximum reading length, and apply Theorem J. Restricting to w₀ only makes reading lengths shorter; the old uniform upper lengths remain valid, and points with locally bounded reading lengths can alternatively be handled by (R1). The argument establishing actual protection does not require the old bounds to be newly minimal. More explicitly for the formal statement of Theorem J on that cone, either the bounded local case (R1) has already solved KL, or discard the finite-weight set of points of local reading length at most K before taking a finite piece of B(k).

**Consequence:** The product result is established directly from the steering criterion.

**Confidence:** High, by checking the quantifier negation, finite type selection, and restriction of reading lengths.

## Item 6: Theorem 3, arbitrary splitting p (§3.1)

**Verdict:** HOLDS

**Where:** §3.1, “Node-dependent default” and “Steering inside p.”

**Finding:** Every node has a branch continuation, and finite branching gives the lexicographically leftmost one by least possible next symbol. The map can be formed in L. The positive type at level k assigns a bit to each node via evaluation on that node's own branch. Agreement through the old reading bound suffices for every protected point. The case-(a) canonical extension is a prefix of that very branch. The case-(b) restriction keeps every such branch through a continuation of w₀. If local least reading lengths change, use the same (R1) convention and finite-weight deletion described for item 5. All remaining extensions use only the two-step projection argument with thresholds inside p. None requires tail choices from a Cartesian product.

**Consequence:** KL holds at every splitting condition below T, for every ground continuous name and positive ground set, independently of item 4.

**Confidence:** High, by checking the leftmost branch, the type classes, and the projection argument for arbitrary p.

## Item 7: Corollary 4 and its interface (§3.2)

**Verdict:** HOLDS

**Where:** §3.2, “Corollary 4.”

**Finding:** The hypothesis of PR 85 Theorem 1.2(a) is precisely KL(q,f,A₀) for every splitting q≤T, continuous ground f on [q], and positive ground A₀. Theorem 3 has all three quantifiers. Finite fronts, canonical branches, type choices and weight tests are definable ground operations, and choice and recursion occur in L. PR 85's theorem uses continuous reading on a strengthened cone and the resulting density. This item checks the implication from Theorem 3; the separate proof of PR 85 Theorem 1.2(a) is the subject of J23.

**Consequence:** With that ground recursion and its lightface-definability convention, the conclusion is the local splitting counterexample, leaving the boldface assertion untouched.

**Confidence:** High for the interface and scope.

## Item 8: Comparisons with earlier defences (§3.3)

**Verdict:** FIX

**Where:** §3.3, checks 1–2.

**Finding:** The distinction from Proposition 2.5 in PR 85 is sound: a canonical-step avoidance claim is not a common-complement claim on all branches. The counting inequality in Proposition 3.1 makes no claim that such avoidance is impossible. The next assertion goes further by treating the sketched estimate (*) as established and claiming that the particular steering output falls below its threshold. Neither follows from what is proved here. The comparison with PR 77 Theorem B is sound: each finite deviation piece has zero upper density, with no bound on the upper density of their countable union. Even one finite piece per class can occupy arbitrarily large fractions of growing initial intervals. Summable weight is subadditive over countable unions with summable budgets, which is the property used by Theorem J.

**Fix:** Keep the distinction from the no-common-complement result and from the density-zero theorem. Replace the sentence asserting that steering's output lies below the threshold in (*) by noting that the auxiliary estimate is unproved and unused by Theorem 3.

**Consequence:** The steering result stands without a quantitative assertion about the history-name examples.

**Confidence:** High, by inspecting the hypotheses and the distinct cost bounds.

## Item 9: Literature cross-check (§Sources)

**Verdict:** NOT CHECKED

**Where:** Sources, “No new literature was read …”.

**Finding:** I checked Schilhan's results on splitting trees, including Lemma 2.6 and the nearby finite-covering arguments, and the Axiom A/fusion work in Laguzzi–Mildenberger–Stuber-Rousselle, especially Proposition 2.7. These are relevant antecedents for tree refinements, but they do not supply in the passages checked the exact default-future-type dichotomy and summable two-step protection argument. I did not establish priority, including in the wider creature-forcing literature.

**Consequence:** No priority claim or citation asserting the exact result should be inferred.

**Confidence:** Medium for the limited comparison, with priority open.

## Item 10: Finite steering computation (§3.3)

**Verdict:** HOLDS

**Where:** §3.3, check 5 and killer-hunt/steering_check.py.

**Finding:** Ran `python3 large-numbers/killer-hunt/steering_check.py` from the directory containing the pinned file (Git blob 241f428423e900b619a605e915b1dd849be0a344). It exited 0. For the four supplied families, each of two seeds and both bits, all 16 runs reported 2,809 branches, zero protected-point errors and zero projection failures. Some cases reported unsteerable nodes, and the program counts them rather than protecting those nodes. The finite product script uses at most one deviation per two-step class. The mathematical arbitrary-p proof uses two consecutive steps when needed, so the run supports the stated finite bookkeeping only.

**Consequence:** The expected numerical report is reproduced. It does not establish the infinite positive-type argument or the arbitrary-p thresholds.

**Confidence:** High for the witnessed run and its stated limits.

## Outside the brief

No additional result was reviewed.
