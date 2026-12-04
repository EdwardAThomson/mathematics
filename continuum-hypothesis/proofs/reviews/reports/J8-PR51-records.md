# Codex report J8: PR #51, second-order naming records across universes

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J8
- PR: #51   Route to: the thread that owns PR #51
- Note: large-numbers/SECOND-ORDER-RECORDS-ACROSS-UNIVERSES.md at commit 1578644c761ab73e9d167647c5ccc3ed372f3c5e (blob d93b538536905fa0e7ab5c6fe2a8f801f11b9bb5)
- Brief: large-numbers/reviews/CH-COST-AND-RECORDS-REFEREE-BRIEF.md, items 1–5, at the same commit (blob d31025217f6d83aeced6faed8a1a404317bc6598)
- Date: 2026-11-30
- Sources actually read: the note's setting, §§1–2 and §2c–d, §1 of `SECOND-ORDER-RUNGS.md`, §4a of `AXIOMS-THAT-DECIDE-CH.md`, and the statement and bounding argument in `JENSEN-NAMING-UPPER-BOUND.md`, all at the pinned commit. External sources: [Jech, Set Theory, Theorems 25.4, 25.20 and 25.26](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/25-descriptive_set_theory.pdf) and [Lemma 14.37 and (14.38)](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/14-forcing.pdf), [Sy D. Friedman, The Π¹₂-Singleton Conjecture: An Introduction, items 7–8](https://www.logic.univie.ac.at/~dsyfriedman/papers/pi.1.2.singleton.intro.pdf), and [Kechris, Set theory and the analyst, discussion of zero sharp](https://link.springer.com/article/10.1007/s40879-018-0278-1). The forcing translation, literal complexity and length checks, and truth diagonal were reconstructed below. The full proof from PR #50 was outside the assignment.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 1a | Theorem 1(2), Cohen forcing translation | HOLDS | Nice names have arithmetic validity, and each forcing clause preserves the liberal class with linear size. |
| 1b | Theorem 1(2), homogeneity | HOLDS | A finite bit flip makes any two conditions compatible and fixes ground number names. |
| 2 | Theorem 1(3), constructibility guards | FIX | Use a recursive stop at either level-two class so the guard placement on liberal formulas is explicit. |
| 3 | Theorem 1(1) and Th²(L) | HOLDS | Low-level truth is absolute, and a parameter-free definition of Th²(L) in the extension would translate to one in L. |
| 4a | Theorem 2, zero-sharp singleton | HOLDS | Friedman's cited item 8 explicitly gives the parameter-free Π¹₂ singleton. |
| 4b | Theorem 2, χₙ and the logarithmic bound | FIX | Bind the budget numeral once to obtain the stated symbol coefficient. |
| 4c | Theorem 2, general pattern | HOLDS | A fixed oracle algorithm for the truth set gives the same arithmetic maximum predicate. |
| 5 | §2d and PR #50 | FIX | The quoted eventual bound is right. Distinguish its eₙ consequence from Proposition 8's explicit all-input estimate. |

## Item 1: Theorem 1(2), Cohen forcing (§1)

**Verdict:** HOLDS (1a, 1b)

**Where:** §1, the paragraphs starting “Proof of 2” and “Condition quantifiers are number quantifiers”.

**Finding (1a):** Represent a nice name by the set of pairs (i,s) with s in the antichain for i. Whether each such section is an antichain is arithmetic in the code. Write D(X) for this fixed arithmetic guard. For the positive membership atom, force t ∈ X exactly when conditions q below p compatible with some selected s for the value of t are dense below p, i.e. every q ≤ p is compatible with some such s. For the negative atom, require that no such s be compatible with p. This follows by applying the atomic Boolean-value rule to the join of the selected s. Both tests are arithmetic and a fixed-size context around the term. The existential name clause adds D(X) conjunctively to its witness requirement. The universal name clause adds ¬D(X) disjunctively. Any new condition quantifiers range over numbers. For both liberal classes the induction follows their closure rules, including the inherited opposite class of level k−1. Every clause inserts each immediate translated child exactly once, with fresh bound variables. Atoms and quantifier guards have bounded overhead per source node, so the whole result has linear size. The induction also works without a finite level constraint for an arbitrary ℒ₂ formula.

**Finding (1b):** For p and q, flipping each of the finitely many conflicting bit positions gives an automorphism π for which π(p) and q are compatible. By the automorphism lemma, opposite decisions of a sentence with only check-name number parameters are impossible, since π fixes these names. A condition deciding the sentence exists densely. If L[c] satisfies ψ(m), the truth lemma supplies a condition in its generic filter forcing it, and every condition then forces it densely, so the top forces it. This works for each m, giving equality of the extension truth set of φ(x) and the ground truth set of its top-forcing translation. Uniqueness is therefore preserved directly.

**Consequence:** The upper comparison holds at every stated level, and for full second-order naming. The same argument works over an arbitrary ground for one Cohen real.

**Confidence:** High. The arithmetic tests and syntax induction account for the two technical claims, and the homogeneity argument uses an explicit automorphism.

## Item 2: Theorem 1(3), constructibility guards (§1)

**Verdict:** FIX

**Where:** §1, the paragraph starting “Proof of 3”.

**Finding:** The guard idea works. The instruction about “two further set-quantifier alternations” is only a guide to the prenex shape. The objects being measured are liberal formulas, where number quantifiers and connectives may interleave with set quantifiers. Passing to prenex form is unnecessary for the size bound. The proof should specify which subtrees can be left unchanged and show closure locally.

**Fix:** On a formula tree, stop and copy any subtree already in liberal Σ¹₂ or Π¹₂. Otherwise translate its children recursively and guard every surviving ∃X by Constr(X) ∧ and every surviving ∀X by ¬Constr(X) ∨. At a copied subtree all free real parameters are in L, by the guards of the translated ancestors and the induction assumption on initially free parameters. Shoenfield applies at that subtree, including to number parameters. For the syntax proof simultaneously preserve Σ¹ᵢ and Π¹ᵢ: below level three the formula is copied, and at level i ≥ 3 each class contains both level-two guard formulas and has the required Boolean and number closure. Its own set-quantifier introduction is preserved, and inherited opposite-class subtrees use the lower-level induction. This adds at most a fixed number of nodes per guarded quantifier. For full ℒ₂ one can alternatively guard all set quantifiers and use ordinary relativization, without a class-preservation requirement.

**Consequence:** The lower comparison remains valid at every stated level, for L[c] and for any larger universe containing the same inner L. Full second-order naming also has the stated linear lower comparison. Exact equality at higher levels does not follow.

**Confidence:** High, by structural induction and the real-parameter version of Shoenfield.

## Item 3: Low-level equality and truth of L (§1)

**Verdict:** HOLDS

**Where:** §1, “Proof of 1” and “A related fact”.

**Finding:** Mostowski and Shoenfield apply to φ(m) for every standard natural m. Therefore each eligible low-level formula has exactly the same extension on the natural numbers on both sides, including the same possible unique value. For the truth remark, L internally has the set structure (ω, P(ω)) and its ordinary set-coded satisfaction relation, so its second-order truth set belongs to L. If an ℒ₂ formula ψ(x), with no real parameters, defined that set in L[c], the construction in item 1 would define it in the same structure in L. Arithmetic syntax coding and diagonalization give a sentence equivalent in that structure to the negation of the putative truth definition applied to its own code. This is a contradiction. Natural number parameters, if allowed, can be inlined as numerals.

**Consequence:** The two lower record levels agree exactly, and no parameter-free Cohen-extension oracle for Th²(L) arises by naming the truth set itself.

**Confidence:** High. The comparison only uses truth on standard natural numbers and the diagonal uses a fixed formula.

## Item 4: Zero sharp out-names L (§2)

**Verdict:** HOLDS (4a, 4c) / FIX (4b)

**Where:** §2, “Background”, “Proof. ‘The ℒ₂ formula ψ names m in L’”, and “The general pattern”.

**Finding (4a):** Item 8 in Friedman's introduction explicitly states the zero-sharp singleton fact, under his definition of a parameter-free Π¹₂ singleton. His preceding item 7 supplies the formulation with no ordinal parameters. The zero-sharp coding of the indiscernible theory gives the truth of sentences in L by restricting to sentences without indiscernible constants. Any fixed recursive recoding between conventions can be absorbed in the arithmetic predicate below.

**Finding (4b):** Recursively translate the assertion that a coded ℒ₂ formula ψ uniquely defines m in the set structure of L into a first-order set-theoretic sentence evaluated in L. Its truth is one query to zero sharp after that code conversion. This makes the maximum predicate A(Y,x,u) arithmetic. Count formula size after normalizing variables, including the fixed sole free number variable, so only finitely many relevant syntax trees remain for each u. The default and maximum are then well defined. The displayed χₙ substitutes bin(n) into A where the budget variable may occur more than once. A fixed number of occurrences gives logarithmic cost, but does not by itself give the coefficient 6.

**Fix (4b):** Use `∃u (u = bin(n) ∧ ∃Y (Sharp(Y) ∧ A(Y,x,u)))`. The term occurs once and the rest is fixed. The outer number quantifier preserves liberal Σ¹₃. This names exactly N_{Z₂}^L(n)+1, including the default case, with the advertised C + 6·log₂(n+2) cost after rounding into C.

**Finding (4c):** For a transitive M ⊆ W, fix a Turing index in W for the reduction from the singleton oracle to Th²(M). The accepting computation of this fixed index is expressible arithmetically in the oracle, and the truth code for “ψ names m” is recursive in (ψ,m). The preceding formula construction works with these replacements and one leading set existential above Π¹ⱼ. The constant can depend on the defining formula and the reduction. The proof requires only that the oracle reduction and its singleton definition hold in the universe in which the names are evaluated.

**Consequence:** The strict comparison against full L naming holds with the displayed budget after the one-insertion edit. The same oracle mechanism proves the general pattern.

**Confidence:** High. The singleton fact is directly cited and the remaining steps use arithmetic coding and a finite maximum.

## Item 5: Jensen quotation and the earlier special case (§2c–d)

**Verdict:** FIX

**Where:** §2c, “Superseded in scope”, and §2d, “Its theorem” and “It contains §2c’s Proposition 8”.

**Finding:** The display in §2d matches the merged clean theorem, including strictness, level k+1, and the logarithmic budget. The clean theorem's C_k is independent of the generic, and the eventual threshold is allowed to depend on it. The account of the countable-antichain diagonal bound and constructible selection matches the clean note's proof outline. For a fixed generic and all sufficiently large n, the eₙ name with budget b(n)=C′+6·log₂(n+2) implies eₙ(a) ≤ N₃^{L[a]}(b(n)). PR #50 bounds that by N₄^L(C₃+6·log₂(b(n)+2)), which is ≤ N_{Z₂}^L(n) for large n. This rules out the first case of Corollary 6. Proposition 8 additionally provided a specific tree-indexed, all-input bound under (J1) and (J2), at level j+1 where j is the separate complexity of the stage-list definition. That estimate is not supplied by the clean theorem, and its level j+1 need not equal the clean theorem's level 4 for extraction at extension level 3.

**Fix:** Replace “with the same one-level loss” in §2c and “It contains §2c’s Proposition 8” in §2d with wording such as “The general bound supersedes the eventual no-out-naming conclusion for the eₙ example without assuming (J1) or (J2). Proposition 8 retains its separate explicit all-input, tree-indexed estimate under those hypotheses.” Update the “draft” reference to merged PR #50 and state the dependence of C_k and the cutoff explicitly if desired.

**Consequence:** Theorems 1 and 2 and the statement quoted from PR #50 are unchanged. The comparison at the same level remains open.

**Confidence:** High for the comparison of the two statements and the stated eₙ consequence. No new audit of the proof of PR #50 or of (J1) and (J2) was performed.

## Outside the brief

**Verdict:** FIX

**Where:** §0, “Both comparisons are between universes where CH holds.”

**Finding:** The named examples L, L[c], and L[0#] have CH, as the table indicates by qualifying the zero-sharp row. Theorem 2 itself assumes only that 0# exists in W. For example, forcing sufficiently many Cohen reals over L[0#] keeps 0# and makes ¬CH, and the theorem still applies.

**Fix:** Say “Both displayed comparisons can be realized with CH on both sides, using L[0#] for the sharp example.” In the preceding bullet, “with only logarithmically more symbols” can be changed to “with a logarithmic description budget,” since the budget on the sharp side is logarithmic in the original budget.

**Consequence:** The CH comparison is an example illustrating the theorem. The theorem has no CH hypothesis.

**Confidence:** High, by the scope of Theorem 2 and the persistence of the sharp under set forcing.
