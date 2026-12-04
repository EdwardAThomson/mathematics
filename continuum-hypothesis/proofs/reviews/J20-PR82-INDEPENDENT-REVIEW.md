# Independent review of the J20 follow-up in PR #82

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Review date: 2026-11-30. This is a scoped paper review of the two arguments in the merged follow-up.

- Frozen target: J20-JENSEN-DENSITY-FOLLOWUP.md, at merge commit `449a42d01eddc6c1685e6268a3d6127be4a37e59`, blob `fcb2ecfd293cfe9513e0e697ad4ec04b26df2094`. The blob at the report's branch base `1578644c761ab73e9d167647c5ccc3ed372f3c5e` agrees.
- Repository inputs: the Jensen notes, §§20.4 and 22.5, for the syntax, selector, and forcing test, and the original J20 report for scope. The selector construction is an input to this review.
- External source: Kanovei–Lyubetsky, [arXiv:1408.3901v2](https://arxiv.org/abs/1408.3901v2), consulted in the [full-text v2 mirror](https://www.academia.edu/77532130/A_countable_definable_set_containing_no_definable_elements) for §2, Lemmas 4.2–4.5, Definition 6.1, Proposition 6.2, Lemmas 6.3–6.4, Corollary 6.5, Lemma 7.1, Corollary 7.2 and the statement of Lemma 7.4. The assertions below concern the single coordinate of Definition 6.1. The product appears only when applying or specializing a source result.

## Verdicts

| Item and target lines | Verdict | Finding |
|---|---|---|
| Definable tree and naming formula, 24–45 | HOLDS | One fixed tree identifier and the unique generic give at most one output per extension, with a lightface Σ¹₃ formula. |
| Restrictions, padding, and exclusion from Q, 47–64 | HOLDS | For each padded input, every natural value is forced by some finite restriction of the same tree. |
| Ground antichain and stage reflection, 75–83 | HOLDS | Close a countable sequence of stages under the compatibility witnesses. The resulting stage contains the antichain and already sees it predense. |
| Finite cover and common numerical bounds, 85–94 | HOLDS | Every extension of the stage tree has a restriction contained in a member of its finite cover. Monotonicity and finite maxima give one pair of bounds for the stage tree. |
| Converse and late-stage test, 96–114 | HOLDS | A whole predense stage in Q suffices for density. Failure of density is equivalent to bad trees at unboundedly many stages. |

No required proof correction was found. The explanations below spell out the dependencies behind reflection, cover, and uniqueness.

## Obstruction for an identifiable tree

Use the same real coding of finite binary nodes and trees in the identifier and in the branch test. Once a fixed parameter-free Σ¹₃ formula picks the ground tree in every single-real extension, conjoin it with the fixed Π¹₂ genericity formula and the arithmetic branch and split-direction tests. Add existential real quantifiers for the tree and branch. A Σ¹₃ prenex form is obtained by absorbing the Π¹₂ conjunct in the last two blocks. The first right turn, if present, has a unique natural index.

Corollary 7.2 supplies the projective genericity predicate. The uniqueness needed here is the single-real assertion. It also follows from Lemma 7.4 applied after extending a one-coordinate generic filter by the remaining product coordinates. A second ground-J generic real already present in the first extension would persist in the product extension and have to be a product coordinate. Each tail-coordinate real is new over the first extension by the product factorization and the splitting density of the tree forcing. Hence the only candidate already there is the first coordinate.

For each natural m, choose the finite node immediately after the split pattern of m left turns followed by one right turn. Perfectness supplies that node and restriction closure supplies a condition. Its branch has the prescribed output m, so the selector preserves m on the singleton formula section. Stage zero trees have arithmetic identifiers from their individual finite clopen presentations. Pad the arithmetic matrix in a fixed Σ¹₃ prenex presentation with syntactically distinct tautological conjunctions. The fixed §20.4 code distinguishes the original syntax even after bound-variable normalization. Thus these inputs are unbounded, and at each one the very same formula permits every natural value across extensions below the given tree. For any proposed d,b, choose a padded e at least b and then force m equal to M_d(e), which is a ground integer. This violates the strict bound and excludes that particular condition from Q.

This argument operates at the chosen tree. After a finite restriction selects one split pattern, the formula above has that single value for every padded code in that cone. The argument does not make the failure sets of §22.5 dense below the original tree and does not place bad trees unboundedly late.

## Stage criterion

**Reflection.** If Q is dense, choose a maximal antichain A in Q in L. Density makes A maximal in J. Corollary 6.5 supplies the ccc for J by the one-coordinate embedding in the finite-support product. Thus A is hereditarily countable in L, so it belongs to some L_ν with ν below ω₁ in L. Fix an initial stage above ν and above the entry stages of all members of A. To spell out the compatibility reflection in lines 77–80, for each tree in that stage's old forcing, select a common extension in J with some member of A. The old forcing is countable, so a single later countable stage contains all those extensions. Recur for ω steps with strictly increasing stages and let μ be their supremum. Each tree in P_μ occurred before one of those steps and has its compatibility witness in P_μ. Thus A is predense in P_μ. This is an explicit alternative to invoking the source's elementary reflection. The entry stages of A alone would not justify predensity.

**Persistence and finite cover.** For every λ at least μ, A belongs to M_λ because M_λ is an L-level of height above λ. The one-coordinate preservation step follows from Lemma 4.5 by applying it to the product conditions whose designated coordinate belongs to A. Predensity of that family is equivalent to predensity of A in the one-coordinate forcing by projection and by filling the other coordinates. At limits, each condition appeared at an earlier stage and retains its old compatibility witness. With A predense at each such P_λ, Lemma 4.4 gives, for each u in U_λ, a finite subfamily A_u of A whose tree union contains u.

For clarity, the finite tree cover implies that the conditions below u lying below some member of A_u are dense below u. Start with any r below u and inspect the finitely many covering trees in turn. If a covering tree contains the current restriction, the desired refinement has been found. Otherwise take a node of the current tree outside that covering tree and restrict to it, preserving all previous exclusions. If the process excluded every tree, a branch through the final perfect restriction would leave the whole finite union, contrary to the tree inclusion. This establishes the needed forcing inference directly, with the same conclusion as the generic-branch argument in the target. For each member of A_u take its Q witnesses and take the maximum d and maximum b over this finite set. Every condition in the dense family forces the bound for that pair by monotonicity in d, so u forces it. This proves eventual whole-stage containment.

**Converse.** The source's Lemma 6.3 gives predensity of every U_λ in J, including stage zero which contains the top tree. If U_λ is contained in Q, any condition has a common refinement with a member of U_λ. Downward closure puts that refinement in Q. Eventual whole-stage containment trivially yields one such stage. Consequently arbitrarily late bad trees suffice to refute density, whereas the stage-zero examples alone do not.

## Status

Density of Q and the same-level naming comparison remain open. The audited note supplies a criterion and a local obstruction, and neither a whole good stage nor an unbounded family of bad stages is identified.
