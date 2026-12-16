# Obstructions and repairs

Scope each minimality claim to its stated background. Repairs exhibit consistency, without claiming a uniquely weakest repair. Use ZFC unless specified. These arguments are rediscoveries or synthesis pending priority checks.

## Proper copies

[proved] In a partially ordered target, A6 contradicts **any** invariance identifying A with a proper subset B. The strict comparison forbids equality. For each individual invariance this pair is minimal on a domain containing the indicated witness. The constant map preserves invariance, and A ↦ A ordered by inclusion preserves strictness. If a total scale is wanted, well-order the ground set and compare characteristic functions at their first disagreement (the earlier of two first disagreements proves transitivity).

[proved] Examples include the shift on ℕ starting at 0 (A9, computable bijection onto the image, C1), the same ray inside ℤ, ℚ or ℝ (ambient translation, permutation and isometry), and a coordinate ray in Euclidean space. In [0,1], use x ↦ x/2 for bijection onto image, or shift a doubly infinite list of distinct points by one and fix everything else for an ambient permutation acting on the positive half-list. In arbitrary infinite sets the latter construction needs a countable injection, available in ZFC. It does not establish a contradiction for interval isometries. Indeed identify reflection orbits by their smaller endpoint, well-order these representatives and compare orbit counts lexicographically along a well-order of those orbits. This preserves strict inclusion and every interval isometry (endpoints must be preserved as a pair and distances determine every other image).

[proved] On a bare set C4 alone survives alongside strict inclusion. Use the function F ↦ |A ∩ F| on finite samples modulo eventual equality by inclusion, with eventual weak order. The order is well defined and antisymmetric on classes by intersecting tails. A single extra point witnesses eventual strictness and including the finite support stabilises counts under a finite permutation. Under C9 for any ideal containing singletons, even strictness only for one added point is impossible by comparing ∅ with a singleton. Conversely the quotient modulo symmetric difference in that ideal supports strictness for inclusions with non-negligible difference, ordered by inclusion modulo the ideal (transitivity by finite union). These two conflicting requirements separately have witnesses as above.

## Mass budgets

[proved] On ℕ with nonnegative extended-real values and zero empty mass, equal positive singleton weight w, finite total and disjoint finite additivity form a minimal obstruction. The first n points require at least nw, exceeding any finite budget. Deleting the respective clauses admits zero, counting measure, or the indicator of nonemptiness. Replacing finite by countable additivity gives the same minimality by the same witnesses. Weakening countable to finite additivity alone therefore cannot help. Unequal weights 2^(-n-1) give strictness and a finite countably additive total.

[proved] More generally in an ordered abelian group with translation-invariant order, if singleton cost w is strictly positive, the partial sums nw cannot have a supremum s in the group. Then s−w would still bound every nw. Thus even non-Archimedean values cannot support this supremum version of countable additivity with a group-valued sum. For finite additivity, a positive singleton cost and nonnegative values imply A6 by splitting off a point. Conversely strictness implies positive singletons when empty mass is zero. Cancellation follows by adding the inverse. The finite-sample example above sits inside the corresponding group of integer functions modulo eventual equality.

## All subsets versus invariant length

[proved] On the circle ℝ/ℤ, require a real probability on the power set, invariant under rational rotations and countably additive. Choose one representative per coset of ℚ/ℤ. Its countably many translates partition the circle, so their common mass can sum neither to one if zero nor to one if positive. This uses a transversal. Equivalently, for ordinary length on ℝ use representatives in [0,1) and shifts by rationals in (−1,1). The disjoint translates cover [0,1) and lie in (−1,2), giving the same contradiction.

[proved] For the circle retain finite additivity as background. Dropping full domain admits the trivial algebra. Dropping invariance admits a point mass. Dropping countable additivity admits the ultralimit of uniform probabilities on the n!-th roots of unity along a free ultrafilter on positive integers. Every fixed rational rotation eventually permutes these grids. For clarity, bounded real sequences have such a limit by successively bisecting a closed bounding interval and retaining a half whose preimage belongs to the ultrafilter. Nested intervals shrink to a point, every neighbourhood has large preimage and uniqueness follows by disjoint neighbourhoods. Intersecting neighbourhood preimages proves preservation of sums. This repair only promises rational rotations. Here full domain means defined on all subsets, distinct from the technical descriptive-set-theoretic notion of universal measurability.

## How far can iterated probabilities disagree?

[proved] Let p be a nonnegative finitely additive real probability on all subsets of X. For E ⊆ X² define

    Δ(E) = ∫ p({y : (x,y) ∈ E}) dp(x) − ∫ p({x : (x,y) ∈ E}) dp(y).

Use bounded integration by uniform approximation with simple functions. Finite additivity makes the simple integral independent of the partition by common refinement. Its absolute value is bounded by mass times sup norm, so rounding down to multiples of 1/n gives a unique positive linear extension. This also gives linear dependence on the integrating measure.

[proved] **Universal self-Fubini** (Δ vanishes for every E) holds exactly when p is a countable sum of point masses with weights summing to one, allowing finite support. Write

    a(A) = Σ_{x ∈ A} p({x}),    q = p − a,    r = q(X).

Only countably many weights are positive, since at most n are at least 1/n. Each finite subsum on A is bounded by p(A), so q is positive and vanishes on points. In expanding the two orders of integration, any term with a in at least one variable commutes. This holds for finite sums of evaluations, and truncation error in either order is at most the omitted weight times the other total mass. Hence only q against itself contributes and |Δ| ≤ r².

If r > 0, take the least cardinal κ of a family of q-null sets with positive union Y. Singletons ensure existence in ZFC. Index by the initial ordinal κ and disjointify by removing earlier sets. Each initial segment through an index still has null union by minimality and infinitude of κ. On Y² put (x,y) in E if the index of x is strictly below that of y, leaving the rest empty. Each row in Y has q-mass q(Y), each column has zero, giving Δ = q(Y)² > 0. This proves the equivalence. On countably infinite X take Y = X and the ordinary enumeration, so the largest absolute discrepancy is **exactly r²**. For arbitrary X the proof does not require Y to have full mass.

[proved] On ℕ this gives equivalence to B4 by decomposing sets into points. For a diffuse extension of density, x < y gives iterates 1 and 0. Rectangle independence alone survives for every p since either iterated formula defines a finitely additive joint probability taking p(A)p(B) on A × B. Averaging the two makes it symmetric, giving 1/2 on that triangle in the diffuse case. Restricting to finite unions of rectangles restores agreement by refining both coordinates into finite partitions. This separates three forms of D8–D9. For comparison see the infinite-game example in [M. Stinchcombe, *Nash equilibrium and generalized integration for infinite normal form games*, Games and Economic Behavior 50 (2005), 332–365](https://doi.org/10.1016/j.geb.2004.09.007). [open] Priority of the precise general formulation is unchecked.

[conditional] **Assume a measurable cardinal κ.** On X=ω ⊔ κ let p=(q₁+q₂)/2 with q₁ a point-null finitely additive probability on ω (e.g. a free ultrafilter law) and q₂ the 0–1 law of a nonprincipal κ-complete ultrafilter on κ. Both vanish on points, so r=1. For a relation on ω×κ, intersect the countably many q₂-large choices of each row or its complement. On this large intersection the column is the fixed set of indices of large rows. Both iterated values therefore equal the q₁-mass of that set. Transposition handles the other mixed block. Only the diagonal blocks contribute to Δ, each with coefficient 1/4 and absolute discrepancy at most one. Taking the strict well-order on each diagonal block and no mixed pairs attains 1/2 since every initial segment is null by finite or κ-completeness respectively. Thus sup |Δ|=1/2 < r².

[open] Determine the exact supremum for a general law on an uncountable set. [lit] Related work on conditional probabilities and partitions includes M. J. Schervish, T. Seidenfeld and J. B. Kadane, *The extent of non-conglomerability of finitely additive probabilities*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 66 (1984), 205–226, and [*Nonconglomerability for countably additive measures that are not κ-additive*](https://www.cambridge.org/core/journals/review-of-symbolic-logic/article/abs/nonconglomerability-for-countably-additive-measures-that-are-not-iadditive/FD995305EA336D359B991E003266EBD4), Review of Symbolic Logic (2017). The latter imposes structural hypotheses and excludes weakly inaccessible κ. Neither result is used to calculate the two iterated integrals here.

## A complete bounded classification

[proved] Fix finitely additive real probabilities on the power set of ℕ. Ask only for positive requirements in this menu.

| Group | Individual requirements |
|---|---|
| I | A6, B4, universal self-Fubini, B10 (continuity from below and from above) |
| II | C1 shift, C4, exact D1, invariance under finite changes, invariance under density-zero changes, zero singleton masses |

[proved] The maximal compatible submenus are exactly I and II. Every cross pair is minimally inconsistent. Indeed B10 implies B4 by partial unions, and B4 implies B10 by disjoint increments and complements. The preceding theorem handles Fubini. Each of these three forces a positive singleton, and A6 requires every singleton positive. Every item of II forces every singleton null. For C1 or C4 all singleton masses are equal so the budget argument applies. For the other clauses use the empty set or singleton density. Group I is witnessed by the geometric distribution above. Group II is witnessed by a free ultralimit of prefix frequencies. A shift changes them by at most 1/n, and a density-zero symmetric difference changes them by o(1). Ordinary limits persist because every cofinite set belongs to the ultrafilter. This exhausts the menu by containment. Adding B2 or A9 would give individual impossibilities against the fixed background (for A9 the whole and both parity classes are equinumerous).

[proved] Counterexample to strengthening this dichotomy to a classification of **all probabilities** by those two maximal profiles. Mix a point mass with the diffuse prefix example in equal proportions. It has a positive singleton and many null singletons, with r = 1/2. Hence it satisfies no individual item in either group and its maximal discrepancy is 1/4.
