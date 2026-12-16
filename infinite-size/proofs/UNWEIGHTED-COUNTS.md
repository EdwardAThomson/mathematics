# Count invariance still allows maximal multiplicity

Use the notation and U of [Unweighted sampling](UNWEIGHTED.md). This proof needs only that U concentrates on the powers of four and every large set has unbounded occupancy of the Bᵢ. Those two properties alone are available in ZFC by extending the dual of the bounded-occupancy ideal on those cuts. The additional CH thinning is what gives the two-diagram S upper bound.

## 1. Replacing multiplicities by distinct points

[proved] **Transfer lemma.** Suppose a fine ultrafilter count uses finite nonnegative integer weights w(x), of finite support and positive total. Require each fixed x to have weight exactly one almost everywhere. There is a fine ultrafilter count on ordinary finite subsets with the same comparison diagram and the same normalised standard-part law. More precisely, all pairs of counts can be compared in a common extension in which the two constructions agree on each standard set.

Proof. Use pairs (w,F), with F an ordinary nonempty finite set. Pull back every large set of weights. For each E require

    |F∩E| = Σ_{x∈E} w(x).

Include the whole space among the tests so that totals agree. For a finite list form its nonempty Boolean cells, including the outside cell if present. On all finite cells simultaneously require unit weights pointwise, possible by fineness. Fill those cells entirely. In each infinite cell take as many distinct points as its finite total weight. This meets the list and shows finite intersection. Extend to an ultrafilter on pairs and project onto F. Singleton tests give fineness. Pullback to the common ultrapower identifies every standard count, proving the assertion. ∎

[proved] If the weighted counts are invariant, then the resulting subset counts satisfy C. The construction gives no simultaneous constraint πF=F.


## 2. Independent probes for the block example

[proved] For 0<t<1/4 prescribe at the j-th cut n in Bᵢ

    dₜ(n) = floor(2^{t(i²−j)}).

These heights are at most √n since n=4^{i(i−1)/2+j} and (i²−j)/4 ≤ i(i−1)/2+j. Between successive special cuts the gap exceeds the larger possible height. Interpolate by unit steps from zero, assigning rises and falls to opposite sets Aₜ,Bₜ. Only the values at special cuts will matter.

Fix a finite list of distinct exponents and write d for their vector. For every large D of special cuts, beyond any bound K, every nontrivial real combination u·d has a strict rise and a strict fall on D. Indeed as a function of the integer argument l=i²−j, the combination of floor(2^{tl}) is eventually strictly monotone in the direction of its largest exponent with nonzero coefficient. Divide its consecutive difference by the corresponding exponential. The leading term tends to that coefficient times (2^t−1), while lower terms and rounding errors vanish. The argument l strictly decreases within each block and strictly increases between blocks. Arbitrarily late D-blocks have at least two cuts, and D meets infinitely many blocks. This proves both signs.

## 3. Finite correction and calibration

[proved] Prescribe either strict direction independently for every t. For a finite list of probes, symmetries and required unit points, take K above those points and D the common preserved special cuts. The increments v=d(b)−d(a), K<a<b in D, positively span the finite coordinate space. Indeed the open hemispheres where u·v>0 cover its unit sphere by §2. The monotonicity threshold in §2 may depend on u. No uniform threshold is needed because each u has a rise and a fall beyond K, and compactness selects just finitely many increments for the cover. The convex hull of its vectors has zero in its interior by finite-dimensional separation. Thus any target z is a nonnegative combination of this fixed finite list with coefficient sum bounded by C‖z‖₁, by combining fixed representations of the signed basis vectors.

Let s be the tested sign vector with entries ±1. Choose L exceeding the sum of the maximum absolute coordinates of the selected vectors. Give a long prefix Pₙ ending in D unit weights, then add the floor of each coefficient representing Ls−d(n) on the corresponding interval (a,b]. All these sets are preserved by the listed permutations. The intervals avoid the required points, and overlap is allowed at this stage. Rounding changes each coordinate by less than L so the resulting signs are correct. For an empty probe list just use the prefix.

For this finite test, interval lengths and representation constants are fixed before choosing n. The added mass is O(1+√n), so its effect on any frequency tends uniformly to zero. Take n sufficiently large along D to meet any additional finite list of frequency tests for the prefix law p, using half the required tolerance for the prefix error. Finite intersection now yields a fine integer-weight lift with all signs, invariance and calibration. Apply §1.

There are continuum many exponents and 2^𝔠 sign choices. Each two distinct choices disagree on a comparison of ordinary subset counts. The upper bound counts binary relations on the powerset. This proves the claimed C multiplicity, even at the fixed law. ∎

[conditional] Consequently under CH the same group and law admit exactly two diagrams in S and 2^𝔠 in C. The decisive restriction here is requiring sample symmetry. For any diagram outside the two, every ordinary subset representation must fail that requirement for at least one symmetry.

[open] Transfer for general ordered-field counts raises additional integrality questions. The argument above depends on integer-valued finite approximants with eventual unit weights.
