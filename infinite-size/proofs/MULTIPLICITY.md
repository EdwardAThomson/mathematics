# A multiplicity dichotomy at fixed prefix probability

## 1. Statement

Use ZFC. Fix a free ultrafilter U on positive integers. Write “large” for membership in U. Put Pₙ={1,…,n} and G(U)={π∈Sym(ℕ) : π[Pₙ]=Pₙ for a large set of n}. A finite list of these permutations preserves a common large set of cuts by intersection. Use ℕ starting at 1 throughout, with cut 0 for the empty prefix.

An elementary numerosity ν takes all subsets to nonnegative elements of an ordered field, adds on disjoint pairs, and gives every singleton value 1. Require ν(πA)=ν(A) for all π∈G(U). Its diagram consists of all comparisons ν(A)≤ν(B). The field may vary. Write M(U) for the number of such diagrams, and Mₚ(U) for the number admitting a representative with

    st(ν(E)/ν(ℕ)) = p(E) = lim_U |E∩Pₙ|/n     for every E⊆ℕ.

Here p is fixed by U. Compactness gives the real limit and ordinary convergent frequencies give their usual values. The prefix ultrapower count itself meets the requirements, including invariance.

[proved] **Candidate theorem.** With 𝔠 the continuum,

| U | Mₚ(U) | M(U) |
|---|---:|---:|
| quasi-selective | 1 | 1 |
| otherwise | 2^𝔠 | 2^𝔠 |

In the second row there are 𝔠 fixed pairs of sets, depending on U, whose strict comparisons can be independently prescribed. The result concerns elementary numerosities. The finite approximations below allow multiplicities. We make no dichotomy claim for constructions limited to uniform subsets, for other maximal groups, or for other prescribed laws.

[lit] Blass, Di Nasso and Forti (BDF), [Quasi-selective ultrafilters and asymptotic numerosities](https://arxiv.org/pdf/1011.2089), Definition 1.1 and Proposition 1.3 (1)⇔(3), characterise quasi-selectivity by every nonnegative integer function with steps of absolute value at most one being nondecreasing on some large set. See also their Corollary 5.3 proof and Theorem 5.6 for the matching method. We give the argument for the entire second row below.

[proved] A walk is integer-valued, starts at zero and takes steps −1,0,1. Every walk is a prefix count difference d(n)=|A∩Pₙ|−|B∩Pₙ| by assigning rises to A and falls to B. For quasi-selective U fix a large set of constant sign of d and intersect with a large set where |d| is nondecreasing. This applies BDF Proposition 1.3(3) to |d|, which has minimal steps. After swapping A,B if needed, each successive block ending at these cuts, starting from 0, has at least as many A-points as B-points. Only A∖B and B∖A contribute to the count difference. Fix A∩B pointwise and match B∖A into A∖B in each block. This matching extends to a permutation preserving the cuts and sending B into A, onto A in the tie case and properly inside otherwise. This forces the prefix verdict for every invariant ν. It remains to produce the lower bound in the second row since there are at most 2^𝔠 relations on the powerset.

## 2. A sufficient condition using finite intervals

[proved] Suppose we have walks dᵢ=o(n) indexed by a set I of cardinality 𝔠. Require that

> (Oscillation) On every large set of cuts, every nonzero finite real linear combination (coefficients not all zero, indices distinct) has both a strict rise and a strict fall between ordered cuts, arbitrarily late.

Then for **any** prescribed real numbers yᵢ there is an invariant elementary numerosity calibrated to p, in a field containing ℝ, with ν(Aᵢ)−ν(Bᵢ)=yᵢ for all the associated pairs.

**Finite cone.** Fix m tested walks as a vector d, a common large set D of preserved cuts for finitely many permutations, and a bound K on all points currently required to have unit weight. Use vectors d(b)−d(a) for a,b∈D and K<a<b. For each unit vector u apply oscillation to u·d on D intersected with the tail beyond K. A strict rise gives positive scalar product with one such increment. This is the only use of oscillation, since a fall for u is a rise for −u. The corresponding open hemispheres cover the unit sphere, so finitely many suffice. Their increment vectors v₁,…,vₗ positively span ℝ^m. Indeed if zero were outside or on the boundary of their convex hull, separation would give a unit direction with all products nonpositive. Fix nonnegative representations of each ±coordinate vector. Thus any z is a nonnegative combination with coefficient sum at most C‖z‖₁ for a constant C depending only on this finite choice.

**Weighted samples.** Fix these intervals first. Take a later prefix Pₙ with n∈D and give it unit weights. Add weight λⱼ≥0 to every point of interval (aⱼ,bⱼ], with Σλⱼvⱼ=y−d(n) from the preceding representations. Overlap is allowed, including with the prefix. This makes all tested differences exact. Every interval is preserved setwise by every listed permutation as the difference of two preserved prefixes. The weight function is therefore invariant under that list. Points up to K keep weight one. For no tested walks take just the prefix.

**Calibration.** With the intervals fixed the total extra mass L is bounded by the maximum interval length times C‖y−d(n)‖₁, hence is o(n). This estimate is for a fixed finite problem only. The normalised weight of any set differs from its prefix frequency by at most L/(n+L), by viewing it as a mixture. Choose n arbitrarily far along D where finitely many tested prefix frequencies approximate p within half the required tolerance. Those cuts form a large set. Increasing the lower bound ensures the extra mass error fits the other half. No assumption on frequencies inside the correcting intervals is needed.

**One lift.** On the set of nonzero finitely supported nonnegative real weight functions impose each point weight, each symmetry, each prescribed difference and each frequency test with positive rational tolerance separately. The construction proves finite intersection. Extend to an ultrafilter and take the class of each set's weighted sum in the ordered ultrapower of ℝ. Addition and positivity are pointwise. Each individual point has weight one in the ultrapower, even though the exceptional weighted positions vary. The other requirements pass by construction. In particular signs ±1 yield the desired diagram lower bound. ∎

[proved] For signs alone one may even use integer weights. In each finite test aim first at a large common multiple of the requested signs and round each interval weight down. Each coordinate error is bounded by the sum of absolute coordinate increments over the fixed intervals. Choose the multiple above that bound before taking n large. The extra mass can only decrease. This observation does not turn repeated points into distinct points of ℕ.

## 3. P-points which are not quasi-selective

[proved] Use the P-point property that a countable family of large sets has a large pseudointersection (contained modulo finite in each). By BDF take a nonnegative minimal-step function w nondecreasing on no large set. We may start at zero by subtracting its initial value and truncating below at zero. Indeed each bounded initial range has small preimage, else a constant fibre is large, so this change preserves failure of monotonicity on large sets.

For every positive m take the large residue class of w modulo m. Also take the large sets {n : w(n)>m}. A single large pseudointersection D has w tending to infinity along D. The distinct positive values of w on D, enumerated as x₁<x₂<… with x₀=0 adjoined, have successive gaps gⱼ tending to infinity. For each m all sufficiently high values belong to the same residue modulo m, since there are only finitely many exceptional indices in D.

For 0<t<1 let φₜ(0)=0. Assign φₜ an increase of floor(gⱼ^t) across [xⱼ₋₁,xⱼ], using that many unit rises and otherwise flat steps. This is sublinear. At endpoints the ratios are weighted averages of floor(gⱼ^t)/gⱼ tending to zero. To ensure sublinearity also inside very long gaps, place the rises **last**, so the ratio there never exceeds the larger endpoint ratio. Hence dₜ=φₜ∘w is a walk and o(n) since w(n)≤n.

For any finite real combination the change of the combined φ across a gap eventually has the strict sign of the coefficient at the largest exponent, by division by that power of gⱼ. Thus on high selected levels it is strictly monotone in one direction. On the intersection of D with any large set, w has arbitrarily late drops by its defining failure, and arbitrarily late rises since it tends to infinity there. Both survive composition, possibly reversed. This proves oscillation. ∎

## 4. Non-P-points with a thin large set

Call a set thin if its successive gaps tend to infinity.

[proved] Failure of the P-point property gives a partition into small rows with no large set meeting each row finitely. Indeed take decreasing large sets with no large pseudointersection, starting at the whole set, and use successive differences and the residual intersection (small). A large set meeting each row finitely would be a pseudointersection. On any large set infinitely many rows recur infinitely often, since finitely many exceptional rows could be removed.

Take a thin large set C={c₁<c₂<…}, c₀=0. At cⱼ prescribe dₜ(cⱼ)=floor(kⱼ^t), 0<t<1, with kⱼ the minimum of the positive row number and the two neighbouring gaps cⱼ−cⱼ₋₁ and cⱼ₊₁−cⱼ. For the residual intersection row take kⱼ to be the smaller neighbouring gap, without a row-number bound. This one small row can be discarded when selecting recurrent rows. Interpolate by unit steps between consecutive prescribed values. Both endpoint heights fit the intervening gap. For sublinearity take monotone interpolation and place upward steps last, downward steps first. Endpoint heights are at most cⱼ^t, and the same ratio bound as in §3 applies between positive endpoints.

On C intersected with any large set, each recurrent row k eventually has its untruncated height floor(k^t) on that row. A nontrivial combination of these powers cannot be constant on the unbounded recurrent row indices, by the largest exponent. Visit two rows with different values in either order arbitrarily late. This proves oscillation. ∎

## 5. No thin large set

[proved] Every P-point contains a thin large set by taking a large pseudointersection of its chosen residue classes modulo each positive integer. Thus this case consists of non-P-points and uses no separate failure of quasi-selectivity. Partition the positive cuts into cycles j=1,2,… of lengths 2j. At position r=1,…,2j of cycle j put h=min(r,2j−r). U chooses one of the two sets of halves r≤j or r>j. On **all** cuts define w=j−h if the first halves were chosen, and w=h otherwise, with w(0)=0. Both are walks, including the boundary where j changes. On each chosen half w decreases by one per step. On their union H, w tends to infinity along U in the sense that {w>M} is large for every M. Indeed each fixed level on H occurs at most once per cycle and the intervening unused halves grow, so it is thin. Finite unions of these levels are U-small.

Choose 𝔠 real numbers α in (0,1) linearly independent over ℚ (recursively avoid the rational span of the earlier choices, of cardinality below 𝔠). Set d_α=floor(αw). These are walks and O(√n).

For any large D⊆H there are arbitrarily large integers g such that pairs a,a+g in D occur arbitrarily late within one chosen half. For any lower bound m intersect D with the large cut residue modulo m. This intersection cannot be thin, so some fixed bounded positive successive gap occurs infinitely often, necessarily a multiple of m. For this fixed gap late pairs cannot bridge the growing unused halves.

Consider F=Σcᵢd_αᵢ with nonzero coefficient vector c. Put s=Σcᵢαᵢ. If s≠0, F=sw+O(1) grows without bound in the sign direction along U. It has arbitrarily late changes of that sign on D. The recurrent pairs just found give changes −gs+O(1) of the opposite sign for sufficiently large g.

If s=0, F is bounded. Suppose it is monotone in either direction on some large D⊆H, discarding a finite prefix if needed. Then F converges along the increasing enumeration of D. For each fixed recurrent gap g the integer increment vectors v=(d_αᵢ(a+g)−d_αᵢ(a))ᵢ have only finitely many possibilities. Their scalar products with c tend to zero along those pairs, so eventually equal zero. Choose one such v for each of an unbounded sequence of g. Then v/g tends to −(αᵢ)ᵢ. Yet all v lie in the real span of the integer vectors orthogonal to c. This is a closed proper rational subspace, since a finite basis of those integer vectors has rank less than the number of coordinates. Gaussian elimination gives a nonzero rational normal. The limit would contradict rational independence. Thus no such monotone restriction exists, proving oscillation also in the cancellation case. ∎

Together §§3–5 exhaust the non-quasi-selective case. The finite cone lemma supplies the same prefix law in every diagram constructed, completing §1.
