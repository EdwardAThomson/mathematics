# How many exact orders survive a fixed prefix symmetry?

**Working paper.** AI review does not establish priority or constitute human certification.

## Abstract

Fix a free ultrafilter U on the positive integers. Require permutations preserving almost every prefix in the sense of U to preserve the sizes of all sets. How much does that requirement determine? For additive sizes with unit singletons, the answer in ZFC is one comparison diagram if U is quasi-selective and the maximum possible number otherwise. The answer persists when the normalised real value of every set is fixed to its U-limit of prefix frequencies. A different question arises when finite samples must themselves respect the permutations. Under CH we construct a single U for which exactly two diagrams admit such samples, although ordinary finite subsets with invariant counts realise the maximum. One parity test separates the two.

## Introduction

A permutation can preserve the count of each set in an ultralimit even when it moves the sample. The distinction is the order in which the exceptional samples are discarded. We first ask how far the group determines the comparisons themselves, then ask what it costs to require a representation by invariant samples.

Throughout, X is the set of positive integers, Pₙ its first n points and P₀ empty. A large set of cuts belongs to U. Write 𝔠 for the cardinality of the continuum. An elementary numerosity is a finitely additive function into the nonnegative cone of an ordered field with singleton values one. It strictly increases under proper inclusion. A diagram is its weak order on the powerset, so it remembers ties but forgets the field. For a finite element of any ordered field, standard part means the real number determined by its rational cut.

**Background.** A locally finite action has finite orbits under every finitely generated subgroup. Scarparo [1, Thm. 2.3] identifies this with absence of finite-piece compression. An invariant elementary numerosity rules out compression by addition and strict increase. Conversely, the uniform finite closed samples in Pruss [2, Thm. 2] give equal positive singleton weights on the whole space. Rescaling gives unit weights. Together these implications show that an action is locally finite exactly when it admits an invariant elementary numerosity. We use the criterion only for this equivalence. Part I proves maximality directly by exhibiting an infinite orbit under two generators whenever a permutation outside G(U) is adjoined.

Blass, Di Nasso and Forti [3] supply the truncation symmetries and the essential matching argument for quasi-selectivity. We work on unary sets and impose no axiom requiring a smaller value to be realised by a subset of a given larger set. For the broader elementary measure framework see [4]. These comparisons do not establish priority for the tests below. See also the [literature notes](LITERATURE.md).

Part I identifies a maximal action. Part II counts all invariant diagrams. Parts III and IV use the same special U to compare two requirements on ordinary finite samples. Section numbers restart in each part. Proof labels describe the written arguments and carry no independent certification.

## Part I · Maximality among locally finite actions

Let Pₙ={1,…,n}. A permutation preserves cut n if it maps Pₙ onto itself. Define G(U) by requiring the preserved cuts to belong to U. A set in U is called large.

[proved] This is a group by intersections and inversion. Each finite list preserves a common large set D of cuts, so its orbits lie inside the successive finite blocks ending at D, starting from cut zero. Conversely every permutation acting within those blocks belongs to G(U). The action is therefore locally finite. Prefix counts modulo U give one invariant numerosity.

[proved] **Maximality for every free U.** Take π outside G(U). Its broken cuts B form a large set. They are exactly the union of the integer intervals [i,π(i)) for π(i)>i, since failure to preserve a finite prefix sends some member outside. Each cut lies in only finitely many intervals as i is bounded by the cut.

Enumerate the intervals by left endpoint. Delete an interval when the others still present cover it. Every cut remains covered in the limit by point-finiteness. Each retained interval has a private cut since it was indispensable at its turn. Thus no containment occurs and right endpoints strictly increase. Three intervals cannot share a cut, since the two extremes would cover the middle one. Consequently alternate intervals form two disjoint-within-colour families (an overlap two places apart would give a triple). One colour has large union D by ultrafilter choice.

Write the chosen intervals as [iₖ,jₖ) in order. They are infinitely many and jₖ≤iₖ₊₁. No cut of D separates the points jₖ and iₖ₊₁, since the intervening cuts are in [jₖ,iₖ₊₁). Swap each such pair, doing nothing at equality. These swaps are disjoint and their product h preserves every D-cut. Now hπ sends iₖ to iₖ₊₁. Adjoining π gives an infinite orbit under two generators, proving maximality. ∎

[proved] The group itself determines U. For a set E of cuts of one parity, swap n and n+1 for all n∈E. Its broken cuts are exactly E, so it lies outside the group iff E∈U. Split arbitrary tests by parity. Even every invariant diagram determines U. Realise the indicator of E as a prefix difference by placing each rise in A and each fall in B, starting at zero. On large cuts the difference is constantly zero or constantly one. Match inside consecutive blocks by a group permutation. In the latter case there is one extra point of A in the first block, in the former there is exact equality. Thus ν(A)>ν(B) iff E∈U. This also shows distinct U give distinct unanimous comparisons.

## Part II · The ZFC dichotomy

A free U is quasi-selective if each integer function with 0 ≤ f(n) ≤ n is nondecreasing on a large set. We use the minimal-step criterion of [3].

### 1. Statement

Use ZFC. Fix a free ultrafilter U on positive integers. Write “large” for membership in U. Put Pₙ={1,…,n} and G(U)={π∈Sym(ℕ) : π[Pₙ]=Pₙ for a large set of n}. A finite list of these permutations preserves a common large set of cuts by intersection. Use ℕ starting at 1 throughout, with cut 0 for the empty prefix.

An elementary numerosity ν takes all subsets to nonnegative elements of an ordered field, adds on disjoint pairs, and gives every singleton value 1. Require ν(πA)=ν(A) for all π∈G(U). Its diagram consists of all comparisons ν(A)≤ν(B). The field may vary. Write M(U) for the number of such diagrams, and Mₚ(U) for the number admitting a representative with

    st(ν(E)/ν(ℕ)) = p(E) = lim_U |E∩Pₙ|/n     for every E⊆ℕ.

Here p is fixed by U. Compactness gives the real limit and ordinary convergent frequencies give their usual values. The prefix ultrapower count itself meets the requirements, including invariance.

[proved] **Theorem A (ZFC).** With 𝔠 the continuum,

| U | Mₚ(U) | M(U) |
|---|---:|---:|
| quasi-selective | 1 | 1 |
| otherwise | 2^𝔠 | 2^𝔠 |

In the second row there are 𝔠 fixed pairs of sets, depending on U, whose strict comparisons can be independently prescribed. The result concerns elementary numerosities. The finite approximations below allow multiplicities. We make no dichotomy claim for constructions limited to uniform subsets, for other maximal groups, or for other prescribed laws.

[lit] Blass, Di Nasso and Forti (BDF), [Quasi-selective ultrafilters and asymptotic numerosities](https://arxiv.org/pdf/1011.2089), Definition 1.1 and Proposition 1.3 (1)⇔(3), characterise quasi-selectivity by every nonnegative integer function with steps of absolute value at most one being nondecreasing on some large set. See also their Corollary 5.3 proof and Theorem 5.6 for the matching method. We give the argument for the entire second row below.

[proved] A walk is integer-valued, starts at zero and takes steps −1,0,1. Every walk is a prefix count difference d(n)=|A∩Pₙ|−|B∩Pₙ| by assigning rises to A and falls to B. For quasi-selective U fix a large set of constant sign of d and intersect with a large set where |d| is nondecreasing. This applies BDF Proposition 1.3(3) to |d|, which has minimal steps. After swapping A,B if needed, each successive block ending at these cuts, starting from 0, has at least as many A-points as B-points. Only A∖B and B∖A contribute to the count difference. Fix A∩B pointwise and match B∖A into A∖B in each block. This matching extends to a permutation preserving the cuts and sending B into A, onto A in the tie case and properly inside otherwise. This forces the prefix verdict for every invariant ν. It remains to produce the lower bound in the second row since there are at most 2^𝔠 relations on the powerset.

### 2. A sufficient condition using finite intervals

[proved] Suppose we have walks dᵢ=o(n) indexed by a set I of cardinality 𝔠. Require that

> (Oscillation) On every large set of cuts, every nonzero finite real linear combination (coefficients not all zero, indices distinct) has both a strict rise and a strict fall between ordered cuts, arbitrarily late.

Then for **any** prescribed real numbers yᵢ there is an invariant elementary numerosity calibrated to p, in a field containing ℝ, with ν(Aᵢ)−ν(Bᵢ)=yᵢ for all the associated pairs.

**Finite cone.** Fix m tested walks as a vector d, a common large set D of preserved cuts for finitely many permutations, and a bound K on all points currently required to have unit weight. Use vectors d(b)−d(a) for a,b∈D and K<a<b. For each unit vector u apply oscillation to u·d on D intersected with the tail beyond K. A strict rise gives positive scalar product with one such increment. This is the only use of oscillation, since a fall for u is a rise for −u. The corresponding open hemispheres cover the unit sphere, so finitely many suffice. Their increment vectors v₁,…,vₗ positively span ℝ^m. Indeed if zero were outside or on the boundary of their convex hull, separation would give a unit direction with all products nonpositive. Fix nonnegative representations of each ±coordinate vector. Thus any z is a nonnegative combination with coefficient sum at most C‖z‖₁ for a constant C depending only on this finite choice.

**Weighted samples.** Fix these intervals first. Take a later prefix Pₙ with n∈D and give it unit weights. Add weight λⱼ≥0 to every point of interval (aⱼ,bⱼ], with Σλⱼvⱼ=y−d(n) from the preceding representations. Overlap is allowed, including with the prefix. This makes all tested differences exact. Every interval is preserved setwise by every listed permutation as the difference of two preserved prefixes. The weight function is therefore invariant under that list. Points up to K keep weight one. For no tested walks take just the prefix.

**Calibration.** With the intervals fixed the total extra mass L is bounded by the maximum interval length times C‖y−d(n)‖₁, hence is o(n). This estimate is for a fixed finite problem only. The normalised weight of any set differs from its prefix frequency by at most L/(n+L), by viewing it as a mixture. Choose n arbitrarily far along D where finitely many tested prefix frequencies approximate p within half the required tolerance. Those cuts form a large set. Increasing the lower bound ensures the extra mass error fits the other half. No assumption on frequencies inside the correcting intervals is needed.

**One lift.** On the set of nonzero finitely supported nonnegative real weight functions impose each point weight, each symmetry, each prescribed difference and each frequency test with positive rational tolerance separately. The construction proves finite intersection. Extend to an ultrafilter and take the class of each set's weighted sum in the ordered ultrapower of ℝ. Addition and positivity are pointwise. Each individual point has weight one in the ultrapower, even though the exceptional weighted positions vary. The other requirements pass by construction. In particular signs ±1 yield the desired diagram lower bound. ∎

[proved] For signs alone one may even use integer weights. In each finite test aim first at a large common multiple of the requested signs and round each interval weight down. Each coordinate error is bounded by the sum of absolute coordinate increments over the fixed intervals. Choose the multiple above that bound before taking n large. The extra mass can only decrease. This observation does not turn repeated points into distinct points of ℕ.

### 3. P-points which are not quasi-selective

[proved] Use the P-point property that a countable family of large sets has a large pseudointersection (contained modulo finite in each). By BDF take a nonnegative minimal-step function w nondecreasing on no large set. We may start at zero by subtracting its initial value and truncating below at zero. Indeed each bounded initial range has small preimage, else a constant fibre is large, so this change preserves failure of monotonicity on large sets.

For every positive m take the large residue class of w modulo m. Also take the large sets {n : w(n)>m}. A single large pseudointersection D has w tending to infinity along D. The distinct positive values of w on D, enumerated as x₁<x₂<… with x₀=0 adjoined, have successive gaps gⱼ tending to infinity. For each m all sufficiently high values belong to the same residue modulo m, since there are only finitely many exceptional indices in D.

For 0<t<1 let φₜ(0)=0. Assign φₜ an increase of floor(gⱼ^t) across [xⱼ₋₁,xⱼ], using that many unit rises and otherwise flat steps. This is sublinear. At endpoints the ratios are weighted averages of floor(gⱼ^t)/gⱼ tending to zero. To ensure sublinearity also inside very long gaps, place the rises **last**, so the ratio there never exceeds the larger endpoint ratio. Hence dₜ=φₜ∘w is a walk and o(n) since w(n)≤n.

For any finite real combination the change of the combined φ across a gap eventually has the strict sign of the coefficient at the largest exponent, by division by that power of gⱼ. Thus on high selected levels it is strictly monotone in one direction. On the intersection of D with any large set, w has arbitrarily late drops by its defining failure, and arbitrarily late rises since it tends to infinity there. Both survive composition, possibly reversed. This proves oscillation. ∎

### 4. Non-P-points with a thin large set

Call a set thin if its successive gaps tend to infinity.

[proved] Failure of the P-point property gives a partition into small rows with no large set meeting each row finitely. Indeed take decreasing large sets with no large pseudointersection, starting at the whole set, and use successive differences and the residual intersection (small). A large set meeting each row finitely would be a pseudointersection. On any large set infinitely many rows recur infinitely often, since finitely many exceptional rows could be removed.

Take a thin large set C={c₁<c₂<…}, c₀=0. At cⱼ prescribe dₜ(cⱼ)=floor(kⱼ^t), 0<t<1, with kⱼ the minimum of the positive row number and the two neighbouring gaps cⱼ−cⱼ₋₁ and cⱼ₊₁−cⱼ. For the residual intersection row take kⱼ to be the smaller neighbouring gap, without a row-number bound. This one small row can be discarded when selecting recurrent rows. Interpolate by unit steps between consecutive prescribed values. Both endpoint heights fit the intervening gap. For sublinearity take monotone interpolation and place upward steps last, downward steps first. Endpoint heights are at most cⱼ^t, and the same ratio bound as in §3 applies between positive endpoints.

On C intersected with any large set, each recurrent row k eventually has its untruncated height floor(k^t) on that row. A nontrivial combination of these powers cannot be constant on the unbounded recurrent row indices, by the largest exponent. Visit two rows with different values in either order arbitrarily late. This proves oscillation. ∎

### 5. No thin large set

[proved] Every P-point contains a thin large set by taking a large pseudointersection of its chosen residue classes modulo each positive integer. Thus this case consists of non-P-points and uses no separate failure of quasi-selectivity. Partition the positive cuts into cycles j=1,2,… of lengths 2j. At position r=1,…,2j of cycle j put h=min(r,2j−r). U chooses one of the two sets of halves r≤j or r>j. On **all** cuts define w=j−h if the first halves were chosen, and w=h otherwise, with w(0)=0. Both are walks, including the boundary where j changes. On each chosen half w decreases by one per step. On their union H, w tends to infinity along U in the sense that {w>M} is large for every M. Indeed each fixed level on H occurs at most once per cycle and the intervening unused halves grow, so it is thin. Finite unions of these levels are U-small.

Choose 𝔠 real numbers α in (0,1) linearly independent over ℚ (recursively avoid the rational span of the earlier choices, of cardinality below 𝔠). Set d_α=floor(αw). These are walks and O(√n).

For any large D⊆H there are arbitrarily large integers g such that pairs a,a+g in D occur arbitrarily late within one chosen half. For any lower bound m intersect D with the large cut residue modulo m. This intersection cannot be thin, so some fixed bounded positive successive gap occurs infinitely often, necessarily a multiple of m. For this fixed gap late pairs cannot bridge the growing unused halves.

Consider F=Σcᵢd_αᵢ with nonzero coefficient vector c. Put s=Σcᵢαᵢ. If s≠0, F=sw+O(1) grows without bound in the sign direction along U. It has arbitrarily late changes of that sign on D. The recurrent pairs just found give changes −gs+O(1) of the opposite sign for sufficiently large g.

If s=0, F is bounded. Suppose it is monotone in either direction on some large D⊆H, discarding a finite prefix if needed. Then F converges along the increasing enumeration of D. For each fixed recurrent gap g the integer increment vectors v=(d_αᵢ(a+g)−d_αᵢ(a))ᵢ have only finitely many possibilities. Their scalar products with c tend to zero along those pairs, so eventually equal zero. Choose one such v for each of an unbounded sequence of g. Then v/g tends to −(αᵢ)ᵢ. Yet all v lie in the real span of the integer vectors orthogonal to c. This is a closed proper rational subspace, since a finite basis of those integer vectors has rank less than the number of coordinates. Gaussian elimination gives a nonzero rational normal. The limit would contradict rational independence. Thus no such monotone restriction exists, proving oscillation also in the cancellation case. ∎

Together §§3–5 exhaust the non-quasi-selective case. The finite cone lemma supplies the same prefix law in every diagram constructed, completing §1.

## Part III · Invariance of ordinary samples

### 1. Two quantifier orders

Use positive integers X and prefixes Pₙ={1,…,n}. For a free ultrafilter U on positive cuts call D large when D∈U. Let G(U) be the permutations preserving Pₙ setwise for a large set of n. See Part I. A fine ultrafilter V on nonempty finite subsets F of X contains {F : x∈F} for each x. Count by ν(A)=[|A∩F|] modulo V. A diagram records all weak comparisons of these counts, including ties. Count diagrams, not ultrafilters.

* **Sample invariance S.** For each π∈G(U), πF=F for V-almost all F.
* **Count invariance C.** For each π∈G(U) and A⊆X, |πA∩F|=|A∩F| for V-almost all F.

[proved] S implies C. At a fixed F, equality for every A implies πF=F by testing singletons. In C the exceptional samples may depend on A. Both classes use ordinary finite subsets and no repeated points. We count a diagram in S if it has at least one S representation.

[conditional] **Theorem B (ZFC + CH).** There is a free U with 2^𝔠 C diagrams (of which exactly two have an S representation), where 𝔠 is the continuum. Both numbers persist when requiring the same calibrated real law for every subset E,

    st(ν(E)/ν(X)) = p(E) = lim_U |E∩Pₙ|/n.

This part proves the S count. Part IV proves the C count directly for this U. CH is sufficient here. Necessity is open in this programme.

### 2. Endpoint rule

[proved] Write F uniquely as maximal consecutive runs (a,b] with integer endpoints. A run starting at 1 has a=0. S is equivalent to requiring, for each large D, all positive run endpoints to be in D for V-almost every F.

Indeed, the successive blocks ending at the cuts of D, starting from zero, are finite. A permutation cycling each entire block belongs to G(U). Its invariant samples are exactly unions of blocks, equivalently samples with positive endpoints in D. Conversely use the preserved cuts of each π. Only finite intersections of demands are needed.

[proved] If U contains the powers of four then every S lift has law p. Given ε>0 and E, restrict these cuts to a large set D where prefix frequencies are within ε of p(E). Between consecutive cuts a<b the absolute frequency error is at most ε(a+b)/(b−a)≤5ε/3 since b≥4a. The first block is a prefix. Every nonempty finite union satisfies the same bound by averaging. Apply the endpoint rule and let ε tend to zero.

### 3. Building U

[conditional] Work under CH. Split 4¹,4²,… successively into blocks Bᵢ of i cuts for i≥1. These blocks of **cut indices** differ from the point intervals in §2. Call a subset of the cuts positive if its block occupancies are unbounded. Positivity survives finite deletions and at least one part of every finite splitting remains positive.

A walk d starts at d(0)=0 and takes steps −1,0,1. It represents a prefix difference for two sets by assigning rises and falls to opposite sets. Every comparison uses such a walk.

[proved] **Thinning lemma.** For each walk and positive set, thin to a positive subset on which either

1. d has a single constant value, or
2. after possibly reversing its sign, d is positive, strictly increases between occupied blocks (every later value exceeds every earlier one), and has one uniform within-block behaviour, constant, strictly increasing or strictly decreasing.

In the decreasing case require additionally that the minimum value and every gap between distinct values in a block exceed the sum of all selected values in all earlier blocks.

Proof. Split by sign, reversing if necessary. In the positive case consider the maximum multiplicity of one value within each block. If these maxima are unbounded, take a most frequent value per occupied block and retain all its occurrences. If some fixed value supports unbounded occupancies we are done. Otherwise each finite range of values supports bounded occupancies, so recursively choose later blocks with strictly increasing retained values and at least k retained cuts at step k.

If multiplicities are uniformly bounded, keep one cut per distinct value, retaining unbounded occupancies. At step k let L be the sum of all previously selected values. In a sufficiently large later block discard values ≤L and greedily select at least k² values with pairwise gaps >L. This is possible since at most L+1 distinct integers are consumed at each greedy choice in increasing value order. In cut order select k of these values strictly monotone. Indeed if both longest increasing and decreasing subsequences were shorter than k, the pairs of lengths ending at each position would be distinct but number at most (k−1)². Keep a direction occurring for unbounded k. Discarding the other blocks only weakens the bounds. ∎

[conditional] Enumerate all subsets of the positive integers (all cuts) and all walks in ω₁ stages. Build positive sets descending modulo finite. Start on the displayed powers of four. At each stage take a positive almost subset of all previous sets. For countably many predecessors list them and at step k take k cuts in a fresh later block from the intersection of the first k. This intersection is positive by almost descent. The union works. Finite predecessor lists are immediate. For the current subset A and positive set H, choose a positive one of H∩A and H∖A and apply the thinning lemma to the current walk. The supersets modulo finite of the resulting stage sets form a free ultrafilter U by descent and the decisions. Thus U is defined on all positive cuts and concentrates on the powers of four. Every member has unbounded block occupancies. Each walk has a large witness to the lemma.

### 4. Only one binary decision remains

[proved] Fix such a U. By fineness almost every F contains 1. Its positive run endpoints in increasing order e₁,…,e₂ₘ₊₁ give sample difference

    d(e₁) − d(e₂) + d(e₃) − … + d(e₂ₘ₊₁).

The endpoint rule puts all these cuts in the walk's witness set almost everywhere. A constant gives that constant. For a positive nondecreasing restriction the first term is positive and all subsequent paired contributions nonnegative. Undo a sign reversal at the end.

For a positive decreasing-within-block witness consider the last occupied Bᵢ among these endpoints. If it contains an odd number of endpoints its part begins and ends with plus, and is at least the last value by pairing from the left. If even, it begins with minus and ends with plus, giving a negative contribution of magnitude at least one within-block gap. Either dominates all previous terms in absolute value by §3.

Thus the only remaining decision is whether the number of positive endpoints in the last occupied Bᵢ is odd or even on a V-large set. This is a **single event independent of the walk**. Read the parity on samples containing 1 with all positive endpoints among the chosen powers of four. This set is V-large for every S lift by fineness and the endpoint rule with D equal to those powers. Define the event arbitrarily elsewhere. Each comparison uses its own large witness set. No simultaneous intersection over walks is taken.

[proved] Both decisions occur. Prefix samples along U give odd parity. For even parity take finitely many symmetry demands, a finite set K to include and the common large preserved cuts D among the powers. Take c∈D above K, then a<b in D in one strictly later Bᵢ, possible by unbounded occupancy. The sample P_c ∪ (a,b] has even last parity. These tests have finite intersection, hence extend to a fine S ultrafilter.

Finally prescribe d at rank j in Bᵢ to equal 2i−j+1, with 1≤j≤i. This extends to a walk by unit steps across the gaps between powers of four (initial height 2 at cut 4, successive changes at most i+1 at the end of block i). It decreases strictly inside blocks and its minimum on Bᵢ tends to infinity. Cross-block increase need only hold after thinning. A constant restriction is impossible on a large set, and every large set has two cuts in some common block. Thus only the decreasing type can result from the thinning lemma. The two parities therefore give opposite strict comparisons. This proves exactly two. ∎

## Part IV · Invariance of counts

Use the notation and U of Part III. This proof needs only that U concentrates on the powers of four and every large set has unbounded occupancy of the Bᵢ. Those two properties alone are available in ZFC by extending the dual of the bounded-occupancy ideal on those cuts. The additional CH thinning is what gives the two-diagram S upper bound.

### 1. Replacing multiplicities by distinct points

[proved] **Transfer lemma.** Suppose a fine ultrafilter count uses finite nonnegative integer weights w(x), of finite support and positive total. Require each fixed x to have weight exactly one almost everywhere. There is a fine ultrafilter count on ordinary finite subsets with the same comparison diagram and the same normalised standard-part law. More precisely, all pairs of counts can be compared in a common extension in which the two constructions agree on each standard set.

Proof. Use pairs (w,F), with F an ordinary nonempty finite set. Pull back every large set of weights. For each E require

    |F∩E| = Σ_{x∈E} w(x).

Include the whole space among the tests so that totals agree. For a finite list form its nonempty Boolean cells, including the outside cell if present. On all finite cells simultaneously require unit weights pointwise, possible by fineness. Fill those cells entirely. In each infinite cell take as many distinct points as its finite total weight. This meets the list and shows finite intersection. Extend to an ultrafilter on pairs and project onto F. Singleton tests give fineness. Pullback to the common ultrapower identifies every standard count, proving the assertion. ∎

[proved] If the weighted counts are invariant, then the resulting subset counts satisfy C. The construction gives no simultaneous constraint πF=F.

The following argument constructs its integer weights directly.

### 2. Independent probes for the block example

[proved] For 0<t<1/4 prescribe at the j-th cut n in Bᵢ

    dₜ(n) = floor(2^{t(i²−j)}).

These heights are at most √n since n=4^{i(i−1)/2+j} and (i²−j)/4 ≤ i(i−1)/2+j. Between successive special cuts the gap exceeds the larger possible height. Interpolate by unit steps from zero, assigning rises and falls to opposite sets Aₜ,Bₜ. Only the values at special cuts will matter.

Fix a finite list of distinct exponents and write d for their vector. For every large D of special cuts, beyond any bound K, every nontrivial real combination u·d has a strict rise and a strict fall on D. Indeed as a function of the integer argument l=i²−j, the combination of floor(2^{tl}) is eventually strictly monotone in the direction of its largest exponent with nonzero coefficient. Divide its consecutive difference by the corresponding exponential. The leading term tends to that coefficient times (2^t−1), while lower terms and rounding errors vanish. The argument l strictly decreases within each block and strictly increases between blocks. Arbitrarily late D-blocks have at least two cuts, and D meets infinitely many blocks. This proves both signs.

### 3. Finite correction and calibration

[proved] Prescribe either strict direction independently for every t. For a finite list of probes, symmetries and required unit points, take K above those points and D the common preserved special cuts. The increments v=d(b)−d(a), K<a<b in D, positively span the finite coordinate space. Indeed the open hemispheres where u·v>0 cover its unit sphere by §2. The monotonicity threshold in §2 may depend on u. No uniform threshold is needed because each u has a rise and a fall beyond K, and compactness selects just finitely many increments for the cover. The convex hull of its vectors has zero in its interior by finite-dimensional separation. Thus any target z is a nonnegative combination of this fixed finite list with coefficient sum bounded by C‖z‖₁, by combining fixed representations of the signed basis vectors.

Let s be the tested sign vector with entries ±1. Choose L exceeding the sum of the maximum absolute coordinates of the selected vectors. Give a long prefix Pₙ ending in D unit weights, then add the floor of each coefficient representing Ls−d(n) on the corresponding interval (a,b]. All these sets are preserved by the listed permutations. The intervals avoid the required points, and overlap is allowed at this stage. Rounding changes each coordinate by less than L so the resulting signs are correct. For an empty probe list just use the prefix.

For this finite test, interval lengths and representation constants are fixed before choosing n. The added mass is O(1+√n), so its effect on any frequency tends uniformly to zero. Take n sufficiently large along D to meet any additional finite list of frequency tests for the prefix law p, using half the required tolerance for the prefix error. Finite intersection now yields a fine integer-weight lift with all signs, invariance and calibration. Apply §1.

There are continuum many exponents and 2^𝔠 sign choices. Each two distinct choices disagree on a comparison of ordinary subset counts. The upper bound counts binary relations on the powerset. This proves the claimed C multiplicity, even at the fixed law. ∎

[conditional] Consequently under CH the same group and law admit exactly two diagrams in S and 2^𝔠 in C. The decisive restriction here is requiring sample symmetry. For any diagram outside the two, every ordinary subset representation must fail that requirement for at least one symmetry.

[open] Transfer for general ordered-field counts raises additional integrality questions. The argument above depends on integer-valued finite approximants with eventual unit weights.

## Conclusion

The group already encodes U. What varies in Theorem A is the order of exact sizes compatible with that one group, even after calibration. Theorem B imposes a condition on representations and detects a single binary choice. It leaves open whether the same separation can be obtained in ZFC alone. Neither theorem classifies arbitrary maximal actions.

## References

1. E. Scarparo. [Characterizations of locally finite actions of groups on sets](https://arxiv.org/abs/1606.08262).
2. A. R. Pruss. [Non-Classical Probabilities Invariant Under Symmetries, corrected](https://arxiv.org/abs/2010.07366).
3. A. Blass, M. Di Nasso and M. Forti. [Quasi-selective ultrafilters and asymptotic numerosities](https://arxiv.org/abs/1011.2089).
4. V. Benci, E. Bottazzi and M. Di Nasso. [Elementary numerosity and measures](https://arxiv.org/abs/1212.6201).
