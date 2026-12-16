# Exactly two diagrams when the samples respect symmetry

## 1. Two quantifier orders

Use positive integers X and prefixes Pₙ={1,…,n}. For a free ultrafilter U on positive cuts call D large when D∈U. Let G(U) be the permutations preserving Pₙ setwise for a large set of n. A fine ultrafilter V on nonempty finite subsets F of X contains {F : x∈F} for each x. Count by ν(A)=[|A∩F|] modulo V. A diagram records all weak comparisons of these counts, including ties. Count diagrams, not ultrafilters.

* **Sample invariance S.** For each π∈G(U), πF=F for V-almost all F.
* **Count invariance C.** For each π∈G(U) and A⊆X, |πA∩F|=|A∩F| for V-almost all F.

[proved] S implies C. At a fixed F, equality for every A implies πF=F by testing singletons. In C the exceptional samples may depend on A. Both classes use ordinary finite subsets and no repeated points. We count a diagram in S if it has at least one S representation.

[conditional] **Theorem (ZFC + CH).** There is a free U with 2^𝔠 C diagrams (of which exactly two have an S representation), where 𝔠 is the continuum. Both numbers persist when requiring the same calibrated real law for every subset E,

    st(ν(E)/ν(X)) = p(E) = lim_U |E∩Pₙ|/n.

This file proves the S count. [The companion](UNWEIGHTED-COUNTS.md) proves the C count for the same U without invoking the general dichotomy. CH is sufficient here. Necessity is open in this programme.

## 2. Endpoint rule

[proved] Write F uniquely as maximal consecutive runs (a,b] with integer endpoints. A run starting at 1 has a=0. S is equivalent to requiring, for each large D, all positive run endpoints to be in D for V-almost every F.

Indeed, the successive blocks ending at the cuts of D, starting from zero, are finite. A permutation cycling each entire block belongs to G(U). Its invariant samples are exactly unions of blocks, equivalently samples with positive endpoints in D. Conversely use the preserved cuts of each π. Only finite intersections of demands are needed.

[proved] If U contains the powers of four then every S lift has law p. Given ε>0 and E, restrict these cuts to a large set D where prefix frequencies are within ε of p(E). Between consecutive cuts a<b the absolute frequency error is at most ε(a+b)/(b−a)≤5ε/3 since b≥4a. The first block is a prefix. Every nonempty finite union satisfies the same bound by averaging. Apply the endpoint rule and let ε tend to zero.

## 3. Building U

[conditional] Work under CH. Split 4¹,4²,… successively into blocks Bᵢ of i cuts for i≥1. These blocks of **cut indices** differ from the point intervals in §2. Call a subset of the cuts positive if its block occupancies are unbounded. Positivity survives finite deletions and at least one part of every finite splitting remains positive.

A walk d starts at d(0)=0 and takes steps −1,0,1. It represents a prefix difference for two sets by assigning rises and falls to opposite sets. Every comparison uses such a walk.

[proved] **Thinning lemma.** For each walk and positive set, thin to a positive subset on which either

1. d has a single constant value, or
2. after possibly reversing its sign, d is positive, strictly increases between occupied blocks (every later value exceeds every earlier one), and has one uniform within-block behaviour, constant, strictly increasing or strictly decreasing.

In the decreasing case require additionally that the minimum value and every gap between distinct values in a block exceed the sum of all selected values in all earlier blocks.

Proof. Split by sign, reversing if necessary. In the positive case consider the maximum multiplicity of one value within each block. If these maxima are unbounded, take a most frequent value per occupied block and retain all its occurrences. If some fixed value supports unbounded occupancies we are done. Otherwise each finite range of values supports bounded occupancies, so recursively choose later blocks with strictly increasing retained values and at least k retained cuts at step k.

If multiplicities are uniformly bounded, keep one cut per distinct value, retaining unbounded occupancies. At step k let L be the sum of all previously selected values. In a sufficiently large later block discard values ≤L and greedily select at least k² values with pairwise gaps >L. This is possible since at most L+1 distinct integers are consumed at each greedy choice in increasing value order. In cut order select k of these values strictly monotone. Indeed if both longest increasing and decreasing subsequences were shorter than k, the pairs of lengths ending at each position would be distinct but number at most (k−1)². Keep a direction occurring for unbounded k. Discarding the other blocks only weakens the bounds. ∎

[conditional] Enumerate all subsets of the positive integers (all cuts) and all walks in ω₁ stages. Build positive sets descending modulo finite. Start on the displayed powers of four. At each stage take a positive almost subset of all previous sets. For countably many predecessors list them and at step k take k cuts in a fresh later block from the intersection of the first k. This intersection is positive by almost descent. The union works. Finite predecessor lists are immediate. For the current subset A and positive set H, choose a positive one of H∩A and H∖A and apply the thinning lemma to the current walk. The supersets modulo finite of the resulting stage sets form a free ultrafilter U by descent and the decisions. Thus U is defined on all positive cuts and concentrates on the powers of four. Every member has unbounded block occupancies. Each walk has a large witness to the lemma.

## 4. Only one binary decision remains

[proved] Fix such a U. By fineness almost every F contains 1. Its positive run endpoints in increasing order e₁,…,e₂ₘ₊₁ give sample difference

    d(e₁) − d(e₂) + d(e₃) − … + d(e₂ₘ₊₁).

The endpoint rule puts all these cuts in the walk's witness set almost everywhere. A constant gives that constant. For a positive nondecreasing restriction the first term is positive and all subsequent paired contributions nonnegative. Undo a sign reversal at the end.

For a positive decreasing-within-block witness consider the last occupied Bᵢ among these endpoints. If it contains an odd number of endpoints its part begins and ends with plus, and is at least the last value by pairing from the left. If even, it begins with minus and ends with plus, giving a negative contribution of magnitude at least one within-block gap. Either dominates all previous terms in absolute value by §3.

Thus the only remaining decision is whether the number of positive endpoints in the last occupied Bᵢ is odd or even on a V-large set. This is a **single event independent of the walk**. Read the parity on samples containing 1 with all positive endpoints among the chosen powers of four. This set is V-large for every S lift by fineness and the endpoint rule with D equal to those powers. Define the event arbitrarily elsewhere. Each comparison uses its own large witness set. No simultaneous intersection over walks is taken.

[proved] Both decisions occur. Prefix samples along U give odd parity. For even parity take finitely many symmetry demands, a finite set K to include and the common large preserved cuts D among the powers. Take c∈D above K, then a<b in D in one strictly later Bᵢ, possible by unbounded occupancy. The sample P_c ∪ (a,b] has even last parity. These tests have finite intersection, hence extend to a fine S ultrafilter.

Finally prescribe d at rank j in Bᵢ to equal 2i−j+1, with 1≤j≤i. This extends to a walk by unit steps across the gaps between powers of four (initial height 2 at cut 4, successive changes at most i+1 at the end of block i). It decreases strictly inside blocks and its minimum on Bᵢ tends to infinity. Cross-block increase need only hold after thinning. A constant restriction is impossible on a large set, and every large set has two cuts in some common block. Thus only the decreasing type can result from the thinning lemma. The two parities therefore give opposite strict comparisons. This proves exactly two. ∎
