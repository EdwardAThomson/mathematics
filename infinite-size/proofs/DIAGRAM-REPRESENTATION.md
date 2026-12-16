# Which comparisons come from ordinary finite samples?

[proved] **Answer in ZFC.** For elementary numerosities on the full powerset, complete comparison diagrams come from fine ultrafilters on ordinary finite subsets exactly when their restrictions to finite Boolean algebras pass integer feasibility with finite atoms counted correctly. The representing samples can also preserve the original real proportions. Some diagrams fail even on five atoms.

## 1. Definitions and finite test

Let X be infinite, ν a nonnegative ordered-field-valued disjoint-additive function on all subsets of X, with singleton value one. Its diagram records the truth of ν(A)≤ν(B) for every ordered pair. Write p(E)=st(ν(E)/ν(X)), using the real rational cut of the bounded ratio. Standard part preserves sums of bounded elements and weak order by rational approximation. Thus p is a finitely additive probability vanishing on finite sets.

A representation is a fine ultrafilter V on nonempty finite F⊆X such that counts [|E∩F|] modulo V have the same diagram. Fine means each point belongs to F almost everywhere. No identification of the original field with an ultrapower is required.

For each finite Boolean subalgebra of the powerset, partition X into its nonempty atoms Cᵢ. Test for integers mᵢ≥0, requiring mᵢ=|Cᵢ| on finite atoms. Replace each event by the sum over its atoms. Impose equality for each tied pair and a gap of at least one in the specified direction for each strict comparison. The weights need only work locally. They can change on passage to a larger algebra.

[proved] The test is a finite integer linear feasibility problem given the atoms, their finite sizes or infinitude, and the comparison table. It makes no claim of an effective procedure for acquiring those data or testing all finite algebras at once.

## 2. Equivalence, including calibration

[proved] Necessity follows by intersecting the finitely many correct comparison events with inclusion of every point in every finite atom. A sample in the intersection supplies the integers.

Conversely, take any finite list of desired comparisons, any finite K to include, and any finite list of events whose frequencies must approximate p within a prescribed ε>0. Generate the finite algebra from their arguments **and each singleton from K**. Take feasible integer weights m on its atoms. Adding those singletons is why the test needs no separate lower-bound parameter for infinite atoms.

The vector of probabilities of the atoms lies in the rational polytope of nonnegative vectors summing to one, zero on finite atoms, obeying every tie as equality and each strict comparison weakly. This follows by normalisation and standard part. Rational points approximate that vector arbitrarily closely. Turn every inequality tight at it into equality and solve the rational system by elimination. Approximate the real free coordinates by rationals preserving the finitely many remaining strict slacks.

Choose a rational vector close enough for all tested event sums to be within ε/2 and clear denominators to obtain a nonnegative integer vector h of positive total. Then m+Nh for positive integers N still has full finite atoms, all ties and all strict comparisons. The baseline supplies strictness even when the direction gives equality. The normalised sums tend to the chosen rational event sums. For N sufficiently large realise the counts by distinct points in each infinite atom and all points in each finite atom. The sample includes K and meets every test. Extending the resulting finite-intersection family to an ultrafilter gives the claimed representation and calibration. ∎

[proved] Equivalently, for any full diagram already representable by fine finite counts, the attainable laws are exactly the point-null finitely additive probabilities respecting its weak comparisons. Necessity is standard part. For sufficiency use any such law in the preceding polytope. This states existence of a suitable representation for each law separately.

## 3. Two finite obstructions in a single example

[proved] Take X to be a singleton {x} and four disjoint countably infinite columns A,B,C,D. Enumerate each column starting at 1. In sample n include x and the first n points of each column. Give all points unit weight except the last included points of C and D, each of weight 1/2. Take a free ultrafilter limit in the ordered ultrapower of ℝ. Every fixed point eventually has weight one, and disjoint addition holds pointwise. This defines an elementary numerosity. If H=[n] then

    ν(A)=ν(B)=H,     ν(C)=ν(D)=H−1/2,     ν({x})=1.

**Ties alone obstruct.** In addition to the two column ties we have A∪B tied with C∪D∪{x}. Finite integer counts including x would give 2a=2c+1, impossible.

**Strict comparisons alone also obstruct.** The two strict preferences C below A below C∪{x} would require an integer strictly between c and c+1. Dropping all tie requirements cannot save this example. The obstruction concerns the comparison pattern, independent of which ordered field one tries to use for a representation.

## 4. Consequences and scope

[proved] A lift by finitely supported nonnegative integer weights with eventual unit weight at each point passes every finite test. Intersect the listed comparisons and all finite-atom point requirements, then sum weights in each atom. Thus repeats can be removed at the level of the diagram and standard-part law. Invariance of counts is preserved as a collection of ties. Preservation of the sample itself by each permutation is a different condition. See [unweighted sampling](UNWEIGHTED.md).

[lit] Background on elementary numerosity and measure representation is collected in [Literature](../LITERATURE.md). The proof adapts the simultaneous constraint test of [Fixed probability §2](FIXED-PROBABILITY.md) to the complete diagram, with the original law supplying its homogeneous feasibility automatically. No universal representation claim for systems imposing stronger arithmetic axioms is needed.

[open] Priority unassessed. A separate AI reader checked the proof outline and the two obstructions. No formal or human verification. A sharper structural question is whether a natural algebraic condition on the realised values can replace the quantification over finite Boolean subalgebras.
