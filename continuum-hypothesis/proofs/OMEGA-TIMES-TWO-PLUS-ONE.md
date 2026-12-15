# A candidate Π²₁ route to c = ℵ_{ω·2+1}

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](./README.md).

2026-12-15. **Unrefereed paper argument**, conditional on the inputs
listed below. Based on PR #220 at
`8be3b7c45b685dc7785e107657e22f8b3219b6e0`.
Write [F](FINITE-SUCCESSORS-AFTER-OMEGA.md) for that note,
[M](LEMMA-M-ALEPH-OMEGA-PLUS-ONE.md) for the bottom forcing, and
[R](ALEPH-OMEGA-PLUS-ONE-ROUTE.md) for the chunk construction after #211.

**Review update, 2026-12-15.** One Claude AI referee pass (not a human
review) found 0 FAILS and 7 wording or precision FIXes at
`6e2c743`. The FIXes are applied in §§2, 2.1, 3, 5, 6 and 7. The report
is `reviews/reports/PR225-OMEGA-TIMES-TWO-REFEREE.md` (PR 231).

## 1. Claim and changes at the limit

Work over L. Put μ = ℵ_ω, λ_j = ℵ_{ω+j} for 1 ≤ j < ω,
ν = sup_j λ_j = ℵ_{ω·2} and K = ν⁺. The intended conclusion is a
parameter-free Π²₁ sentence A such that

    ZFC ⊢ A → c = ℵ_{ω·2+1}
    Con(ZFC) → Con(ZFC + A).

The construction uses the first host of F and the bottom forcing M.
Above λ₁ we change the cofinalities of the stationary targets. This
makes the entire tail above each cut λ_j closed under descending
sequences of length < λ_j. We can then analyse one cut at a time.
There is no final layer furnishing K slots. Instead use R §3.2 once
more, now on countable branches through the high layers. The guessing
test of F §6 needs only the least erroneous natural-number layer.

The external inputs are GCH and Jensen square and diamond in L as in
F, the Jech tree facts of R, and the specialization theorem used in
[#112](reviews/J2-STAGE-ONE-ITERATION-NOTES.md). We use F §§2–3 at
the first host, including its singular-predecessor argument. We do
not assume that the conclusion of F for each finite d can be passed
to a limit by compactness.

## 2. Host products

Keep layer 0 of M. At each j ≥ 1 use the index set

    D_j = λ_{j+1} × ω × ω₁.

The switched order at layer j is F §3. The bit component R_j consists
of countable partial assignments on D_j. The plain club product P_j
has supports of size < λ_j and end-extends closed bounded sets
disjoint from their assigned targets. We also use versions deleting
one coordinate. The ground target choices are as follows.

- At λ₁ keep F §2 exactly, with the nonreflecting square slice of
  cofinality ω₁. Use its distributivity and omitted-target proof.
- At λ_j = ρ⁺ for j ≥ 2, take ρ = λ_{j−1}. Use diamond on the points
  of cofinality ρ. Split the diamond guesses as in F §2 into λ_j⁺
  stationary sets with pairwise bounded intersections. Reserve one
  unused target by using ground subset rank 1 + ξ for index of rank
  ξ = ω₁·(ω·α+k)+γ, leaving rank 0 free. Ordinal addition on the
  left by 1 is strictly increasing in ξ. Call the rank-0 diamond-guess
  set the spare set S^{(j)}_∗. It is stationary in λ_j ∩ cof(ρ), it is
  never an index, and it has bounded intersection with every used
  target. The higher tail preserves its stationarity (§3, item 1),
  which §2.1 uses. Use the same stage-respecting
  constructible ranks and least witnesses over L_{λ_{j+1}} as in F.

Take full support across the countably many layers, retaining the
within-layer support bounds. The product of switched orders is
countably closed. For a descending ω-chain at a switched layer, union
the bit assignments, ignore the fields eventually switched off and
bound the remaining coordinate chains. All orders here are ground
orders. The projection from the plain product of the bit and club
forcings is coordinatewise, also using M's plain product 𝐏 at the
bottom. Each lift restores old fields at the new zero bits, a
countable set per layer. Choice in L makes the simultaneous lift.
Below a specified zero we may delete its field exactly as in M §2.1.
For a one-bit the generic at that field meets each ground dense set
by refining the single field. Thus it suffices to prove preservation
for the plain products, including the one-deletion cases.

### 2.1 A regular-predecessor host

Fix j ≥ 2. Put κ = λ_j and ρ = λ_{j−1}. The ground P_j is
< ρ-closed. A union along a shorter chain needs at most its supremum
appended on each active coordinate, and a new supremum has cofinality
< ρ. The support union has size ≤ ρ.

In any extension preserving κ regular, adding no sequences of ordinals
of length < κ, and preserving the targets and spare set stationary,
the same ground P_j is < κ-distributive and preserves an omitted
target. The argument uses only ρ^{<ρ} = ρ, regularity of κ, the
stationary sets and their bounded intersections. All possible individual
conditions with ground indices and support of size ≤ ρ are still ground
objects, by coding them with ≤ ρ ordinals.

For a prescribed condition and list of ρ dense open sets, take a
size-ρ elementary model 𝔐 with ρ ⊆ 𝔐, closed under sequences of
length < ρ, containing the data, and with δ = 𝔐 ∩ κ in the spare set.
For preservation instead use the omitted target and include the club
name. Such 𝔐 are obtained from a continuous κ-chain of size-ρ models
with closed successor models. The intersection ordinals form a club,
and at a point of cofinality ρ the union is closed under < ρ sequences.
Include the chosen target and the indexed family as parameters.

Build a descending chain of length ρ in 𝔐 below the given condition
meeting all dense open sets in 𝔐. At proper limits use closure and
elementarity. Each support in 𝔐 is contained in 𝔐 since it has size
≤ ρ. For every index t used, the bound on the intersection of its
target with the chosen set is in 𝔐 ∩ κ. Hence δ avoids every used
target, even though the entire family may have size greater than κ.
At a used coordinate the maxima are cofinal in δ by the dense
requirements for that coordinate in 𝔐. Append δ to each coordinate
union. The resulting support has size ≤ ρ, and the condition belongs
to the ground poset by the sequence assumption. It meets the given
list, or forces δ into the named club by deciding club points cofinally
below δ. This proves both assertions.

## 3. Preservation by cuts

First consider H = ∏_{j≥1} P_j with full support across levels.
The following argument applies also after deleting any one target.
For **each fixed j**, factor H in the order

    ∏_{i>j} P_i,   P_j,   ∏_{1≤i<j} P_i.

These are ground product factors. We analyse the same forcing in
different orders for different conclusions.

1. The entire tail is < λ_j-closed in L. By §2.1 each P_i with i > j
   is < λ_{i−1}-closed, and λ_{i−1} ≥ λ_j. A full-support countable
   product of < λ_j-closed posets is < λ_j-closed, by coordinatewise
   lower bounds. It preserves λ_j regular, adds
   no sequences of length < λ_j, and preserves stationary subsets of
   λ_j. For the last assertion, given a club name, recursively choose
   a descending chain deciding strictly increasing club points for
   λ_j steps, bounding at each proper limit. The limit suprema form
   a ground club, and at a hit the corresponding bound forces the
   hit into the named club. No bound at the endpoint is used.
2. At the host itself apply §2.1 for j ≥ 2. For j = 1 the tail leaves
   all sequences of length ≤ μ unchanged, as well as the stationary
   targets. The square initial segments and the exponents at finite
   cardinals needed by F §§2.1–2.2 survive. Apply that argument to
   the ground P₁ in this model. In either case λ_j remains regular,
   the omitted target at this host survives and the first two factors
   together add no sequences of length < λ_j.
3. For j ≥ 2 the adjacent lower factor P_{j−1} is λ_j-cc here.
   In L its supports have size < ρ = λ_{j−1}, there are ≤ ρ choices
   per coordinate by GCH, and ρ^{<ρ} = ρ. These bounds persist after
   the first two factors. Apply the generalized Δ-system lemma to
   λ_j supports and thin to equal root values. Pairwise unions of
   the resulting ground conditions are ground conditions. This also
   covers P₁ when j = 2. The remaining finitely many lower factors
   together have ground size ≤ ρ since |P_i| ≤ λ_{i+1}. Their
   product with P_{j−1} is λ_j-cc by thinning to a common value of
   the small part. Thus they preserve λ_j regular and the omitted
   target there. For j = 1 there is no lower factor.

It follows simultaneously that H preserves every λ_j and that H
adds no sequences of length < λ₁ (use the cut j = 1). Each omitted
high target survives in its corresponding deletion product. This proof
does not need the tail at j to preserve the size of the entire target
family at λ_j. The spare set and the individual intersection bounds
suffice.

The λ_j remain cofinal in ν, so ν is a cardinal of cofinality ω.
In L, ν^ω = K by König and GCH. There are no new countable ordinal
sequences. A collapse of K to size ≤ ν would therefore give ν^ω ≤ ν
in the extension, contradicting König. Hence K remains ν⁺. In L,
|H| ≤ ∏_j λ_{j+1} ≤ ν^ω = K, so K⁺ and larger cardinals are
preserved. All ground regular cardinals remain regular, which also
preserves cofinalities by composing with ground cofinal maps.

Now force the bottom plain 𝐏. The absence of new sequences of length
< λ₁ is exactly the input to F §3 step 2. In particular the bottom
factorization U₂, M₂, Q₂ preserves the omitted target at λ₁ by the
square argument, the size bound and the quotient chain condition.
At strictly higher hosts the dense size λ₁ suffices. M's own deleted
node proof handles a bottom omission. Finally force all bit coordinates
together. Their countable product is the countable-partial-function
forcing on the tagged disjoint union of the domains, since countable
unions are countable and the previous product added no countable
sequences. CH gives ω₂-Knaster. This preserves the stationary targets
and all cardinals and cofinalities. Pull these facts down through the
projections of §2. Thus exactly the one-bits have nonstationary targets.

## 4. Top trees from countable chunks across layers

The following construction uses the same high bits twice. Their
ordinary sections furnish the almost-disjoint families of F. Their
values along branches furnish the top trees. Only finite products of
the top trees need to be Suslin.

In L let B = ∏_{i≥1} λ_{i+1}. Its size is K since
Σ_i λ_i = ν < ∏_i λ_{i+1} by König and |B| ≤ ν^ω = K.
Enumerate B by e(α,k), for α < K and k < ω, using the canonical
constructible rank ω·α+k over L_K. Every branch has hereditary size
≤ ν in L. Its predecessors occur in a bounded constructible level
below K by the stage-respecting order. Their enumeration also belongs
to L_K = H_K^L, justifying the same local definition as in R §3.1.

For j ≥ 1 let p_j be the constructibly least bijection from
∏_{1≤i≤j} λ_{i+1} to λ_{j+1}. Use the following single bit at layer j
for the chunk of (α,k,γ):

    t_j(α,k,γ) = (p_j(e(α,k) ↾ {1,…,j}), 0, γ) ∈ D_j.
    X_{α,k}(γ) = 1 iff Z_j(t_j(α,k,γ)) = 1 for infinitely many j.

Here Z_j denotes the j-th bit assignment. Chunks for distinct γ are
disjoint. Distinct branches with the same γ share only an initial
finite segment, since the prefixes distinguish them after divergence.
A fixed tuple of branches can therefore prescribe any tuple of bits
at a fresh γ by setting private tails to the required values.

For clarity, work first over the plain club and bottom-product extension.
For finitely many distinct slots saturate every γ touched by a condition
in the high bits by filling all selected chunks there. This is dense:
only countably many countable chunks are needed and no new γ appears.
Project to the resulting finite tuple of countable partial assignments
on ω₁. New γ can be lifted by the private tails, filling unspecified
bits with zero. This proves the projection to the finite Cohen product.
Include bottom bits as a free factor.

The intermediate Cohen product is countably closed. A descending
countable sequence in the saturated quotient is therefore a ground
sequence over the model preceding the bit forcing. Its union remains
saturated and projects to the union of the projections. This ground
assignment belongs to the intermediate generic, since it agrees with
the generic bits and the conditions extending it or incompatible with
it form a dense set. The quotient is countably closed. Thus the
constructible dense Jech decoding yields Suslin finite products first
in the tuple extension and then in the full extension, just as in
R §3.2. The Jech presentation is unchanged because all pre-bit
forcings add no countable sequences over L. The projected switched
model has these same trees and preserves ω₁, so the products are
Suslin there too.

## 5. Club coding and real witnesses

At λ₁ use M's bottom chunks as in F §4. At each λ_j for j ≥ 2 take
the ordinary sections γ ↦ Z_{j−1}(η,0,γ), η < λ_j. These are pairwise
distinct by density in the plain bit forcing and the distinction is
absolute down. Use the ground codes for their countable initial segments
to obtain λ_j almost-disjoint unbounded subsets of ω₁. No independence
from the top trees is required. These sections are the same bits, at
middle coordinate 0, that carry the §4 chunks. The families need only
pairwise distinctness, and the coding product below is forced after the
bits and is countably closed. So the double use does not affect the
Suslin products.

Run the countable-support coding product of F §4 simultaneously over
all active high indices, now at countably many levels. There are at
most ν indices. The Δ-system on countable supports and equal root stems
still gives ω₂-Knaster by CH. Countable closure preserves the top Suslin
products. Each active high club is recovered by the bounded-intersection
test using the preceding pattern. Bottom clubs use M's finite cascades.
All cardinals, cofinalities and target states survive. In particular
K^ω = K still holds by the absence of new countable sequences.

Apply F §5. The finite-support product coding the Y_t by reals is
Knaster at ω₁ and of size ≤ K. It preserves the Suslin products and
K^ω = K by the nice-name count. Run the #112 finite-support iteration
of length K on the top trees from §4. Every real is processed because
K is regular and every countably supported nice name appears in a
bounded prefix. The witnesses use the same ground node coding, and the
switch substeps precede the payload code. The count of names gives
c ≤ K and the fresh Cohen partners give c ≥ K. All targets retain
their states through these ccc steps.

## 6. One sentence for the limit

Use the labelled hierarchy and alignment of F §6. Represent the finite
cardinals, their supremum μ, the ω-sequence λ₁, λ₂, …, its supremum ν
and its successor K. Two ω-sequences of real labels fit into one real.
Require the successive cardinal tests on each list, the stated suprema
and the final successor. Universal challenges test for ambient injections
at every successor, including K into ν. In the range c ≥ ℵ_{ω·2+1}
a genuine valid U exists by labelling L_{c+ω}. Valid(U) requires the
ordinal label for K = ℵ_{ω·2+1}^L, as #113 requires its top cardinal,
and the represented H is L_K. The ω-sequence of λ_j labels is given by
its first-order definition inside L_K, not as a parameter. All valid codes recover
the same constructible cardinals and ground definitions by the #113
guard and H_K^L = L_K. Alignment gives the ambient cardinals by induction
and the two suprema.

The lower bound is Π²₁. Its negation is c ≤ ℵ_{ω·2}. By König
c ≠ ℵ_{ω·2}, so this says c ≤ λ_j for some j, which is equivalent to
the following cover statement. To express it, exhibit a countable
cover of the reals by sets of size ≤ λ_j, j ≥ 1. For each j use j
proper-initial-segment well-order steps down to the μ census. At
each μ leaf use a countable cover by sets of size ≤ θ_n and the
finite n-step census ending in countable enumerations. Use one set
of reals tagged by the two natural indices, phase, and finite paths
of real endpoints. At each path check the order or cover on the
domain determined by its parent and test well-foundedness by absence
of real-coded descending sequences. All local checks use number and
real quantifiers. Induction first on n and then on j bounds the
sizes, and AC supplies the witnesses conversely. This avoids a
variable-depth formula.

Use the F §6 matrix with the following uniform interpretation.

- A single universally quantified W codes the guesses on layer 0
  and D_j for all positive integers j, restricted to genuine indices.
- For a spurious one, test stationarity by the ambient club challenge.
  For a missing one, test a real coding a disjoint club. At layer 0
  the correct finite transcript exists in every ZFC model by recursion.
  At j = 1 use the guessed bottom chunks, and at j ≥ 2 use just the
  ordinary sections at j−1. This is a uniform case distinction. No
  recursion through j earlier club decoders is needed.
- Otherwise require the switch witnesses at a block α < K for x and
  its partner, using the top sections of §4 computed directly from W.
  The infinitely-many test is ∀n ∃j > n on integers. Each p_j and
  prefix is read by its uniform constructible definition. Use F's
  total decoding conventions and require a chain through every level
  below ω₁ for a branch.

As in F, a real s chooses the alternative and its witnesses before
all club and transcript challenges. Choice bundles counterchallenges
indexed by s into one universally quantified set of reals, giving
Π²₁. Conjoin the lower bound above to obtain A.

In an arbitrary model of A choose the true nonstationarity pattern
at every index. A designated one fails the stationarity challenge,
and a zero admits no disjoint club, including on the actual transcript.
Hence every x has the switch alternative for this common W. Two
different reals sharing a block would require a specialization and
an uncountable chain on the same tree. Least blocks give c ≤ K.

Conversely, in the constructed model any wrong W has a **least**
incorrect layer in the order 0,1,2,… . A false one has a stationary
target. A false zero has a real code whose decoder sees the correct
preceding data, or the bottom transcript. If there is no error the
top chunks are correct and the scheduled witnesses work. This gives
the claimed relative consistency subject to the cited inputs. ∎

## 7. A preservation lemma for reuse at K

Suppose an additional preliminary forcing preserves the ground
cardinals and cofinalities, adds no sequences of ordinals of length
< K, and leaves a particular T ⊆ K of cofinality-ω₁ points stationary.
Assume the ground coherent square at ν as in F §2, used now at ν⁺.
Then the **plain** lower product of §§2–3, including the bit forcings,
preserves T.

Indeed the proofs at all cuts still work. The preliminary step leaves
every layer's conditions and all sequences of them of length < K
unchanged, by ground well-ordering. The target sets below K are
unchanged in stationarity, and the size and closure calculations
below K persist. The same König argument preserves K. Factor the
plain product first at the tail ∏_{j≥2} P_j. This tail is < λ₁-closed
and preserves regularity of K by projection from the full product.
Apply the last paragraph of F §2.2 at K to preserve T. Explicitly,
a size-ν elementary model containing ν as a subset can meet K at a
point δ of T. The square sequence gives a cofinal ω₁-sequence in δ
whose proper initial segments belong to the model. Recursively decide
club points along it with fixed choices of extensions and lower bounds,
taking a final bound at ω₁. This forces δ into the named club.
The step uses only cf δ = ω₁ and coherence of the square at ν, so
any stationary T ⊆ K ∩ cof(ω₁) works, not only a nonreflecting slice.
The remaining P₁ and bottom 𝐏 together have dense size ≤ λ₂ < K.
The bit product is ω₂-Knaster as before. Both steps preserve T.
Stationarity of T then passes from the plain product down to the
switched submodel, since a club of the submodel is a club of the
larger model.
This supplies a preservation input for the next successor only.

## 8. Referee checklist

Record HOLDS, FIX, FAILS or NOT CHECKED at a pinned revision.

- [ ] §2.1. Check the spare target, support size ρ, and omitted-target
  master condition after the higher tail. Test the case j = 2 first.
- [ ] §3. Check the cut at j = 1 with the singular predecessor, then
  the adjacent lower chain condition at j = 2 and arbitrary j.
- [ ] §3. Verify ν, K and cofinalities, the bottom U₂ argument, and
  transfer through the countable product of switched projections.
- [ ] §4. Verify the local ranks and prefix injections, the saturated
  quotient and passage to the full bit model and switched submodel.
- [ ] §5. Check reuse of the bits, the two coding products and #112
  at K. Audit inherited inputs separately from the limit argument.
- [ ] §6. Check the two-level census and a single uniform matrix.
  Try malformed guesses and errors arbitrarily high in the sequence.

- [ ] §7. Check the extra preliminary-forcing hypothesis, square at ν
  and the small factors after removing the closed tail.

The next successor would also need a new host and a certificate using
the top chunks of §4 as its preceding family. This pass makes no
claim for that case.
