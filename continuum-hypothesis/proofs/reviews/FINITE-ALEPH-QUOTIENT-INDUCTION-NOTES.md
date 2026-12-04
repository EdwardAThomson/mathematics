# A finite-layer preservation argument for the aleph-n route

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Date: 2026-12-01. New paper proof for independent review.

> **Status, 2026-12-01: refereed once.** The
> [J36 referee report](reports/J36-finite-aleph-quotient.md) (a Claude
> thread, paper only) found 18 HOLDS, 1 HOLDS with a FIX, 1 FIX and
> 0 FAILS. Its FIX D (write σ⁽ⁿ⁾ out) is applied as §8a below; FIX E
> moved the status files. The "candidate" wording below is the original
> text.
Baseline main: `6fcef78610490912f92d2ba824383b5d517c1ebf`.

## Result and scope

For each fixed finite n ≥ 4, the argument below gives a candidate
cardinal- and cofinality-preserving stage 0, including the exact
stationary pattern and independent Suslin trees. The new ingredient
is a chain-condition argument at **every intermediate cut**.
It avoids bounding the global extension's power set of ω₁.

With the explicit changes in §8, the reviewed aleph-four stage-1
and certificate arguments then give a candidate Π²₁ route to
c = ℵ_n at ZFC strength, separately for each finite n.
The first new case is n = 5. König’s theorem rules out c = ℵ_ω in ZFC, since the continuum has uncountable cofinality.

Inputs: [normalization](J2-NORMALIZATION-NOTES.md) (blob `a0935320`),
[safe endpoints and Proposition A](J2-SAFE-ENDPOINT-SELECTION-NOTES.md)
(`ea2df33e`), [actual quotient and reflection](J2-CODING-QUOTIENT-NOTES.md)
(`88aa827f`), the [cardinal audit](J2-FULL-CARDINAL-PRESERVATION-INDEPENDENT-REVIEW.md)
(`55039110`), and the reviewed #97/#112/#113 chain, including Jech
presentation FIX A in [the follow-up review](reports/J2-ALEPH4-CHAIN-PR97-112-113.md).
For the two directions of Easton's lemma used together below, see
[Fontanella, Lemma 2.1(1)–(2), p. 4](https://www.lacl.fr/~lfontanella/papers/AFML2012.pdf#page=4).
Closure here means lower bounds at lengths strictly below the
named cardinal. The finite-layer changes are new.

## 1. The ground forcing and its restrictions

In L let θ_i = ω_i^L for 1 ≤ i ≤ n, m = n−2, K = θ_m,
μ = θ_(m+1), and I = θ_n. Use I blocks α, each a local iteration
in the following order:

```
R_α * C_α * H_(α,m) * H_(α,m−1) * ... * H_(α,1).
```

R_α is the countable product of ordinary Jech forcings, using
countable normal subtrees of (ω^{<ω₁})^L with extension as the
actual tree order. It is countably closed, of size ω₁ in L.
The local club step C_α has at most ω₁ internal coordinates
(atomically trivial when inactive), hence at most K. Its active
conditions end-extend closed bounded subsets of μ of size ≤ K
avoiding the relevant stationary targets in μ ∩ cof(K).
Use the fixed globally injective node-index map and stationary
family of §8. Let R be the countable-support ground product of
the R_α, and let A retain precisely R and the club fields.

H_(α,i) is the full countable product of persistent-side
almost-disjoint codings at base θ_i. Each internal condition
is a stem s ⊆ θ_i and a side set S of permitted labels below
θ_(i+1), both of size < θ_i. Extension end-extends s, enlarges S,
and avoids previously protected almost-disjoint sets at new
stem points. The permitted set at the top layer is a fixed
local R_α*C_α name for a subset of μ. For each lower layer use
the corresponding upper generic stem union. All names are
over the actual block-local prefixes. The proof of preservation
also works with arbitrary fixed permitted-set names over
those prefixes of the stipulated types.

P is the ground mixed-support suborder of this product.
Low and layer-1 supports are countable, global club support
is ≤ K (counting internal coordinates), and for i ≥ 2
the layer-i block support has size < θ_i. These supports refer
to the fixed top representations or a support bound outside
which the top is forced and can be represented literally.

For 2 ≤ j ≤ m let B_j keep low, clubs and all coding layers
with i ≥ j. The restriction P → B_j is onto with exact lifting:
if the retained prefix is strengthened, keep the old omitted
local names. Strengthening preserves their validity and the
omitted support bounds. Trivial omitted names give an exact
section. The same applies to P → A and P → R. Write the actual
raw quotient over a retained prefix generically as the ground
P codes with projection in the retained generic, with the old
order. A common extension in that quotient must have projection
in the generic.

## 2. Local closure and simultaneous normalization

Work in the R_α extension. The low forcing preserves the
regularity of all θ_i with i ≥ 2 and μ, and preserves ground
cofinality K at the target points by its size. A club chain
of length λ < K can be united by end-extension; it is bounded
in regular μ, and a missing final endpoint has cofinality
at most |λ| < K, so it avoids the target. Unused coordinates
stay top. Thus C_α is < K-closed there.

In its appropriate local prefix extension, H_(α,i) is
< θ_i-closed: take unions of the two small fields and retain
old avoidance by end-extension. The full internal countable
product has the same closure. Starting with the club step
and proceeding down the layers, the prefix through layer i
after the low forcing is < θ_i-closed and preserves θ_i
and every smaller regular cardinal. The induction uses the
standard two-step name argument: first take a lower bound
for the earlier prefix, then use the maximum principle there
for a name for the next lower bound. It also proves support
preservation at each field that was top throughout.
Including R_α, the entire local block is countably closed.

There is a ground dense set D of normalized conditions:

1. First decide the complete layer-1 tuple to ground ordinal
   data at each of its countably many active blocks. The actual
   earlier local prefix is countably closed, so there is such
   a decision below each condition. This can strengthen or
   activate low fields only on a countable set and adds at most
   countably many blocks to each higher coding support.
2. Now process i = 2,…,m in increasing order. At a block active
   at level i the entire countable tuple has an ordinal code
   of size < θ_i. In the local R_α extension, the prefix after
   low and before layer i is < θ_i-closed. It adds no such
   ordinal data. Strengthen its name to decide the tuple to
   data in the R_α extension. Choose the decision and the
   strengthened prefix by the maximum principle over R_α,
   retaining the existing low condition. Thus layer i can be
   stored as local R_α-names, lifted canonically to the actual
   earlier prefix. Any changes are at preceding layers,
   which have larger bases, or at clubs. At each larger layer
   at most < θ_i new blocks are added. There are finitely many
   passes, and at most K blocks with at most K internal club
   coordinates each, so all support bounds hold.
3. At each i the earlier decisions at smaller layers still
   hold: those names are kept and their actual prefixes only
   get stronger. Replace stem names by fixed canonical
   representatives as below. This is ordinary dense refinement
   and does not change any name after it has been frozen for
   a pure low-plus-club argument.

For i ≥ 2 there is a ground family of at most θ_i canonical
R_α-names for stems, including top. Indeed fill a partially
valid stem with empty off its supporting low condition. It
can then be written as the range, discarding a dummy value,
of a name for a function from θ_(i−1) into θ_i ∪ {dummy}.
The local low forcing preserves these cardinals, so such
enumerations exist in its extension. Each value uses a
labelled antichain of size at most ω₁ in a poset of that size.
The number of sequences of antichains needed is at most
θ_i^θ_(i−1) = θ_i in L by GCH. Choose one representative
with a fixed lift for each forced equality class. For layer 1
the stems are ground countable subsets of ω₁, at most ω₁
under CH. At each layer the countable tuple of stem names has
at most θ_i possibilities. Side names are unrestricted by
these stem counts.

D is pointwise dense in each actual quotient. Given p in the
quotient, the projections of D-refinements of p are dense
below its projection: first lift any desired prefix condition
and then normalize below the lift. The prefix generic meets
the downward closure of these projections, so one such
D-refinement still projects into the generic. Ground density
alone would not suffice without this lifting argument.

## 3. Intermediate cut: the term projection

Fix 2 ≤ j ≤ m. Over local R_α let Q_α be the clubs followed by
layers m down to j, with the same actual iteration dependencies.
By §2 this is forced to be < θ_j-closed. In L define T_j from
total R_α-names for its conditions, ordered by comparison
forced by the local top. Use a set of representatives of
total terms modulo forced equality, with the club and each
coding support bounded separately as in B_j. Such a set can
be obtained by maximal-antichain mixtures from a fixed
set of names presenting each Q_α. Each descending list of
length < θ_j admits a total lower-bound term at each block
by local closure and the maximum principle. Preserve top
where it was always top. A union of < θ_j many supports at
a retained layer i has size < θ_i, and the club bound stays
≤ K. Thus T_j is < θ_j-closed in L.

There is a complete projection R × T_j → B_j preserving
the low projection. To cover a partially valid local term,
mix it below its local low condition with top off that
branch. To lift a requested extension, mix the requested
local term below the requested stronger low condition and
the old total term off that branch. The result lies below
the old term globally, and under the new low condition it
is the requested term. Use a local maximal antichain
containing that low condition for each mix. The mixed
supports are within the union of the old and requested
supports, while the actual low support is the requested
one. No mixture queries the global low generic.

R is countably closed and θ₂-Knaster in L, by the
countable-support Δ-system lemma under CH and at most
ω₁ possible low assignments on its countable root.
In particular R is θ_j-cc. By Easton's lemma T_j is
< θ_j-distributive over R. Every B_j extension lies
between its own R extension and a further R × T_j
extension, by factoring the complete projection.
Consequently B_j preserves regular θ_j. This use of
Easton's lemma does not claim that T_j is still closed
in the low extension.

## 4. Intermediate cut: the lower quotient chain condition

This is the new step. Build a ground auxiliary poset S_j
of partial assignments of **canonical stem tuples only** on
pairs (α,i) with i < j. At layer i the support bounds are
as in P, and the values are from the fixed stem-tuple
families of §2. Order by extension of the assignment.
The auxiliary poset imposes no side-label tests. It is
used for antichain counting, not as a forcing factor
of P.

In L, S_j is θ_j-Knaster. A condition has support of size
< θ_(j−1), except that for j = 2 its support is countable
and hence < θ₁ as well. Ground GCH gives a θ_j-sized
Δ-system among θ_j distinct supports of these sizes.
If fewer than θ_j different supports occur, regularity
allows a constant-support thinning. The common root has
at most θ_(j−1)^<θ_(j−1) = θ_(j−1) possible assignments
under GCH, counting countable roots by CH at j = 2.
Thin to agreement. Union on compatible pairs respects
each individual support bound. These ground counts do not
assume that θ_i^ω₁ remains small in the low extension.

Since R is θ_j-cc and S_j is θ_j-Knaster, R × S_j is
θ_j-cc in L. Apply the **other** direction of Easton's
lemma to the ground R × S_j and T_j: forcing first
with the < θ_j-closed T_j preserves the θ_j-cc of
R × S_j. Thus in an extension by T_j × R, the ground
S_j is θ_j-cc. To see the product implication explicitly,
in the T_j extension R × S_j is the ordinary product
of the ground posets. A name for an antichain of length
θ_j in S_j over R would give an antichain of that length
in R × S_j by deciding each entry with some R condition.
In particular the chain condition is true in the product
extension with the B_j image. It descends to that B_j
extension: both models preserve θ_j, and an antichain in
a fixed ground poset remains an antichain in outer models.
As every B_j generic can be lifted, B_j forces this ground
S_j θ_j-cc. This argues by interchanging the two ground
product factors, not by assuming distributivity alone
preserves a chain condition.

Work now in L[G_(B_j)]. Suppose two normalized ground
P codes p,z in the actual quotient have compatible S_j
restrictions, obtained by projecting to their omitted
stem tuples. Pick a in G_(B_j) below their retained
projections. Keep its fields literally. Fill in the
omitted layers in their actual local iteration order,
from bigger bases to smaller ones. Where both have an
entry, their stored stem tuples agree. At each internal
coordinate use the same stem and union the two original
side sets. The actual prefix already constructed forces
both side sets admissible for the same evaluated target,
by monotonicity. Their union has the required size and
adds no stem points, so satisfies both old protections.
Off overlap retain the nontrivial entry.

This construction uses finite unions of ground local
names on the ground inputs a,p,z. Each of the finitely
many support unions has its own correct bound. It yields
a ground condition below p,z with projection **exactly a**.
It is allowed to be outside the chosen dense normal form.
Thus equal or compatible S_j signatures always give
compatibility in the actual quotient. A θ_j-long
antichain of normalized quotient conditions would
therefore map to a θ_j-long antichain in ground S_j
in the B_j extension. This is impossible. By §2's
quotient density the actual quotient is θ_j-cc.

Combining §§3–4 shows that P preserves regular θ_j
for every 2 ≤ j ≤ m. For n = 5, j = 3 is the new
test: the retained prefix includes the ω₄ → ω₃ layer,
and the lower signature poset accounts for the two
omitted coding layers without any small-2^ω₁ hypothesis
after low forcing.

## 5. The top stationary cardinal

At μ = K⁺, the club terms are only < K-closed, so §4
does not apply. Use the reviewed safe model and
actual-quotient mechanism instead.

First, the two-field part A preserves θ_i for i ≤ m by
the same term projection for clubs alone (term closure
< K and R is θ₂-cc). Given an A condition, a stronger
ordinary low condition can make a particular target
inactive: choose a fresh block outside its low and club
supports and force a node absent at a fixed countable
level. There are ω₁ possible sequence codes at level ω
in L and a given decided level is countable. The
global index map is injective, so no other kill
coordinate uses the reserved index. When preserving
a specified inactive target, use that target instead.

The safe model selection scales with K. In L,
K^<K = K by GCH. Use a chain of μ elementary models
of size K and diagonal avoidance of the bounded
intersections with other targets to choose a cut
δ = M₀ ∩ μ in the chosen stationary target, with
M₀ closed under < K sequences and K ⊆ M₀.
Include the starting condition, forcing data and any
relevant names. Proposition A's proof now works with
K in place of its original ω₂: the scheduled
< K-closure steps are valid, club names in M₀ have
bounded possible endpoints below δ by the local low
size, inactive coordinates stay top, and appending
δ at the K-stage limit avoids all targets indexed
in M₀ that can be active. Its low-amalgamation
parameter is still countable. The internal local
low conditions belong to M₀ because their posets
have size ω₁ < K and K ⊆ M₀. The local mixing reset
and the union of the countable low fields are
unchanged. This is a master condition for A, using
only low and club fields.

The master condition rules out any cofinal map
K → μ by bounding the values below δ, as in the
reviewed proof. Any smaller cofinal map would give
one on K via a ground surjection, so μ remains
regular. If the chosen target is forced inactive
below the starting low condition, for any name for
a club use internal dense sets deciding points of
that club above each ν < δ. The master condition
forces unboundedly many such points below δ and
hence forces δ into the club. This proves stationarity
for that target in the relevant A cone.

A forces the actual ground P/A quotient μ-cc, by
the reviewed reflection argument with these bounds.
Specifically, put the name for a purported μ-long
normalized antichain into the safe M₀. In the extension
by its master condition M₀[G_A] is elementary and has
no new ordinals. If a member of the ground normal
form D lies in M₀[G_A], its index under a fixed ground
enumeration in M₀ reflects it back to M₀. Pick a member
p of the antichain outside M₀. Its coding support across
the finite layers has size < K. The intersection with
M₀ and all its stem tuples there belong to M₀, since
each canonical family has size ≤ K and M₀ is closed
under shorter sequences. Ground bottom stems are also
internal. By elementarity reflect a member z of the
antichain with those same stems to M₀[G_A], hence to
M₀. All overlap lies in the prescribed internal
support, since z's coding support is a small element
of M₀. Choose a lower element of G_A for both
projections and amalgamate every coding layer in
decreasing order exactly as in §4. This yields a
condition in the actual quotient. The two distinct
antichain members are compatible, a contradiction.
This uses no chain condition on a ground auxiliary
poset transferred through A.

The actual μ-cc quotient preserves regular μ and
stationary sets of μ from A. Active kill coordinates
instead add a closed unbounded set disjoint from
their target by end-extension. Thus in the full P
extension the stationary pattern of the prescribed
family identifies the exact tree node sets.

## 6. The top chain condition and all cofinalities

Ground P has a dense I-Knaster presentation. In L,
an individual normalized block has at most μ codes:
canonical low/club names are counted by μ^K = μ,
using size ≤ K per club and at most K internal
coordinates. Every normalized stem and side tuple
at every layer can be counted with the same bound,
using the fixed label ordinals ≤ μ, local low size
ω₁, and the finite number of layers. For bottom
labels the ordinal bound is θ₂ and the data are
countable ground sets. Choose equivalent name
representatives; the fixed target names are not
variable fields. The block support has size ≤ K.
Ground GCH gives an I-sized Δ-system of supports
and at most μ assignments on its root. Thin to
literal agreement and take unions off the root.
This proves I-cc.

P is countably closed directly: use the local
name lower-bound argument and the separate support
unions for a ground countable chain. Each regular
coding base retains its smaller support bound.
This adds no countable ordinal sequences and
preserves ω₁ and CH. Together with §§3–5 and I-cc
it preserves every ground cardinal. Every ground
regular cardinal stays regular. For any ordinal,
a shorter new cofinal sequence would induce one
in its ground cofinality via a fixed ground
cofinal map, so all cofinalities are preserved.

## 7. Preserving the stage-0 trees

R forces the actual P/R quotient is countably
closed, by the exact-projection argument of #97.
A countable sequence of its individual ground
conditions is ground because R adds no countable
ordinal sequences. The countably closed R has an
element of its generic below the whole ground list
of low projections: the ground set of conditions
either incompatible with one list entry or below
all entries is dense. Fix that common low field
literally and choose local countable suffix lower
bounds. The same separate support calculation
gives a ground lower bound with exactly that
generic projection.

The flattened countable-support Jech product
gives Suslin finite products of the distinct
ground slots by the Jech argument in #97 with the
sequence-tree presentation from #115. The remaining
ground low factors after any finite selection are
countably closed, and so is the actual suffix over
R by the preceding argument. These preserve those
finite products. All claims refer to ordinary
Jech trees with the fixed extension order.

## 8. The rest of the finite construction

For a fixed n, interpret the canonical data over
H = L_I = H_I^L as in #113. Use the least diamond
sequence on μ ∩ cof(K) and the least code W_ξ ⊆ μ
of each ordinal ξ < I. Define each stationary set
one at a time by the correct diamond guesses of
W_ξ. Distinct ordinal codes give bounded pairwise
intersections. Define all coding families and the
tree bijection there, and use the same injective
node index θ₁·(ω·α+n_slot)+γ below I. The full family
indexed by I is not required as an element of H.
The largest individual payloads, bijections and
fixed almost-disjoint families have hereditary
L-size at most μ, so H sees the needed objects.
Put the block ordinal tag into the top payload
of the reserved slot before defining the forcing.
Each additional almost-disjoint layer decodes by
bounded intersection. Membership in the target
eventually adds protection, and nonmembership
permits arbitrarily high fresh points, since
fewer than the regular base cardinal many
bounded intersections are bounded. Each block's
local generic is obtained by exact coordinate
projection.

After stage 0, I^ω = I, since there are no new
countable ordinal sequences and it held in L.
The finite-support iteration in #112 now runs
for length I. Its proof uses regular I, the
nice-name bound I^ω = I, the unused finite-product
Suslin property, and σ-centered real payload
coding. It makes no other use of I = ω₄.
It provides every real with a scheduled block
and actual witnesses, preserves the stationary
pattern by ccc, and forces c = I. Each block
packs the countably many final subsets of ω₁
and switch witnesses into one subset of ω₁ and
then codes it by a real exactly as in #112.

Use #113's valid-code guard with n uncountable
cardinal labels and its alignment test at those
n labels. When c ≥ ℵ_n, a genuine labelled L-level
of height c+ω exists and each valid one contains
the correct L_I. Read the fixed ground data over
L_I. The certificate now contains a real coding
the ω₁ payload, followed by the finite sequence
of bounded-intersection decoding steps through
μ. For fixed n this is a finite second-order
matrix over real labels. The single ambient club
challenge still tests every negative stationarity
claim and can be moved to the leading universal
set-of-reals block by Lemma 23. The two-sided
pattern fixes each tree at a given block and the
incompatible switches give the same injection
of reals into block indices. Conjoin the Π²₁
census lower bound c ≥ ℵ_n. The forcing realization
above is a candidate relative-consistency proof
for that explicit sentence at ZFC strength.

This specifies one argument parameterized by
finite n. Continuum ℵ_ω is impossible in ZFC:
if c had countable cofinality, König’s theorem
would give c^ω > c, whereas (2^ω)^ω = 2^ω.
The intermediate
cut, finite normalization, and top master
argument should be reviewed before promoting
the finite result. Source and queue statuses
are left for a later reviewed integration.

## 8a. The sentence σ⁽ⁿ⁾ written out

*Added 2026-12-01 as FIX D of the
[J36 referee report](reports/J36-finite-aleph-quotient.md). This is
presentation only: it writes down the sentence §8 describes, following
#113 §4 clause by clause. No step of the argument changes. The #112 and
#113 notes stay ℵ₄-specific and are not edited.*

Fix a finite n ≥ 4. Write θ₁, …, θ_n for the first n uncountable
cardinals of L, and K = θ_(n−2), μ = θ_(n−1), I = θ_n. (At n = 4 these
are #113's κ₁, κ, μ, I.)

**Ground data over H = L_I**, each chosen H-least as in #113 §2:

- an almost-disjoint family ⟨a_ξ : ξ < θ₁⟩ of infinite subsets of ω;
- for 1 ≤ i ≤ n−2, a family ⟨B⁽ⁱ⁾_η : η < θ_(i+1)⟩ of unbounded
  subsets of θ_i with pairwise bounded intersections (so the last is
  a μ-sequence of subsets of K);
- the least ◇-sequence on μ ∩ cof(K), the least code W_ξ ⊆ μ of each
  ξ < I, and S_ξ = {δ ∈ μ ∩ cof(K) : D(δ) = W_ξ ∩ δ};
- the node index ξ(α,k,γ) = θ₁·(ω·α+k)+γ, a bijection
  I × ω × θ₁ → I, and #113's tree-order bijection.

**Decoding chain.** A real R gives X₁ = {ξ < θ₁ : R ∩ a_ξ finite}, and
for 1 ≤ i ≤ n−2,
X_(i+1) = {η < θ_(i+1) : X_i ∩ B⁽ⁱ⁾_η bounded in θ_i}.
That is one finite-intersection step and n−2 bounded-intersection
steps, ending at X_(n−1) ⊆ μ. Each step is a fixed first-order
formula over the labels with membership in the previous set
substituted in, so for fixed n the whole chain is one fixed formula
with only number and real quantifiers.

**The sentence.**
```
σ⁽ⁿ⁾ :≡ ∀U ∀J ∀x ∃s ∀D [
    Valid_n(U) → (Align_n(U,J) ∧ Payload_n(U,x,s) ∧ Meets_n(U,s,D))
]
```

- **Valid_n(U)** is #113 §3's guard with "the fourth uncountable
  cardinal is present as an ordinal label" replaced by "the n-th
  uncountable cardinal is present as an ordinal label". As in #113 §3
  (with #115 FIX C(i)), a valid U collapses to some L_λ with λ > I, its
  first n uncountable cardinal labels are the true θ₁, …, θ_n of L, and
  it contains the same H = L_I. All data above are read over that H.
- **Align_n(U,J)** says that J does not code an ambient injection from
  θ_j into θ_(j−1), for each 1 ≤ j ≤ n (θ₀ = ω). Universal J forces
  θ_j = ω_j by induction on j.
- **Payload_n(U,x,s)**: s is a finite tuple coding a real partner y and
  a payload real R. Decoding R through the chain gives the tagged
  subset of θ₁ (each local bottom set and a switch witness for every
  k < ω), then the n−2 higher decodings up to subsets of μ. The
  slot-zero tag must equal W_α for some ordinal label α < I; this α is
  the block, and if no α matches, Payload_n fails. Read each tree
  T_(α,k) from the marked nodes and the tree-order bijection. Check that
  the positive clubs are clubs in μ disjoint from their targets
  S_(ξ(α,k,γ)), γ ∈ T_(α,k), and that the switch witness specializes
  T_(α,k) for k ∈ Δ(x∗y) and is a cofinal branch for k ∉ Δ(x∗y).
  "Cofinal branch" is #113 §4's test: linearly ordered and unbounded in
  height ω₁, so an uncountable chain, which no specialising map into ω
  can be injective on. (Added 2026-12-05 after J38 "Outside 1", which
  asked that the upper bound not rely on an unstated height-ω₁
  assumption; #113 §4 already states the test.)
- **Meets_n(U,s,D)**: read D on labels below μ as a subset of μ. If it
  is a club, it meets S_(ξ(α,k,γ)) for every k and every unmarked
  node γ.

Lemma 23 moves ∃s ∀D into a single leading universal set-of-reals
block exactly as in #113 §4, so σ⁽ⁿ⁾ is Π²₁. The route to c = ℵ_n is

  σ⁽ⁿ⁾ ∧ ¬(c ≤ ℵ_(n−1)),

where c ≤ ℵ_(n−1) is the Σ²₁ census of Corollary 2(1), so the conjunct
is Π²₁. ZFC ⊢ σ⁽ⁿ⁾ → c ≤ ℵ_n is #113 §5 with I = ω_n: the marked set at
each (α,k) is the same for every certificate, opposite switches on one
tree cannot coexist, so the least certifying block injects ℝ into I.

**Stage 1 for general n (generalized #112).** The finite-support ccc
iteration of #112 runs for length I = ω_n. It uses only: I regular,
I^ω = I (true after stage 0, which adds no countable sequences),
iterand labels from a ground set of size ℵ₁, preservation of the
stage-0 cardinals (§§5–6), and, for club survival, that μ is regular
and ≥ ω₂. Each block packs its countably many subsets of θ₁ and its
switch witnesses into one subset of θ₁ and codes it by a real. With
these, every valid U reads the same H, alignment passes, payloads
decode by upward absoluteness of bounded and unbounded intersection at
each preserved regular θ_i, and stationarity survives ccc. So the
model satisfies σ⁽ⁿ⁾ and c = ℵ_n.

Status: proved on paper, refereed once (J36, a Claude thread, 0 FAILS).
