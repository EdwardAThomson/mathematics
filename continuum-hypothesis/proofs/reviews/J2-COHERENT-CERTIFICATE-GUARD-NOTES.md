# J2 coherent constructible guard and the aleph-four sentence

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Date: 2026-12-01. New paper proof for review. The satisfaction and
upper-bound argument is in ZFC. The realization argument uses the
stage-0 and stage-1 paper proofs, which await independent review.

## 1. Inputs

Main baseline `ae94b878bdf42af9c526ebff3cfb0691aacb2c1e`.
Read CH-PRICE-BOTH-SIDES.md §§5j–5l, including Lemma 23 and the
constructible-code guard. The forcing dependencies are #96
(cardinal preservation), #97 at `4beb8346` (stage-0 note blob
`71c27a53`), and #112 at `d164b4ab` (stage-1 note blob
`b1244543`). This pass instantiates the retained template with
explicit constructible data. It does not independently referee
either new forcing proof or assert that FFZ's original iteration
itself works at ω₄.

Write `κ_j = ω_j^L` for `1 ≤ j ≤ 4`, `κ_0 = ω`,
`κ = κ₂`, `μ = κ₃`, and `I = κ₄`. The two background
constructibility facts used below are condensation and the
canonical well-order of L, whose restriction is first-order
definable over each uncountable regular initial level of L.
For the latter convention see
[the discussion preceding Lemma 7.3 in *Simplest possible*](https://www.ub.edu/saifia/publications/simplest.pdf#page=32).
For diamond on a stationary subset of a successor in L, see
[Rinot, *Jensen's diamond principle and its relatives*, Theorem 1.2](https://www.assafrinot.com/files/jensendiamond.pdf#page=3).

## 2. A fixed local definition of every ground object

Work in L and put H = L_I. By condensation, H is H_I^L.
For the inclusion from right to left, choose a constructible
elementary hull of size less than I in a sufficiently large
L-level, containing the transitive closure of the given object
pointwise. Condensation collapses it to an L-level of size
less than I, and the collapse fixes the given object.
The other inclusion follows from the size bound on L-levels
below I and transitivity. All tests below are fixed first-order
formulas interpreted in H with the three smaller uncountable
cardinals as parameters. Use the canonical well-order of H
for the least choices.

### Ordinal tags and stationary sets

Fix H-least bijections for the required finite ordinal tuple
spaces of sizes ω₁, κ and μ, using disjoint tags for the different
tuple types. For each ξ < I, let W_ξ ⊆ μ be the H-least code
for a well-order of type ξ on a subset of μ. Encode both its
field and binary relation with the fixed pairing and distinct
tags. The empty field codes 0. Field tags also disambiguate
one-point orders.

Existence and the well-order type test are correct in H. In L,
each ξ < μ⁺ admits such a code and an isomorphism to ξ, and each
code and each such isomorphism has hereditary size at most μ.
In particular the test can use an actual isomorphism in H to ξ
and needs no satisfaction claim about external well-foundedness.
Distinct ordinals have distinct W codes.

Let E = μ ∩ cof(κ), computed in L. H contains the cofinal maps
needed to define E correctly: for ordinals below μ, their
domains, graphs and ranges have hereditary size at most μ.
E is stationary in μ, so Jensen's theorem gives ◇_E in L.
Choose the H-least sequence D that guesses each subset of μ
stationarily often along E. H contains the sequence, every
constructible subset of μ, and every constructible club of μ.
It therefore recognizes the correct diamond property in L
by quantifying over those subsets and clubs.

For ξ < I define the individual target by
```
S_ξ = {δ ∈ E : D(δ) = W_ξ ∩ δ}.
```
This set belongs to H and is stationary in L. If ξ ≠ ζ then
above the first ordinal where W_ξ and W_ζ differ no δ belongs
to both S_ξ and S_ζ. Their intersection is bounded, so the
family meets the pairwise nonstationary intersection hypothesis
of stage 0. This procedure defines one S_ξ at a time in H.
It does not use a length-I sequence as an element of H.

Use the indexing map
```
ξ(α,n,γ) = κ₁ · (ω · α + n) + γ
           for α < I, n < ω, γ < κ₁ .
```
The intervals indexed by ω·α+n are disjoint, and the map lands
below I since each displayed ordinal has cardinal at most μ
in L. The relevant ordinal operations are calculated in H
by ordinal recursion, whose witnesses at these inputs
have hereditary size at most μ. Use this same map in the
activation rule and in the certificate. The available
stationary family and injective index map are exactly the
inputs required by the safe-endpoint and quotient arguments.

### Node order, pairing, and coding families

Choose the H-least bijection between the constructible
`ω^{<κ₁}` and κ₁. The full sequence space and the bijection
have hereditary size κ₁ in L, by CH. H contains every
constructible sequence of the specified lengths. The fixed
extension order on these sequences therefore translates by
the same ground bijection in every code. Use this bijection
to code the ordinary Jech tree nodes in stage 0. There are no
new countable ordinal sequences at that stage.

Choose the H-least almost-disjoint families of the lengths
used in the forcing: a κ₁-sequence of infinite subsets of ω,
a κ-sequence of unbounded subsets of κ₁ with pairwise bounded
intersections, and a μ-sequence of unbounded subsets of κ with
pairwise bounded intersections. All exist in L: for regular
base θ in {ω, κ₁, κ}, GCH gives `|2^{<θ}| = θ` and
`2^θ = θ⁺`. Code branches by a fixed bijection from the binary
node set to θ. Each branch has θ many nodes and is unbounded;
the common nodes of two distinct branches have size less
than θ and hence have bounded images. At θ = ω this gives
finite intersections. The candidate sequences and witnesses
needed for the family tests have hereditary size at most μ,
and the tests on the sequences are absolute to H. Thus H
chooses actual L families, with no free real parameters.

The pairing maps, tree order, and all three families are
fixed before forcing. For each local tree slot, choose its
stage-0 Z-name for the tagged node set and kill-club payload
of #97. At slot zero add W_α under a third tag for the block
index. All three tags can occupy disjoint pieces of μ, by
the fixed tuple maps. These are local names for subsets of μ,
as required by the forcing proof. The data used to choose the
names are ground objects or names from the specified local
low-plus-club prefix.

## 3. Recovering the same H in every valid code

Use a set of reals U to code an extensional membership
relation on all reals as labels, plus the level relation and
satisfaction tables. Check well-foundedness by forbidding
real-coded descending ω-sequences. In ZFC every sequence
of reals of length ω is coded by one real, so this is genuine
well-foundedness. The collapse is transitive. Require that
its level relation follows the empty, successor definability
and limit union rules, indexed by all its ordinals. At a
successor, require both that every described subset occurs
as a label and that every label on the new level is such a
subset, using formula numbers and finite label tuples.
Check Tarski recursion on the represented levels, with
quantifier steps ranging over labels in that level. Require
each element to occur at some level and require the fourth
uncountable cardinal to be present as an ordinal label, as
computed using function graphs in the structure. These are
all tests with quantifiers over numbers and reals.

Induction on the collapsed ordinals gives the actual
constructible levels at all represented stages. Since every
label is on one of those levels, the collapsed structure is
L_λ for its ordinal height λ. Here λ is a limit ordinal: a
successor height would contradict the requirement that every
element occurs at some level. And λ > I strictly, because the
guard requires I, the fourth uncountable cardinal, to be
present as a label. (Also `|L_λ| = |λ| = c` in the ambient
universe.) *(Wording corrected after the #115 referee report,
FIX C(i); the earlier text said "λ ≥ c ≥ I". The argument is
unchanged.)* All constructible bijections
witnessing that ordinals below I are noncardinals in L
belong to H. True L cardinals cannot have spurious bijections
inside L_λ. Thus the four uncountable cardinal labels are
the true κ₁ through κ₄. In particular every valid code in
this range contains the ordinal label for I and has a level
relation and satisfaction table for the very same H = L_I.

A valid code exists in this range: label L_(c+ω), where c
is its ambient initial ordinal, by all reals, and add its
actual hierarchy and satisfaction relations. The same
argument reads the right κ_j there. In a cardinal-preserving
forcing extension of L, c = ℵ₄ for the intended model and the
alignment test below succeeds on every valid U.

Read each definition of §2 over the represented H, not over
the entire L_λ. Applying a fixed first-order interpretation
to the represented copy uses only label quantifiers.
In particular §2's least diamond sequence is chosen using
constructible subsets and clubs in H. The stationarity
challenges for certificates in §4 instead use ambient clubs.
The definitions agree on actual ordinal arguments across
all valid codes even though their label reals vary.

## 4. The sentence and its quantifier form

Write Align(U,J) for the condition that the set of reals J
does not code an ambient injection from any κ_j into κ_(j−1),
for 1 ≤ j ≤ 4. Function, totality and injectivity are checked
on ordinal labels. Quantifying universally over J enforces
κ_j = ω_j by induction when the true κ_j are represented,
since no κ_j can exceed the ambient ω_j.

For each real x ask for a finite tuple s coding a real partner
y and a payload real R. Decode R by the fixed real almost-disjoint
family using finite intersections. The resulting tagged subset
of κ₁ specifies each local bottom set and a switch witness
for every n < ω. From each bottom set decode a subset of κ
and then a subset of μ, using bounded intersection with the
fixed families. Check the slot-zero ordinal tag against W_α
for one ordinal label α < I. Read each tree from the marked
nodes and its order from the fixed constructible sequence
bijection. Check the positive clubs and require that the
decoded switch witness specializes the tree or is a cofinal
branch, as required by Δ(x∗y) in §5k. For a branch the test
is linearly ordered and unbounded in height κ₁. The fixed
sequence coding reads height as the length of the node.

For a set of reals D, interpret its restriction to labels
below μ as a subset of μ. If this restriction is a club,
require it to meet S_(ξ(α,n,γ)) for every n and every unmarked
node code γ. All actual ambient clubs can be represented
this way, including nonconstructible clubs. The positive
clubs come from the payload and their closure, unboundedness
and disjointness use only the ordinal labels. Boundedness
and finiteness tests in the three decoding steps use only
label or number quantifiers. Neither a decoded subset nor
an auxiliary satisfaction relation needs an existential
set-of-reals quantifier.

The matrix, including validity, alignment and the tests,
has the form
```
∀U ∀J ∀x ∃s ∀D [
    Valid(U) → (Align(U,J) ∧ Payload(U,x,s) ∧ Meets(U,s,D))
].
```
Here the unique block α can be recovered inside the second-order
matrix from the fixed ordinal tag; if the tag is absent or matches
no α, Payload fails. Thus the block index is fixed by s
independently of D. The remaining matrix is second-order over
the number and real sorts. For each fixed U,J,x, if every s
fails for some D, choice on the reals gives one real-indexed
family of such counterexamples. A single set of reals F codes
this family via tuple tags, and its section at s substitutes
for D. This is Lemma 23. The result begins with only universal
set-of-reals quantifiers, followed by a second-order matrix,
so it is Π²₁.

## 5. Upper bound and conditional realization

For the upper bound work in any ZFC model of the sentence.
If c < ℵ₄ the bound is immediate. Otherwise take a genuine
valid U as in §3. Every alignment challenge must pass,
so κ₁ through κ₄ are the ambient cardinals. For each x the
Lemma 23 equivalence supplies a single s working for every
club challenge D. At a fixed block α, positive and negative
tests force precisely the same node set for each slot across
all certificates. Indeed, a marked node supplies a club
disjoint from its stationary target, while an unmarked node
requires the target to meet every club. The constructible
node order is fixed, too. If different x shared a block,
their x∗y patterns would differ on some input bit and hence
require opposite switches on one slot. A cofinal branch in
a tree of height ω₁ and a specializing map into ω cannot
coexist, since the map is injective on the branch. Assigning
each x its least admissible α injects the reals into I, so
c ≤ ℵ₄. Conjoin c ≥ ℵ₄, the Π²₁ negation of the Σ²₁ census
for c ≤ ℵ₃ (Corollary 2). The census uses a well-order of the
reals and finitely many levels of separately supplied
well-orders of its proper initial segments, terminating
in real-coded countable enumerations. All those auxiliary
relations pack into one existential set of reals. The
conjunction is still Π²₁ and implies c = ℵ₄ in ZFC.

For realization, instantiate the stage-0 template with §2's
data and the stated Jech presentation. With the conclusions
of #97, each block supplies its tagged bottom data, its
target stationarity pattern, and a family of trees with
Suslin finite products. Apply #112. Its dedicated real code
for each scheduled x contains the required block data and
actual switch witnesses. Its ccc preserves the target
stationarity pattern and cardinals. Every valid U then reads
the same H data, every alignment challenge passes, and the
actual payload works against every ambient club challenge.
The final continuum is ℵ₄ by the schedule and nice-name count.
Thus the combined papers give a candidate relative-consistency
proof over ZFC for this explicitly specified sentence.

This pass supplies the coherent guard, the arbitrary-model
upper bound, and the link from the scheduled payloads to
the sentence. The new stage-0 and stage-1 arguments and
their application to these particular canonical definitions
still need independent review. The original source and
queue entries retain their existing statuses.
