# A countable bundle for the aleph-omega successor problem

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Date: 2026-12-01. New paper proof of a bounded coding result.
The continuum result at aleph_(omega+1) remains open in this pass.

Baseline main: `a951b7c4e6d5cd5685deb868b022b58532ad13c3`.
Inputs: change #113
at `21271c45`, guard note blob `bd331280`, and
change #117
at `aadd89c4`, finite-layer note blob `8cba7bf0`. Use the
persistent-side stem order from the latter and the real-labelled
constructible structure from the former. The present construction
is for one old payload, with no tree or club forcing attached to it.

## 1. Statement

In a ground V of ZFC + GCH, write θ_i = ω_i for 1 ≤ i < ω,
μ = sup_i θ_i and I = μ⁺. Fix A ⊆ μ in V. There is a forcing
P * Q such that:

- P is countably closed, preserves all cardinals and cofinalities,
  and has a dense suborder of size at most I.
- Q is σ-centered of size at most θ₁. In the extension there is
  a real reconstructing A by the fixed ground almost-disjoint
  families at all finite levels.
- If V has the same indicated cardinals as L, the families can
  be chosen canonically in L. The countable recoding relation
  admits a unique decoding transcript over the real-labelled
  constructible codes of #113, with only a universal
  set-of-reals challenge in a certificate test.

The forcing applies to one arbitrary old A, including a non-L A
if the relevant hypotheses hold in V. It does not construct
I independent certificates over a common forcing extension.

In the final extension by P * Q, CH holds: V ⊨ GCH, P is
countably closed, so it adds no reals, and Q is ccc of size ℵ₁. So this is a coding result, not a
continuum result at ℵ_(ω+1). The transcript and certificate
clauses of the third bullet and of §5 are syntax for a later
model with c ≥ ℵ_(ω+1); they are vacuous in this one.
(Added 2026-12-03, J37 FIX A.)

## 2. A bundle of finite cascades

For each finite i ≥ 1, fix a family (B_(i,η) : η < θ_(i+1))
of unbounded subsets of θ_i with pairwise bounded intersections.
These exist by GCH: send the nodes of the binary θ_i-tree
bijectively to θ_i and use the distinct branches. Their lengths
give unbounded sets, and a common initial segment has size
less than regular θ_i. Likewise fix an almost-disjoint family
(a_ξ : ξ < θ₁) of infinite subsets of ω.

For each m ≥ 1 let A_m = A ∩ θ_(m+1). Over V make a finite
cascade C_m with bases θ_m, θ_(m−1), …, θ₁ in that order. The
first target set is A_m. At the next step the target is the
previous generic stem union. At base θ_i a condition consists
of a stem s ⊆ θ_i and a side set of protected indices from
the target, both of size < θ_i. It end-extends the stem,
enlarges the side set, and avoids all previously protected
B_(i,η) at new stem points, as in #117. Denote the generic
union at base θ_i by X_(m,i), with X_(m,m+1) = A_m.

In its local extension each step is < θ_i-closed and all
preceding steps are < θ_i-closed over V. For a descending
sequence of length < θ_i take unions of the fields. Regularity
of θ_i bounds their sizes. End-extension retains every old
protection. The finite prefix closure follows by successively
taking prefix bounds and naming the later bounds by the maximum
principle. In particular θ_i is still regular when the step is
taken. For each η in the target it is dense to protect it.
For each η outside the target, intersections with the old
protected sets form fewer than θ_i bounded pieces. Their union
is bounded in regular θ_i, so there are arbitrarily high fresh
points in B_(i,η) to add. Thus
```
η ∈ X_(m,i+1)  iff  X_(m,i) ∩ B_(i,η) is bounded in θ_i.
```
This concerns the interpreted local generic; the boundedness
test for these fixed ordinal sets remains true in further
extensions with the same ordinals.

Take the ground full-support product P = ∏_(1≤m<ω) C_m.
Its projection onto each cascade is complete. P is
countably closed by local countable closure and coordinatewise
bounds. This adds no countable ordinal sequences.

### Ground forms and size

Within a fixed cascade, strengthen to decide the two fields
at each layer to ground ordinal data, starting from the
lowest layer and moving up. Before layer i its strictly higher
local prefix is < θ_i-closed, so any ordinal tuple of size
< θ_i can be decided to a ground tuple below the current
prefix. Deciding a higher layer later strengthens the actual
prefix of all already decided fields and keeps those fields
valid. There are finitely many layers in each slice. Ground
choice performs these refinements simultaneously in all
slices, since the product has full support. This gives
a dense suborder of ground forms. Each cascade has at most
θ_(m+1) such forms by GCH: it has finitely many fields,
each coded by a subset of size at most θ_m of an ordinal
at most θ_(m+1), with a fixed check-name convention. Hence
the product of those dense presentations has size at most
μ^ω = I. The equality follows from GCH at μ and König's theorem:
(μ^ω) ≤ (2^μ)^ω = I, and μ^ω > μ since cf(μ)=ω.

## 3. Preservation at every finite cut

Fix finite j ≥ 2. Let T_j be the product retaining the prefix
at bases ≥ θ_j in each slice, with trivial factor for m < j.
It is < θ_j-closed by the local name argument and full-support
product closure. The restriction P → T_j is onto with exact
lifting: strengthen the retained prefix in each slice and
keep the old omitted suffix names. This is the actual ground
suborder with its names, rather than a newly computed product
in the upper-prefix extension.

In a T_j extension, the normalized ground forms are dense in
the actual quotient. For a ground p with restriction in the
generic, the restrictions of its normalized refinements are
dense below its restriction, by combining exact lifting
with ground normalization. The generic therefore contains
the restriction of some such refinement.

An omitted stem signature records the entire sequence of
ground stems, for slots (m,i) with i≤m and i<j, including empty
stems. There are countably many slots. The family of all the
ground signatures has size at most (θ_(j−1))^ω = θ_(j−1) in V,
by GCH and the stem sizes at each of the finitely many possible
bases. This is still a bound by the same ordinal in the
T_j extension, using the old enumeration. In particular it
is strictly below the still-regular θ_j.

Any two normalized quotient conditions with equal signatures
are compatible there. Take a single a in the prefix generic
below both restrictions. Keep a literally and fill in the
omitted fields in decreasing order of base in each slice.
At a shared stem, union the original two side sets.
The common actual earlier prefix forces both side sets
admissible for the same evaluated target, including when
that target is a generic from the layer just constructed.
Adding no new stem points meets both avoidance clauses.
The resulting common extension is a ground condition,
obtained by ground operations on p, z and a. Its projection
is exactly a. Thus it witnesses compatibility in the actual
quotient. Counting only first stems does not require either
side set to be small enough to have a short global code.

Consequently T_j forces the actual quotient θ_j-cc.
Both factors preserve regular θ_j, so P preserves it. This
argument applies to each finite j≥2. It also shows why the
single-payload result needs no transfer of a chain condition
through the upper forcing: the *set of signatures* already
has size strictly below the desired bound, since there are
only countably many slots.

## 4. The singular and its successor

Ground countable closure gives preservation of ω₁.
Preserving all finite θ_j preserves their supremum μ as a
cardinal. Ground noncardinals still have their old bijections.
The ground size I also survives. Otherwise I would have
cardinality μ in the P extension. As P adds no countable
ordinal sequences, the ground bijection I ↔ μ^ω still
enumerates that same full power. A collapse would then give
μ^ω = μ, contrary to König's theorem and cf(μ)=ω in the
extension. Therefore I remains μ⁺ and remains regular.

Since P has a dense suborder of size at most I, it has the
I⁺ chain condition and preserves all cardinals and regular
cofinalities at or above I⁺. Every ground regular cardinal
now stays regular. Ground cofinal maps bound possible
cofinalities from above, and a shorter new cofinal sequence
would produce a shorter sequence cofinal in the corresponding
preserved regular cardinal. Thus all cofinalities are preserved.

This is a preservation proof for the bundle. It makes no
I chain-condition claim for P itself.

## 5. Real coding and the countable decoding syntax

In the P extension pack the whole list (X_(m,1) : 1≤m<ω)
into one Y ⊆ θ₁ by a fixed ordinal pairing. Apply the usual
finite-stem almost-disjoint forcing with the family a_ξ and
with protected indices in Y. It has size at most θ₁ and is
σ-centered by grouping equal finite stems. Density gives a
real r with finite intersection with a_ξ exactly for ξ∈Y.
The ccc step preserves all cardinals and cofinalities.
Recover the bottom slice sets, then use the displayed
bounded-intersection recurrence in each slice to obtain
A_m. Their union is A. If the underlying families are chosen
in L and V has the same cardinals, no new arbitrary family
parameter enters this decoding.

For a fixed formula in which the slice number can vary, one
cannot expand a different length of quantifier formula
in each slice. A universal transcript avoids this issue.
Assume a valid real-labelled L structure U supplies the
ordinal labels. Use one set of reals K for the tagged graph
of all the sets X_(m,i) at 1≤i≤m+1. The predicate
Transcript(U,r,K) has only number and real quantifiers:
type each label by its ordinal range, check the base row
against the finite-intersection predicate on r, and test
every adjacent row by the bounded-intersection biconditional
over labels. The finite recurrence in each slice implies
existence and uniqueness of the total transcript (using
the usual set operations on the labelled domains).
Consequently a desired second-order test on its decoded
payload can be imposed by
```
∀K (Transcript(U,r,K) → Test(U,r,K)).
```
A false certificate cannot avoid the test through a bogus
transcript because the actual transcript is among the
challenges. If the test also has a universally quantified
ambient club parameter, pair that parameter with K.
The Lemma 23 normal form from #113 still moves the combined
challenge across the existential real certificate, with
no existential set-of-reals quantifier introduced.

For the structure itself, use the level/satisfaction guard
from #113, ask for a real sequence of labels of all finite
uncountable L cardinals, their supremum, and the next
L cardinal. The test for each successive cardinal uses
represented function graphs as in #113. The sequence of
labels is countable and can be coded by one real; it is not
a sequence of the ordinal elements themselves. For a valid
U in the range c≥ℵ_(ω+1), collapse gives L_λ with |λ|=c and
λ≥c≥ω_(ω+1)^L. The true L cardinals and noncardinal
bijections below I are recognized correctly because
H_I^L = L_I contains those witnesses. I itself is present
by the guard requirement. Thus one may read all the L-least
families over the represented L_I. Each family, and a
countable sequence of them, has hereditary size at most μ.
In a cardinal-preserving model of the intended size a
nonvacuous valid code is obtained by labelling L_(c+ω), as
in #113. Universal alignment challenges at finite cardinals
and for I versus μ give the usual correct ambient
identifications; equality at μ follows by supremum.

As a separate logical point, c≤μ has a Σ²₁ census: exhibit
a countable cover of the reals by sets Y_n of size ≤ℵ_n.
For each Y_n supply a well-order and, recursively for
each proper initial segment, a separate witness of the
one-lower size bound, down to real-coded countable
enumerations. Pack the orders in one existential set of
reals by tagging n and the finite path of real endpoints.
The formula tests the recurrence at each finite path of
length at most n (coded by a single real), well-foundedness
by real-coded descending sequences, and countability by
real-coded enumerations. Induction on each n gives the
bound, and AC supplies these witnesses when c≤μ. Thus
c≥ℵ_(ω+1) is Π²₁; the lower bound is not the obstacle.
No upper-bound certificate system is proved by these
logical observations.

## 6. The open stationarity and coding interface

For comparison the finite construction uses a ground
regular host immediately below the target continuum.
Its club witnesses have size at most that host, and
its fixed stationary family has one index for each
independently switched tree node. A literal substitution
of μ for the finite host fails. At a limit ordinal of
countable cofinality, every unbounded set has a strictly
increasing cofinal ω-subsequence, which is already closed
below the ordinal. Thus a subset of μ is stationary
exactly when it contains a tail. Any two stationary
subsets have stationary intersection. These are not the
almost-disjoint stationary targets used by #113 or #117.

Distributing the original *distinct-index* stationary
targets over countably many smaller L hosts also fails
the cardinal count. For each ρ<μ, the family of all
constructible subsets of ρ has size at most some finite
successor θ_j<μ by GCH. Even using all smaller ordinal
hosts together provides only μ distinct pairs of a
host and target. The unchanged injection for I separate
tree slots and their node positions cannot land there.
This argument does not rule out using patterns across
many hosts to encode more data.

Moving the host up to I avoids that cardinal count, but
a club in regular I has size I. An arbitrary such witness
cannot be packed by just splitting it into countably many
ordinal fragments of sizes bounded by μ: their union
has size at most μ. One would instead need a suitable
compressed representation of each required club, or a
different marker with witnesses of size at most μ.

A direct adjacent almost-disjoint step with singular base
μ also needs a different order. For an explicit obstruction
to the regular-base proof, use as labels the branches of
the tree of finite sequences with entry i chosen below θ_i.
The node set has size μ; send successive finite levels
to disjoint bounded sets of ordinals tending to μ. Its
branches give I many countable cofinal subsets of μ with
pairwise finite intersections. The branch count is at most
μ^ω=I and greater than μ by applying König to a cofinal
sequence of strictly smaller cardinals and their successors.
Fix a branch b and for each k a different branch b_k
agreeing with b through level k and diverging at the next
one. The corresponding sets B_(b_k) together cover B_b.
If the target contains all b_k but omits b, a condition
which protects this countable side set cannot add a fresh
point of B_b. Thus the usual unbounded-intersection
criterion fails for this natural family and the regular
persistent-side rule with countable protection. The
bounded-intersection density argument depended on
regularity of the base.

[Jensen-style coding uses additional infrastructure at
singular cardinals](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/5223EF000CC3FDA7C98A37DFF441432F/S0022481200018879a.pdf/div-class-title-a-combinatorial-forcing-for-coding-the-universe-by-a-real-when-there-are-no-sharps-div.pdf#page=3),
such as scales, in the class coding construction of
Shelah and Stanley (JSL 60, 1995; arXiv math/9311204;
J37 FIX B). A class forcing producing V=L[r] is not the
required stage here (it gives CH). The point of considering
such techniques would be a *local* replacement for the
singular compression step with the required preservation
and coherent certificate definitions; no such replacement
is claimed here.

The bounded result in §§1–5 shows that local payloads of
size μ and countable decoding depth can be handled. The
next proof obligation is a marker system for I many
blocks with appropriate witnesses of size μ, or an
I-to-μ compression theorem for the actual witnesses that
can be used across the blocks. Such a theorem would also
need global cardinal, stationarity and unused-tree
preservation. This pass leaves those points open.
