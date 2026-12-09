# Independent audit of J2 full cardinal preservation

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Date: 2026-12-01.

**Overall verdict: all eight items hold for the precise ground-`L`
persistent-side mixed-support template.** The new proof gives preservation
of `ω₂` and ground countable closure. With the reviewed `ω₃` preservation
and ground `ω₄` chain condition, it gives preservation of all ground
cardinals and ordinal cofinalities, no new reals, and CH. This is a paper
audit. The intended source application has additional obligations.

## Frozen target and inputs

- PR #94 head: `b2acdde21f20c76a3b0ec94a3d6a77d53b5e221b`.
- Author note: [J2-FULL-CARDINAL-PRESERVATION-NOTES.md](J2-FULL-CARDINAL-PRESERVATION-NOTES.md),
  blob `3e9826bb04571c349152643d1da56cf70d2a7a5e`.
- Audit brief, blob
  `ffbf550ac232f440bc956bc5716d7f1dff992876`.
- Both blobs were checked at the PR head and against their contents on
  main. The frozen mathematical inputs were read at
  `1578644c761ab73e9d167647c5ccc3ed372f3c5e`. I checked the four pinned
  blobs in §1: normalization `a0935320`, corrected safe-endpoint
  selection `ea2df33e`, coding quotient `88aa827f`, and its review
  `fb3b774e`. Also consulted the safe-endpoint review `48d83cc4`,
  the first two repair notes for the persistent-side order and support
  convention, and §§5m–5p of CH-PRICE-BOTH-SIDES.md at that revision.
- External references checked: [Unger, Definition 2.8 and the projection
  observation immediately after it, p. 5](https://www.math.cmu.edu/~sunger/Revised-MoreonCF.pdf#page=5)
  and [Levine, Definition 6.6.2, Propositions/Lemmas 6.6.4–5 and 6.6.10,
  and Theorem 6.6.8](https://home.mathematik.uni-freiburg.de/maxwell/coursenotes-settheoryandindependenceproofs.pdf#page=99).
  The projection and support checks are given below. The FFZ source
  construction and its preservation results were not re-audited.

## Verdicts

| Item | Target | Verdict | Reason |
|---|---|---|---|
| 1 | Local closure | HOLDS | Each new club endpoint has small cofinality, and the coding bounds preserve the fixed side-set requirements. |
| 2 | Term closure | HOLDS | Names are chosen locally, and the two support bounds survive the relevant ground unions. |
| 3 | Complete projection | HOLDS | Mixing over a local antichain gives both coverage and lifting, preserving the low projection. |
| 4 | Easton and the intermediate extension | HOLDS | Ground term closure gives distributivity over the same low generic for every B extension. |
| 5 | Actual bottom quotient | HOLDS | Normalization is dense in the quotient, and CH in the B extension suffices for thinning. |
| 6 | Exact ground amalgam | HOLDS | The pairwise union gives a ground condition with projection exactly the chosen member of the lower generic. |
| 7 | Ground countable closure | HOLDS | Local name bounds respect the four support unions. |
| 8 | All cardinals and cofinalities | HOLDS | The factorizations refer to the same forcing and together cover every cardinal range. |

## 1. Local closure — HOLDS

The local low forcing has size `ω₁ < κ`, so it preserves regular `κ`
and `μ`. It also preserves cofinality `κ` at each individual ground
target point. In particular a shorter new cofinal map would have at most
`ω₁` possible values per argument, and their ground union could not
be cofinal at a point of ground cofinality `κ`.

For a nonempty descending end-extension sequence of length `λ < κ`,
the closed bounded conditions have maxima when nonempty. If their union
has no maximum, the old maxima are cofinal in its supremum, which
therefore has cofinality at most `|λ| < κ`. It is below `μ` by regularity
and outside the target. Appending it closes the union: every earlier
limit below this supremum is already covered by a member of the
end-extension chain. Empty coordinates can remain top. All active
targets still refer to this one local low generic. The local product's
fixed index set has size at most `κ`, so these operations respect its
support.

In the subsequent high forcing, `κ` is still regular. A stem union
end-extends each old stem, and any new point relative to an old stem
appears in a later member and satisfies the old avoidance clause.
The side sets are subsets of the same interpreted `Z`, so their union
is admissible and has size less than `κ`. Apply this coordinatewise
to the full countable high product. For the two-step local post-low
iteration, take a club lower bound first and use the maximum principle
below it for the high lower-bound name. A high component that was
always top can retain its syntactic top name.

## 2. Ground term closure — HOLDS

A set presentation can be fixed before building the product. For each
block choose a set of names presenting the elements of the fixed
`R_α`-name `Q_α`, including the top and a set of representatives of the
iteration names. In any total name one can locally refine to a maximal
antichain deciding which name from that set it equals. Mix the selected
names on that antichain. The possible antichains and selections form
a set, so one can choose representatives modulo equality forced by
`1_Rα`, retaining distinguished top components. This is a presentation
up to forcing equivalence, which is all the projection requires.

A ground list of length `λ < κ` gives a local forced descending list at
each block. The maximum principle supplies a total lower-bound name
from §2's closure argument. If a component had no support throughout
the list, the same argument uses top there. The high support union is
strictly less than `κ` by ground regularity. The kill support union
has size at most `κ`. In particular, even if a club tuple is expressed
in a presentation with up to `κ` internal indices per involved block,
there are at most `κ · κ = κ` such indices in total. Representatives
can carry the same prescribed supports. There is no coordinatewise
strengthening of the low forcing in this construction.

## 3. Complete projection — HOLDS

Locally, a club condition followed by a high name is an element of the
ordinary post-low iteration `Q_α`. Association with the three-field
presentation is via the finite-iteration regrouping. For coverage of
a requested condition, extend its partially valid post-low name to
a total name by mixing it below its local low condition and using top
off that branch. When lifting a stronger requested condition below
an image, replace top on the off-branch pieces by the entire old
total term. Below the designated local low condition the requested
post term extends the old one. Off that branch it is equal to the old
one. The resulting name is therefore below the old term globally
and is forced equal to the requested term on the designated branch.
Canonical aliases preserve these inequalities in the forcing preorder.

Only the union of the old and requested kill or high fields can become
nontrivial. These finite unions retain the separate two support bounds.
The new low coordinate is exactly the one requested, and all mixes
are over individual `R_α` antichains. The map preserves the top and
order and lifts every extension below an image. Further, composing
with restriction to the low fields gives the first product projection.
Thus the product generic and its B image give the same R generic
(upward closure of their low projections).

## 4. Easton and the intermediate extension — HOLDS

Work first in `L`. A `κ`-family of distinct countable supports can
be thinned by the generalized Δ-system lemma, since smaller cardinal
powers for countable subsets are bounded by `(ω₁)^ω = ω₁ < κ` under CH.
If there are fewer than `κ` distinct supports, regularity gives a
`κ`-family with the same support instead. The root has at most
`ω₁` low assignments, so thinning to equality there gives the
Knaster property. The countable union of low supports and their
local lower bounds gives ground countable closure.

Easton's lemma applies at regular `κ`: ground `κ`-cc of R and
ground closure of T for descending sequences of length less than
`κ` give distributivity of the ground T for fewer than `κ` dense
sets in the R extension. For any B-generic, the lifting property
allows a further generic extension by the quotient of the product
projection. In that upper model the R generic is the same as the
one induced by B, by item 3. Any short ordinal sequence newly added
over that R extension by B would persist in the upper model,
contradicting distributivity. Thus B adds no such sequence over R.
R preserves regular `κ` by its chain condition, and preserves
`ω₁` and the reals by countable closure. B accordingly preserves
regular `κ`, does not add countable ordinal sequences over `L`,
and retains CH and `ω₁`. This reasoning uses distributivity in
the extension and ground closure in the application of the lemma.

## 5. Actual bottom quotient — HOLDS

The restriction from P to B lifts a strengthening by retaining the
original bottom names. They remain valid under the stronger local
prefix, and their bottom support is unchanged. A B condition with
the trivial bottom fields gives an exact section as a set map.

Given a ground `p` in the raw quotient, work below its B projection.
For any lower B condition, first lift it below `p`, then normalize
using Theorem N in `L`. Thus projections of normalized refinements
are dense below the original projection. The generic meets their
downward closure, and upward closure puts the projection of the
normalized refinement in the generic. This proves pointwise quotient
density with the actual order.

Do the thinning in `L[G_B]`. The regularity of `κ` and CH proved in
item 4 yield a `κ`-sized Δ-system of the countable bottom supports,
or a constant-support family in the repeated-support case. A counted
tuple consists only of the first stems at countably many pairs of a
root block and internal index. By CH it has at most `ω₁` possible
values, regardless of `2^(ω₁)`. In particular it is the count of
countable subsets of `ω₁` and countable tuples thereof. Thin to matching
stems, with the empty representation inserted as needed, and apply
item 6 to each pair. This proves the claimed Knaster property on the
normalized dense suborder. The chain condition transfers to the
whole quotient and its completion by density.

## 6. Exact ground amalgam — HOLDS

For two selected conditions `p,z`, directedness gives a lower
`a ∈ G_B` for both B projections. Each is an individual ground
condition. Fix the B fields of the new condition literally to `a`.
On an overlap coordinate use the matching ground stem and the union
of the two original countable side sets. Each inclusion into
`X_α,n` was forced by its original local prefix. The common stronger
local prefix in `a` still forces both, for the same evaluated
`X_α,n`. With no added stem points, both old avoidance requirements
hold. Off overlap keep the single nontrivial entry. These check-name
operations on the three ground inputs give an individual member
of the ground P. Its bottom support is countable and all other
supports come from `a`. Its projection is exactly `a ∈ G_B`.
No choice of a new family of names in the extension or strengthening
outside the generic is used.

The B quotient being `κ`-cc now rules out any new cofinal map into
the still-regular `κ` from a smaller ordinal. This preserves
regular `κ` in the full extension.

## 7. Ground countable closure — HOLDS

The four-step local iteration is countably closed by iterating the
name-bound construction. The local low factor is countably
closed, the local post-low clubs and high codings are countably
closed in the low extension, and their iteration preserves
`ω₁`. The same stem and side union argument then works on countable
bottom tuples in the local prefix extension, since the interpreted
high generic union is fixed there. At each step the lower bound
for the prefix forces a descending sequence of names. Choose a
name for its lower bound there. When a field was top throughout,
the top name itself is an available lower bound and can be kept.
The local choice can be made without consulting any other block.

The ground countable list of P conditions has countable unions of
low and bottom supports, a union of at most `κ` kill coordinates,
and strictly less than `κ` high support. Choose local lower bounds
simultaneously by ground choice on the union of the block supports,
using top elsewhere. No inactive field needs to be added. This yields
one ground P lower bound. Deciding the digits or entries of a
countable ordinal sequence and taking a lower bound proves the stated
no-new-reals, `ω₁` preservation and CH consequences. This is a ground
closure argument for P itself.

## 8. Theorem Cardinal — HOLDS for the stated template

The identity of the forcing in the three arguments matters. The
normalization note defines the same local `R * C * H * D` order, with
fixed local `Z` names, persistent sides, separate mixed supports and
bounded internal kill indexing. The safe-endpoint and quotient notes
retain the stationary family in `cof(κ) ∩ μ` with pairwise
nonstationary intersections, globally injective kill indexing and
Jech-tree data for dense absent-node decisions. PR #94 retains those
hypotheses for this part. The exact lower projection used there
deletes both coding fields. The new B projection deletes only the
bottom field. Both are restrictions of the same P.

For `μ`, the reviewed A master-condition argument rules out a
cofinal map from `κ` by bounding its values below the selected
model cut. A shorter putative map also reduces to one from `κ`,
using a ground surjection onto its domain. The reviewed actual
`P/G_A` `μ` chain condition then preserves regular `μ`. This
does not depend on an alleged transfer of the free shadow's chain
condition. The prior ground `I`-Knaster argument uses the normalized
block codes and ground GCH on the Δ-system root, and implies
`I`-cc of this same P. At regular `I`, that chain condition
preserves cardinals at and above `I`, including singular cardinals,
and ground regular cardinals in that range remain regular. For a
singular ground cardinal above `I`, its preservation also follows
from preservation of the unbounded ground successor cardinals below
it. Below `I`, items 4–7 cover `ω₁` and `κ`, and the earlier
factorization covers `μ`. The ground bijections for noncardinals
persist, giving the stated aleph identifications.

Finally, fix an increasing ground cofinal map of length `τ` into
an ordinal of ground cofinality `τ`. A shorter new cofinal sequence
would give a shorter cofinal sequence in `τ` by taking the first
ground-map indices bounding its entries. This contradicts the
preserved regularity of `τ`. Finite and countable cofinalities
are immediate. The fixed ground maps prevent cofinalities from
increasing. This proves the full preservation claim with the
reviewed A/quotient and normalization dependencies.

## Remaining obligations

The audit establishes cardinal and cofinality preservation for the
specified template with its retained hypotheses. It does not supply
the intended source-specific lifted `Z_α,n` and decoded certificate,
preservation of the required stationary sets through the full
construction, or the Suslin-tree preservation argument through the
intended subsequent iteration. In particular cardinal preservation
does not prove stationarity or tree preservation. The gap between
this template and the original syntactic `O(E,p)` formulation is
not discharged here. Lemma L₄ and Theorem 28 stay conditional.
No changes to the author note, source note, queue or claim register
are part of this audit.
