# J2 stage-1 iteration and real payloads

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Date: 2026-12-01. New paper proof for review. The stage-1 result below
is conditional on the stage-0 hypotheses listed here.

## 1. Inputs and exact scope

Main baseline `ae94b878bdf42af9c526ebff3cfb0691aacb2c1e`.
The stage-0 target is PR #97 at `4beb8346351376c89327a8c0810686aee933ecc6`,
note blob `71c27a53ecc21f8d2fb946806a4a2c317509932c`. Read it together
with CH-PRICE-BOTH-SIDES.md §§5j–5l and the reviewed cardinal-preservation
result from #96. The proof uses the stage-0 conclusions of #97 as
hypotheses; this pass does not independently referee them.

Work in the stage-0 extension M. Put I = ω₄. Assume:

- ω₁ through ω₄ are the corresponding constructible cardinals.
  Stage 0 adds no countable ordinal sequences over L. In particular
  I^ω = I in M, since it holds in L by GCH.
- There are I blocks indexed by α < I, each of countably many slots
  T_(α,n). The trees are normal splitting ω₁-trees, given by fixed
  node codes and order, and every finite levelwise product of
  distinct slots is Suslin in M.
- Each block has the fixed stage-0 bottom sets, which decode its
  node markers and positive kill clubs. The ambient stationary
  pattern on the designated ground family matches those markers.

The model construction below takes place over M. It uses no global
MA bookkeeping. FFZ's switch and almost-disjoint-code pattern is the
comparison source: [September 2012 preprint, §2, pp. 9–10](https://www.dmg.tuwien.ac.at/zdomskyy/coding_ma_final_2012.pdf#page=9).
For the specialist theorem on finite partial specializing functions,
see [Baumgartner's theorem in Krueger's tutorial, slide 163](https://sites.dmi.uns.ac.rs/settop/2022/slides/YSTW_slides_Kruger.pdf#page=163).
The specializing functions used here give distinct values to
distinct comparable nodes.

## 2. Preservation when a slot is used

Call a slot unused until its own switch substep. Keep any finite
product U of distinct unused slots Suslin. The empty product is
the trivial forcing. For finite nonempty products the synchronized
levelwise tree is dense in the forcing product, by normality.
In particular its ccc is equivalent to that of the forcing product.

**Branch switch.** Let T be the selected slot. Before switching it,
T × U is ccc by the invariant. Forcing with T is ccc and adds a
cofinal branch, by the dense sets of nodes of height at least
each ξ < ω₁. The product lemma gives that T forces U is ccc.
The levelwise product U remains normal and splitting. A cofinal
branch through it would yield an uncountable antichain by taking
off-branch successors at cofinally many splitting points. Thus
U stays Suslin.

**Specialization switch.** Before the step, U forces T is ccc by
the same product lemma. U itself is ccc, so ω₁ is preserved, and
the splitting argument shows that T is Aronszajn in the U
extension. Baumgartner's theorem there gives ccc of the finite
partial specializing forcing B(T). The poset B(T) is unchanged
by U: its conditions and order concern finite sets of old nodes
and their fixed order. Hence U × B(T) is ccc, and B(T) forces U
ccc. In particular B(T) alone is ccc and adds a total specializing
map T → ω, by the dense requirements to include individual
nodes. The same splitting argument keeps U Suslin.

**Cohen and payload substeps.** Cohen forcing and the ordinary
almost-disjoint coding forcing used below are σ-centered.
The product of a σ-centered forcing with a ccc poset is ccc:
among uncountably many pairs, thin to one centered piece in
the first coordinate and then choose a compatible pair in the
second. Thus these substeps preserve each U.

The choice of switch is allowed to be a name. The selected slot
at each switch coordinate is a fixed ground slot, and in every
extension at that coordinate exactly one of the two arguments
above applies. There is no generic-dependent choice of which
slots count as unused.

## 3. Finite-support limits and long iteration

Use one block at each outer stage α < I. Its substeps add a
Cohen real, switch T_(α,n) for each n < ω in order, and add an
almost-disjoint code. Flatten this into a single finite-support
iteration of length (`ω + 1`)·I = I; the Cohen step followed by
countably many switches still occupies order type ω, followed
by one code step. Every proper prefix has length less than I.
In particular no support convention changes at a block boundary.

For the preservation induction, fix a finite product U of slots
whose switch coordinates are at or after the given prefix. It is
a poset on fixed old nodes. The successor argument in §2 proves
that the prefix forces the next iterand is ccc and preserves U.
At a limit λ, for any ω₁-family in P_λ × U apply the finite
Δ-system lemma to the iteration supports. Choose β < λ beyond
the finite root. In P_β × U the restricted family has a compatible
pair by the induction hypothesis, with repetitions treated as
automatically compatible. Below a common prefix and a common U
condition, unite the disjoint tails beyond β. At each tail
coordinate the stronger earlier restriction still forces the
original condition valid, so the union is a common extension.
This proves ccc of P_λ × U. The same argument with empty U
proves ccc of the iteration, including its endpoint. For
nonempty U the product lemma and the no-branch argument of §2
give the Suslin invariant at the limit. This handles the limit
of the countable switching substeps as well as outer limits.

An earlier switched tree need not remain Suslin. Its branch
or specializing map remains an appropriate witness in all later
ccc extensions. In particular ω₁ stays regular so the branch
retains order type ω₁.

## 4. Scheduling every real and getting the continuum

All iterands have a presentation on a subset of a fixed ground
set of size ω₁: tree nodes, finite specializing functions,
finite almost-disjoint conditions, or finite Cohen conditions.
Even when the order or the choice of iterand is named, the
individual condition labels are drawn from this set. For a
prefix of length λ the conditions whose finitely many labels
are decided by their earlier restrictions form a dense
presentation of size at most max(|λ|, ω₁). Prove density by
induction: at a successor strengthen the prefix to decide the
last label and then use the earlier dense presentation, and
at a limit a finite support is already bounded. Each nice
real name consists of countably many such conditions. Thus
each prefix has at most I^ω = I nice real names, also at the
full length. Nice names and their supports are counted in M.

Fix beforehand a schedule of pairs (β,i) ∈ I × I, with each pair
appearing unboundedly often. For example take a bijection from I
onto I × I × I and drop the last coordinate. At the beginning
of outer stage β list all the nice names for reals from that
prefix, using at most I indices. At stage α consult its
scheduled pair if β ≤ α and the index occurs in that list.
Otherwise use a fixed real. The schedule, the list of nice
names at each prefix, and the iteration itself are all chosen
in M from one fixed well-order of M, so every stage's choice
is defined in M from earlier data. *(Made explicit after the
#115 referee report, FIX B; it was implicit and changes
nothing.)* Call the evaluated real x. Add a
fresh Cohen real y at the first substep, then switch the current
block according to Δ(x∗y) as in §5k. This requires only earlier
names and the real just added in the same block.

Any real in the final model has a nice name. Its countably
many supporting coordinates are bounded below I by regularity,
so it appears in the list of some block prefix. A later
scheduled occurrence processes it. Its partner is new over
that prefix and over the model just before the Cohen substep.
This works for reals added by the certificate coding substeps,
too. Each stage adds a distinct Cohen real, giving at least I
reals. The nice-name count gives at most I. The ccc preserves
cardinals, so the final model has c = I = ω₄.

## 5. Real certificates in the resulting model

After the countably many switches of α, the sequence of their
witnesses exists in the extension just before its code substep:
it is the interpretation of the sequence of witness names
from the block iteration. Pack the block's countably many
bottom sets and witness graphs or branch node sets into one
subset E of ω₁ using fixed ordinal pairing. Use the fixed
constructible almost-disjoint family of ω₁ infinite subsets of ω
to code E by a real R. The forcing conditions have a finite
initial stem and a finite protected subfamily indexed by E.
Equal stems are compatible by unioning protected sets, giving
σ-centeredness. For η ∈ E, adding η to the protected set is
dense. For η ∉ E, arbitrarily high points can be added from
its almost-disjoint set while avoiding the finitely many
protected ones. Thus R decodes E by finite intersection on
the protected indices and infinite intersection on the others.
No application of MA is needed for this particular payload.

For an ordinal block field, one can reserve a tag in the stage-0
local payload for a fixed canonical constructible subset of μ
coding a well-order of type α, for each α < I = μ⁺. Such a set
exists for each α because |α| ≤ μ in L. Insert it under a tag
disjoint from the tree/club tags, at a fixed slot, before fixing
the local Z names. The stage-0 arguments are uniform in those
names. This permits the same real coding chain to carry the
block tag as well as the trees, clubs and switch witnesses.
The local decoding and this extra tag can be specified by
ordinal data independently of any choice of real labels.

After any ccc forcing over the stage-0 model, its positive
kill clubs remain clubs, and every stage-0 stationary subset
of regular μ stays stationary. For the latter, bound the
possible chosen club points above each ordinal by a countable
maximal antichain in the ground of the ccc step; limit closure
points of those bounds form a ground club contained in the
named club. Apply this to the whole stage-1 iteration. The
positive and negative stationarity tests therefore have the
required meaning in the final model. Boundedness and finiteness
of the decoded intersections of fixed sets remain absolute.

## 6. What remains for the source theorem

The result of this pass is a conditional stage-1 existence
proof with actual real payloads and c = ω₄. It also shows how a
specified block can supply a real certificate without assuming
the full FFZ MA iteration. The stage-0 proofs in #97 and this
new proof await independent review.

For a `Π²₁` sentence, one still needs to pin the canonical
stage-0 families, tags and tree order, and prove that every
valid labelled L-level in the §5j guard reads exactly those
objects. In particular, a family indexed by I cannot simply
be assumed to belong to L_I. One needs a definition coherent
on the relevant initial segment, or a separately justified
constructible presentation available in every required guard.
When that is supplied, the proposed syntax is to check decoded
markers, clubs, and switches by quantification over real
labels, leave the missing-node test as a universal ambient
club challenge, and apply Lemma 23. The two-sided stationarity
test would pin a tree at each block, so incompatibility of a
cofinal branch with a specializing map would then give the
usual injection of reals into block indices. This syntax and
arbitrary-model argument are separate from existence of the
actual payloads checked here.

No source or queue status is upgraded in this pass.
