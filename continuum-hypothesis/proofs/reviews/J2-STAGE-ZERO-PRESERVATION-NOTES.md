# J2 stage-0 stationary patterns and Suslin trees

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Date: 2026-12-01. This is a new paper argument for independent review.
It concerns the specified ground-L persistent-side mixed-support forcing
and the ordinary Jech-tree presentation identified below.

## 1. Inputs and scope

Baseline main: `ac3f468918ceffd238179d7247b4e39d7c13480e`.
Retain the definition of P and its four supports from the
[cardinal preservation note](J2-FULL-CARDINAL-PRESERVATION-NOTES.md)
and [independent audit](J2-FULL-CARDINAL-PRESERVATION-INDEPENDENT-REVIEW.md)
(author blob `3e9826bb`, audit blob `55039110`). Write
`κ = ω₂^L`, `μ = ω₃^L` and `I = ω₄^L`.
A is the low-plus-club restriction, and R is the low restriction.
Use the [safe-endpoint argument](J2-SAFE-ENDPOINT-SELECTION-NOTES.md)
(blob `ea2df33e`, Lemmas S/L and Proposition A) and
[actual coding quotient](J2-CODING-QUOTIENT-NOTES.md)
(blob `88aa827f`, Theorem Q and its independent review).
Every local Z-name is fixed before defining P. The stationary family is
ground stationary in `cof(κ) ∩ μ` with pairwise nonstationary
intersections. The target index map is globally injective, and an index
assigned to a node is activated exactly when the associated low tree
contains that node. All cardinal identifications below use the reviewed
cardinal theorem.

The intended source is CH-PRICE-BOTH-SIDES.md, §§5l–5p (baseline blob
`ada5bea4`). The stage-0 statements here do not review the later
length-`I` ccc iteration or its bookkeeping.

## 2. The exact stationary pattern for the family

**Proposition S.** For a fixed target `S_ρ` in the family, the full
forcing P makes `S_ρ` nonstationary if its designated coordinate
is active. It preserves `S_ρ` if its designated coordinate is
inactive. The same preservation conclusion holds when no coordinate
is assigned to `ρ`.

**Proof of preservation in A.** Start with any A condition p whose
low part forces the `ρ` coordinate inactive. In the no-coordinate
case there is no restriction. Take an A-name for a club in `μ`
forced to be a club by p. If necessary, mix with the name for `μ`
off p to use a total club name `Ĉ`.

Apply safe model selection to this *specified* stationary set and
include p, `Ĉ`, and all forcing data in M. In detail, at a
cofinality-`κ` point of the closure club of the model chain,
the enumeration and entry-stage maps identify the indices in M
with an initial segment of the enumeration. The diagonal intersection
of clubs disjoint from `S_ρ ∩ S_β`, for the indices `β ≠ ρ`,
allows the cut to be chosen in `S_ρ`. Obtain a size-`κ` model
M closed under shorter sequences, with `κ ⊆ M` and
`δ = M ∩ μ ∈ S_ρ`, avoiding every other target indexed in M.

Proposition A supplies an `(M,A)`-generic condition q below p.
Its proof uses only the inactivity of the one designated coordinate
and safety against the other targets at the final endpoint. With no
coordinate for `ρ`, every scheduled coordinate is already among
those other targets, so the same proof applies. No new high or
bottom field participates in this master construction.

For each `ν < δ`, `ν ∈ M`. The open dense set of A conditions
forcing some ordinal above `ν` into `Ĉ` is in M.
A generic containing q meets it in M. Elementarity puts a
corresponding ordinal witness in M, so in `δ`. Thus q forces
`Ĉ ∩ δ` unbounded in `δ`, and forces `δ ∈ Ĉ` by closedness.
This works below any p on the inactive cone and for any name for a
club, proving preservation in A.

For a designated coordinate, the ground low forcing has dense
decisions of the individual node's membership. The section over a
low decision is the relevant cone, and the conclusion therefore
applies to every generic in which the node is absent.

**Passage to P.** By Theorem Q, the *actual* quotient of P over A is
`μ`-cc, in an A extension in which `μ` is regular. A
`μ`-cc forcing preserves stationary subsets of regular `μ`.
For the applicable club argument, in the cone forcing a club,
bound below `μ` all possible least club points above each
`ν < μ`, using a maximal antichain. Limit closure points of
these ground bounds form a club contained in the named club.
This gives preservation of the inactive targets in the full P
extension. It also shows that a subsequent ccc iteration would
preserve this stationary pattern.

**Active case.** Restriction to one local low-plus-club block is a
complete projection of A by coordinatewise replacement. In its
local extension, a fixed active club coordinate has dense
extensions with maximum above any prescribed ordinal below
`μ`, by appending a successor. Its generic union is therefore
unbounded. End-extension makes the union closed below `μ`:
any proposed limit point below `μ` lies below the maximum
of a generic member, which fixes that initial segment. The
union avoids `S_ρ` and remains a club disjoint from it in every
further extension. This proves both directions of Proposition S.

In particular, for the source's node indices,
```
γ ∈ T_(α,n)  iff  S_(ξ(α,n,γ)) is nonstationary in the stage-0 extension.
```
This conclusion concerns the prescribed family, with its retained
intersection and index hypotheses.

## 3. The actual quotient over the low product

**Lemma R-closure.** R forces the actual ground-coded quotient
`P/G_R` to be countably closed.

First, the low restriction is onto and has exact lifting:
strengthen the low field and keep every local suffix name.
Validity and order hold by forcing monotonicity. Likewise the
section given by trivial suffix names gives every low condition.

Work in an R extension and let `(p_m : m < ω)` be a descending
sequence of elements of the raw quotient. Each `p_m` is an
individual ground P code. Ground countable closure of R adds no
countable sequences of ordinals, so a fixed ground well-order of P
shows that the entire sequence of conditions is ground. Write
`r_m = p_m ↾ R`. There is a single ground condition a in
`G_R` below every `r_m`. Indeed, in L the conditions which
are incompatible with some `r_m` or extend all `r_m`
are dense: starting from any condition, recursively take a common
extension with the next `r_m` whenever possible. At a failure
one has an incompatible condition, and an infinite success has
a lower bound by countable closure. The generic meets the dense
set in the second alternative, because all `r_m` are in it.

Now fix the low field literally to a. Under each `a_α` the
local suffix names of the `p_m` form a descending sequence.
The local iteration-closure argument from the cardinal preservation
note gives a name below `a_α` for a common club/high/bottom suffix
lower bound, keeping top in every field unused throughout. Choose
these names in L from the sequence and a. Club support is at most
`κ`, high support is strictly below `κ`, and bottom support is
countable, using the same support unions as Theorem Countable.
The resulting ground P condition extends every `p_m` and
its low projection is exactly `a ∈ G_R`. This proves raw
quotient closure. Passing to a forcing-equivalent presentation
uses this countably closed raw poset as the forcing.

This argument is specific to the low restriction. It does not
infer closure from a complete projection alone or require the
coding quotient over A to be countably closed.

## 4. Stage-0 Suslin preservation for ordinary Jech factors

Take the local low block to be the ground countable product of
ordinary Jech posets for its countably many independent tree slots.
Use a fixed ground coding of the countable initial trees by
countable ordinal data. R then flattens to the ground countable-support
product over the individual slots. This is the source's countable
Jech-tree product presentation. The conclusion below is conditional
on that presentation, rather than on size and closure of a generic
unspecified low block.

**Which Jech forcing (added 2026-12-01, FIX A of the
[#115 report](reports/J2-ALEPH4-CHAIN-PR97-112-113.md)).** Each tree
slot uses the version of Jech's forcing whose conditions are countable
normal subtrees of `(ω^{<ω₁})^L` of successor height, ordered by
end-extension. The tree order is then literally extension of sequences,
fixed in advance and independent of the generic. This is the reading
that the coherent-certificate guard
([#113](J2-COHERENT-CERTIFICATE-GUARD-NOTES.md) §2) needs: it recovers
each tree's order through the L-least bijection `(ω^{<ω₁})^L ↔ κ₁`.
Every argument in this section works unchanged in this presentation:
at a limit, the union of the selected nodes is the new top node, and
for normality add countably many branch-unions, one through each node.
The safe-endpoint "dense absent-node decisions" are unchanged too. With
the version of Jech's forcing whose nodes are countable ordinals, the
tree order would be generic and #113's fixed-order reading would be
wrong.

Here are the two Suslin-preservation facts used. Countably closed
forcing preserves any ground normal Suslin tree. One proof chooses
a countable elementary model M, a name for a maximal antichain and
`δ = M ∩ ω₁`. For each node t on level δ, `t` is
M-generic for the ground tree poset since maximal antichains in M are
countable and lie in M. Enumerate these level nodes and recursively
strengthen the forcing condition inside M so that for each t an
ancestor is forced into the named antichain. To do this at each
step, the tree nodes extending some forced antichain member under
some extension of the current forcing condition form a dense tree
set in M. Use genericity of t and elementarity to select the
ancestor and strengthening in M. A countable lower bound then
forces all branches through level δ to meet the antichain below δ,
so no higher node belongs to it. This prevents uncountable
antichains. A cofinal branch in a normal splitting tree would
produce an uncountable antichain using off-branch successors,
so it is also excluded.

The Jech poset generates a Suslin tree T, and its iteration with
forcing by T has a countably closed dense presentation: pairs of
a countable initial tree and a selected node on its top level.
For a descending countable sequence, join the selected nodes to
one branch at the new top level and add countably many other
top nodes to keep the tree normal. This is the standard Jech
argument, as presented in [Hoffelner, Lemma 2.7 and the discussion of Jech products](https://www.uni-muenster.de/IVV5WS/WebHop/user/hoffelne/WO%20and%20Pi%5E1_3%20Uniformization.pdf#page=5).
It implies that if S is a ground Suslin tree then S remains
Suslin after adding T and forcing with T. Hence the finite
levelwise product of S and T is Suslin: it is densely represented
by the product of the tree forcings, which is ccc because
T forces S ccc, and a cofinal product branch would project to
a cofinal branch through T in the model before forcing with T.

Now factor R into any finite set of slots and the remaining
ground product. The finite factors may be iterated one at a
time: prior factors are countably closed and add no new countable
ordinal codes, so the next copy of the ordinary Jech poset is
unchanged. Apply the preceding argument inductively to get a
Suslin levelwise product of the selected trees. The remaining
ground low product stays countably closed because the finite
part added no countable sequences of its ground conditions.
It therefore preserves that product. Finally apply Lemma R-closure
and countably closed preservation to the actual suffix of P.
Thus each finite product of distinct tree slots, in particular each
individual tree, is Suslin after stage 0.

No preservation under the intended later ccc iteration is
inferred from this argument.

## 5. A local stage-0 coding choice

For a bounded check on the encoding, fix in L injective tagged
maps into μ for node markers `(0,γ)` and club entries
`(1,γ,ν)`, with `γ < ω₁`, `ν < μ`. They may be chosen
canonically in L. For block α and tree slot n take the fixed
local low/club name for
```
Z_(α,n) = {tag(0,γ): γ ∈ T_(α,n)}
          ∪ {tag(1,γ,ν): γ ∈ T_(α,n), ν ∈ C_(α,n,γ)}.
```
Here C is the union in the active kill coordinate. The block
index α is a separate proposed certificate field. This choice
satisfies the exact local-name hypothesis used in the reviewed
forcing results. It introduces no interblock generic parameter.

For either persistent-side coding step at regular base θ
(`θ = κ` or `θ = ω₁`), the generic stem union X decodes
membership of a label η by bounded intersection with its almost
disjoint set. If η belongs to the target, adding η to the side
is dense and all later new stem points avoid its set. If η is
outside the target, the side excludes η, and for any old side
set the union of its intersections with the set for η is
bounded in θ. This uses regularity and side size less than θ.
There is therefore an allowed fresh point above the current
stem and any prescribed bound, so the intersection is unbounded.
These arguments take place in the actual local prefix extension,
where the relevant base cardinal remains regular by local
closure. Projection onto the whole local block is complete by
coordinatewise replacement, so the high and bottom generics
needed here are the actual local generics of P. Later passage
to the full extension preserves the boundedness and unboundedness
of the fixed decoded ordinal sets.

Thus each bottom set of ordinals locally decodes its high
set, the tagged Z, the node markers and the corresponding
club witnesses. Proposition S supplies the ambient negative
stationarity statements for nodes absent from the marked tree.
This gives the positive witnesses and negative tests at stage 0
for the proposed tree marker format. It does not establish one
uniform `Π²₁` certificate for all later reals, or the
correctness of an ordinal-label guard in arbitrary models.

## 6. Remaining source obligations

These arguments provide the stationary pattern and the stage-0
tree independence for the stated presentation, as well as one
explicit choice of local names for the tree/club payloads.
They await an independent proof audit. The next source step is
to verify the length-`ω₄` finite-support iteration against
these exact stage-0 trees, including preservation of unused
finite products, the scheduling of real names and both switch
forcings, and the final real coding and projective syntax.
Cardinal preservation and the stage-0 results here do not
settle those later claims. Lemma L₄ as stated in the source
and Theorem 28 retain their existing status pending audited
integration. No source or queue entries were changed.
