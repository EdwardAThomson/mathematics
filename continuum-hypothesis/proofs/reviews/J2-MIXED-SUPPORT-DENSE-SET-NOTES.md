# J2 mixed-support dense-set repair: second bounded pass

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Started 2026-11-30. Main baseline is
`8e92f1d052eb8eb04bd10f516d479369961a340a`, after PR #74's J5 repairs.
The first-pass notes are frozen at
`9fc053bf5bd2f7a67f1a172bf132f20756e06062` on
`codex/j2-amalgamation-repair-notes`. This is an incremental record of the
new weaker dense-set attempt, not a completed repair of L4 or Theorem 28.
Jensen remains paused; J1, J3 and other queue work are outside scope.

## Baseline check

Read the current source/checklist and compared them with `43ed909`.
PR #74 adds explicit constructible-structure guards, payload tests and
preservation/bookkeeping arguments for the aleph-two/aleph-three routes.
It does not supply the higher-cardinal internal amalgamation missing from
Section 5p. These J5 repairs are context, not a new audit performed here.

The current aleph-two/aleph-three formula guards and FFZ applications do
not define the lifted high block's Z-name or supply its dense canonical
normalization. The actual high kill/coding paragraphs in Sections 5m-5p
retain the earlier unresolved obligations. The first-pass J2 report and
the September 11, 2012
[FFZ preprint](https://www.dmg.tuwien.ac.at/zdomskyy/coding_ma_final_2012.pdf),
Section 2, remain the comparison sources. No corrected journal version or
additional preservation theorem is assumed here.

## 1. An explicit normalized template and its limits

All construction in this section is in L. Put kappa=omega2 and
mu=kappa+=omega3. Each block alpha has a low poset R_alpha of size <kappa
(the countable Jech-tree block). Let C_alpha be its R_alpha-name for the
stated product of club-shooting coordinates on mu. Each active coordinate
is closed bounded in mu minus a fixed stationary target contained in
cof(kappa), and its order is end-extension. A kill condition has at most
kappa active coordinates. A coordinate not selected by the low generic
is trivial.

Let Z_alpha be a FIXED R_alpha*C_alpha-name for a subset of mu. The note
intends this to code the block's trees, tags and kill clubs. This pass does
not invent a new Z-name or prove that the intended encoding has every
required property. The compatibility lemmas below hold for any fixed such
name; an application must specify which name is used.

Use the first-pass persistent-side coding order Q_lambda(B,Z): a condition
is (s,S) with |s|,|S|<lambda, s subset lambda, S subset Z. Extension
end-extends the stem, enlarges the side set, and adds no stem point from
any previously protected B_eta. The high order has lambda=kappa and
unbounded pairwise-bounded-intersection B_eta subset kappa, eta<mu.
The bottom order has lambda=omega1, a corresponding ground family
A_xi subset omega1, xi<kappa, and coded set X_alpha equal to the union of
the high stems. Countably many internal m-coordinates can be included in
each block throughout; they do not alter the finite-union arguments.

The block iteration is

```
R_alpha * C_alpha * Q_high(Z_alpha) * Q_bottom(X_alpha).
```

The global support bounds are countable for low and bottom data,
<kappa for high coding, and <=kappa for individual kill coordinates.
Every name is local to its block.

**Normal-form assumption N, not established for the original P0 in this
pass.** Work with a dense presentation in which:

1. each club entry is an R_alpha-name;
2. each high coding pair (s,S) is an R_alpha-name, independent of the
   subsequent club generic, although its admissibility S subset Z_alpha
   is forced using the club condition;
3. each bottom pair consists of ground-model ordinal data, although its
   side-set admissibility is forced using the preceding high condition;
4. the allowed R_alpha-names for high stems have a fixed family of at
   most kappa representatives, with standard local mixing available.

These assumptions expose a needed presentation; they are not a proof of
J2 item 17e. The local closure/distributivity heuristics in the earlier
report motivate N, but a global, support-preserving dense normalization
for the actual block product is still owed. If N is unavailable, the
forgetful construction below is not defined as asserted. In particular,
a high pair that genuinely depends on the club generic cannot simply be
treated as fixed when the club coordinates are forgotten.

Write P^N for this explicitly described normalized template, with the
usual iteration order. Pure extension <=* keeps all low, high and bottom
names literally fixed, and only end-extends club names or adds kill
support. Replacing a name by a forcing-equivalent representative needs
an explicit convention when <=* demands literal equality.

## 2. The free frozen shadow

Under N, define F by forgetting the club coordinates and permitting every
side label: high side sets may be arbitrary <kappa subsets of mu, and
bottom side sets arbitrary countable subsets of kappa. Keep the low
conditions, block-local high names, ground bottom data and their support
bounds. The fixed ground almost-disjoint families and the avoidance
clauses of both coding orders are unchanged. Denote the forgetful map by
pi:P^N -> F.

**Lemma F1 (proved under N).** pi preserves order. It does NOT follow
that it is a forcing projection or a complete embedding.

**Proof of order preservation.** High stems and side data are already
R_alpha-names. Once the low generic is fixed, their inclusion,
end-extension and avoidance comparisons are statements about fixed sets
of ordinals. A valid club condition cannot force a false such comparison.
Thus an actual extension comparison forced after the club part is also
forced by the corresponding low condition in the free high order. The
bottom pair comparisons are between fixed ground sets. Dropping only
admissibility requirements and club coordinates preserves these orders.
QED.

**Lemma F2 (proved under N and kappa^(<kappa)=kappa).** F is
kappa+-Knaster, hence kappa+-cc.

**Proof.** The union of a condition's active block indices has size
<kappa. From kappa+ conditions use the generalized Delta-system lemma
under kappa^(<kappa)=kappa to obtain kappa+ block supports with a common
root of size <kappa. Thin further to agree, on that root, on which types
of coordinates are active, the low conditions and the two coding stems.
There are at most kappa possibilities for each such local datum by N;
the root therefore has at most kappa^(<kappa)=kappa assignments. The high
and bottom side sets are NOT included in this count.

For any pair in the thinned family, use their common root low conditions
and stems, union side sets on the root, and retain each off-root block.
Equal stems allow arbitrary unions of the two side sets without adding
any forbidden stem point. Each union meets the appropriate <kappa or
countable size bound. The global low/bottom supports remain countable,
and the high support remains <kappa. This is a common F-extension. QED.

The at-most-kappa stem-name bound in N is plausible for a single low
block: an R_alpha-name for a <kappa subset of kappa can be presented by
<kappa many maximal-antichain labels; |R_alpha|<kappa and
kappa^(<kappa)=kappa bound these codes by kappa. This count does not
establish the needed dense normalization from all original block names.

### 2.1 Why the shadow is not a shortcut to the actual dense-set result

Even for one fixed evaluated Q(B,Z), its inclusion in Q(B,mu) is not a
projection. If eta is outside Z, the free condition (empty,{eta}) extends
the image of the top condition, but no actual side set can contain eta.
More substantively, for any gamma<kappa the actual dense set

```
E_eta,gamma = {(s,S) in Q(B,Z): some beta in s intersect B_eta is >gamma}
```

has no free-compatible member with (empty,{eta}). Density holds because
eta is not in an actual protection set S: pairwise bounded intersections
leave a cofinal tail of B_eta avoiding the <kappa old protected sets.
The free external protection forbids every point required by E_eta,gamma.

Consequently one cannot select a maximal antichain in F and call it
predense for arbitrary actual block names without proving the relevant
admissibility and club alignment. F2 alone does not transfer preservation
to the mixed product. The first-pass universal-internal-reduction
counterexample remains valid, but is not the weaker property sought here.

## 3. A common extension once club alignment is supplied

For normalized r,z say their club parts are *aligned below a common low
extension a* if, for each block alpha and each kill coordinate, a_alpha
forces c_r,alpha <= c_z,alpha. Here r's club part is the stronger one;
trivial/missing entries are treated as top conditions. All comparisons
are at the block-local R_alpha level.

**Lemma A (proved under N).** Suppose pi(r),pi(z) have a common extension
in F whose low part a aligns their club parts as above. Then r and z
have an actual common P^N-extension y with the prescribed support bounds.

**Proof.** Use low part a and keep r's club names. They remain valid below
the stronger low part and extend z's club names by alignment. The free
compatibility implies that the two high stems are end-extension
comparable, and that their longer stem avoids each old side set it must
avoid. At each high coordinate use that longer stem and the UNION of
r's and z's side sets; do not retain any extra side labels introduced by
an arbitrary chosen F-extension.

The side labels from r are admissible under r's lower condition. Those
from z are admissible under z's lower condition and hence under the
stronger aligned low/club condition. Thus the union is contained in the
same Z_alpha, and the free compatibility test is the actual high extension
test. This constructs a valid common high extension using R_alpha-names
from that block only. The choice of the longer of two R_alpha-named stems
is likewise an R_alpha-name; it uses no unrelated block generic.

Now handle bottom coding. Its two ground stems are end-extension
comparable by F-compatibility. Use the longer stem and the union of the
two bottom side sets. The new lower condition is an actual extension of
both earlier low/club/high conditions. Each of those forced its own bottom
side set to lie in X_alpha. Monotonicity therefore makes BOTH side sets
admissible under the new common lower condition, even though X_alpha is
the high generic set. The free avoidance test then gives an actual common
bottom extension. No old side label is discarded, and no unproved
membership in a substituted X_alpha is being assumed.

All data remain block-local. The low and bottom supports are unions of
two countable supports (plus the countable low support of a); high
supports are unions of two <kappa supports; kill support is r's <=kappa
support. These satisfy the stated bounds. The resulting y extends r and
z through every iteration coordinate. QED.

This checks the final amalgam, conditional on the right dense member and
club alignment. It does not produce that member. In particular, the proof
does not replace either frozen high side set by its intersection with M.

## 4. Resetting the frozen part after one dense extension

**Lemma R (proved for this block-name template).** If z<=p in P^N, there
is v<=*p such that z<=v and, under z's low conditions, v's club names
equal z's club names. The construction is local to each block.

**Proof.** Keep p's frozen names. For each block alpha, mix its club name
as follows: when z's low condition z_R,alpha belongs to the R_alpha
generic, use c_z,alpha; otherwise use c_p,alpha. Outside the region below
p_R,alpha choose the trivial valid name if total-name conventions require
it. This is ordinary R_alpha-name mixing along a maximal antichain
containing z_R,alpha; it does not test a condition on the entire low
product and so does not break block locality.

Below p_R,alpha the result is a valid club name extending c_p,alpha:
on the z_R,alpha branch this follows from z<=p, and elsewhere it is
unchanged. Thus v's stronger club part preserves the validity of p's
unchanged high and bottom names by ordinary forcing monotonicity. It is
a condition and v<=*p. Below z's low part the mixed clubs are exactly
z's; the high/bottom comparisons with p remain those witnessed by z<=p.
Hence z<=v. The kill support is at most the union of the old supports;
all frozen supports are p's. QED.

The same operation preserves earlier club alignment: if p's club part
was stronger than an earlier member's under a common low condition, any
pure extension v of p retains that comparison. This is the rigorous
one-step part of the greedy preparation below.

## 5. The weaker dense-set preparation that would suffice

The following is a precisely isolated SUFFICIENT LEMMA, not a result
established for the actual P0. Fix p in P^N and an open dense E.
Seek a <=*-dense family O(E,p) below p such that, for v in O(E,p),
there is A_v subset E intersect (P^N below p) with |A_v|<=kappa and:

1. v's club part is stronger than z's for each z in A_v under every
   compatible common low extension;
2. for EVERY actual r<=v there is z in A_v whose frozen shadow is
   compatible with pi(r).

Only actual r's are quantified in condition 2. Requiring predensity for
all free conditions would introduce the false shortcut of Section 2.1.
The family O and its witness predicate must be defined using internal
parameters, without the arbitrary external r as a parameter.

**Conditional implication D (proved).** Suppose this preparation lemma
holds and the specified frozen fusion yields q<=p meeting each O(E,p)
for dense E in M, with a witnessing v_E in M and q<=v_E. Assume
kappa subset M and kappa in M. Then E intersect M is predense below q
for every such E.

**Proof.** Choose A_v in M by elementarity from its witness predicate.
Its size bound <=kappa and kappa subset M imply A_v subset M. For any
r<=q, condition 2 supplies z in A_v with compatible frozen shadow.
Since r<=v_E, condition 1 gives the required club alignment under their
common low extension. Lemma A gives an actual y<=r,z. Thus z belongs
to E intersect M and is compatible with r. QED.

Unlike the disproved universal internal-reduction assertion, this permits
a family of dense members with different stems and trace bounds. For a
single fixed ground coding poset the preparation is supplied by a maximal
antichain of size <=kappa, as in the first pass. Its compatible member
and a bound above its stem can be chosen together, after the antichain is
fixed; there is no need for one uniform internal external-trace function.
For the mixed product, proving O(E,p) is pure dense is still the issue.

### 5.1 Greedy attempt and the exact stopping obstruction

Start with v_0=p. If possible, at stage xi choose w<=v_xi whose frozen
shadow is incompatible with the shadows of all previously chosen z_eta.
Choose z_xi in E below w. Order preservation in F makes pi(z_xi)
incompatible with those previous shadows. Apply Lemma R to get
v_(xi+1)<=*v_xi, with z_xi<=v_(xi+1) and club alignment. If no such w
exists, the previously chosen family satisfies condition 2 at v_xi.
Pure extension preserves the required earlier alignments.

At a limit lambda<kappa the pure lower bound can be constructed by
unioning each increasing club and appending its supremum when needed.
A nonattained supremum has cofinality <kappa, so is not in the relevant
kill target contained in cof(kappa). The support union has size <=kappa,
and all frozen names remain unchanged. The low block, having size <kappa,
preserves the relevant regular cardinals/cofinality. The local name for
this union stays local to the block.

But F2 only forbids a kappa+-long antichain. It does NOT force termination
before a limit of cofinality kappa. There are already kappa incompatible
high stems: `({beta},empty)` for beta<kappa. At length kappa the pure
lower bound can fail, not just remain unproved.

**Counterexample L (proved).** Take one active club-shooting coordinate
with target S subset mu intersect cof(kappa), and choose delta in S.
Choose a strictly increasing continuous sequence <a_xi:xi<kappa>
cofinal in delta, with a_0 and successor choices successors. At a limit
xi<kappa, a_xi has cofinality <kappa; hence every a_xi lies outside S.
The closed bounded sets

```
c_xi = {a_eta : eta<=xi}
```

are conditions, ordered by end-extension. Their union is cofinal in
delta. Every common end-extension, being closed and bounded in mu,
would contain delta, which is forbidden. Thus there is no lower bound.
Fix a low condition selecting this kill coordinate and leave all coding
data trivial to realize the same obstruction inside the template. QED.

The special outer fusion in the source avoids this situation by choosing
its final endpoint outside the active targets. That does not automatically
give a pure-dense preparation procedure, internal to M, whose arbitrary
kappa-stage greedy limit has a safe endpoint. No proof of such control is
provided here. Continuing the greedy recursion while treating <=* as
kappa-closed would be an invalid repair.

## 6. Outcome and next precise obligation

| Item | Status in this pass |
|---|---|
| Current J5 baseline | Read as context; the high J2 gap is not supplied by those repairs |
| Dense normalized form N for the actual product | **Unproved here**; original canonical-name obligation remains separate |
| Free frozen shadow's chain condition | F1/F2 proved under N; it is not a forcing projection shortcut |
| Final high/bottom amalgam with aligned clubs | Lemma A proved under N, including side-label membership and supports |
| One-step frozen reset using local name mixing | Lemma R proved for the stated template |
| Pure lower bounds below kappa | Available for the stated club coordinates and fixed frozen names |
| Arbitrary kappa-stage pure lower bounds | False in general, Counterexample L |
| Weak internal dense-set preparation O(E,p) | **Open**; greedy construction can reach the bad limit |
| Actual mixed-support master-condition assertion | **Not proved** |
| Bottom quotient/cardinal preservation | Separate remaining obligation; not repaired |
| Lemma L4, Theorem 28, aleph-four route | **Conditional / unestablished**, unchanged |

The strongest advance is a fully checked conditional common-extension
calculation and an explicit one-step reset, with the remaining problem
concentrated in internal weak dense-set preparation. This does not claim
that the preparation lemma is easier than the original problem or follows
from the shadow's chain condition.

The next bounded task is to prove, or refute for a fully specified lifted
block, a safe-endpoint version of O(E,p): obtain a suitable dense family
while controlling every cofinality-kappa club limit, or supply a different
selection argument that avoids that greedy limit. All choices must remain
internal enough for the fusion to anticipate them. Independently, the
actual dense normalization N and bottom quotient must be supplied before
the conditional template calculation can establish L4.

These are originating-agent paper arguments. No Lean build, mathematical
computation, source/checklist/queue edit, commit, publication, or Jensen
work was performed by this agent in this pass. The first-pass file remains
frozen. The notes are ready for parent argument/scope review; none of the
open source statuses is upgraded by writing them.
