# J2 amalgamation repair: first bounded pass

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Started 2026-11-30. This is a new repair attempt following the J2 report,
not a claim that Lemma L4 or Theorem 28 has been repaired. Jensen stays
paused. J1, J3 and the other queue jobs are outside this pass. No source
note, checklist, queue, Lean file or proof-status label is changed.

## Pinned inputs and primary source

- Main: `43ed9099f0a14b2ff86913ad039d5a744360c12b`, merged PR #71.
- Main inputs: `large-numbers/CH-PRICE-BOTH-SIDES.md`, especially
  Sections 5l-5p; its checklist; `reviews/CH-PRICE-REFEREE-BRIEF.md`
  items 15-17; `reviews/J1-J2-DEPENDENCY-STATUS.md`.
- J2 report: `25200bcdfb70493dd0c9e7e86d4ffbe4d9c4c0a6`,
  `large-numbers/reviews/reports/J2-PR53-aleph4.md`, especially item 17a.
- Fischer-Friedman-Zdomskyy, *Cardinal characteristics, projective
  wellorders and large continuum*, September 11, 2012 preprint:
  [PDF](https://www.dmg.tuwien.ac.at/zdomskyy/coding_ma_final_2012.pdf).
  Read the coding definition on printed page 3, the block normalization
  and support definitions on page 4, and the frozen order and Claims 2.4-2.5
  on pages 6-8. Rendered pages 3 and 4 were inspected to check the local
  order and normalization passages. The source is not being silently replaced by a
  different journal version.
- No tracked AGENTS.md was found in the pinned tree; none was found in
  the local working folders.

These are originating-agent paper arguments, not Lean verification or an
independent referee audit of a finished construction.

## 1. Reconstructing what has and has not been defined

Use kappa=omega2 and mu=kappa+=omega3 for the high coding step. In L,
kappa is regular and kappa^(<kappa)=kappa. The intended model M has size
kappa, contains every ordinal below kappa, is closed under sequences of
length <kappa, and has M intersect mu=i.

FFZ use a block iteration with tree, stationary-kill, almost-disjoint
coding and localization coordinates. Their mixed product has different
support bounds for frozen coordinates and club coordinates; their
relation <=* changes only club coordinates. Claim 2.5 selects an internal
dense-set member and amalgamates its frozen part with an external stronger
condition's club part.

The repository's latest lifted sketch intends:

| Coordinate | Intended data | Latest support/fusion convention |
|---|---|---|
| Low | countably many Jech trees per block | countable global support; frozen |
| Kill | closed bounded sets in mu avoiding selected stationary sets in cof(kappa) | global support of size at most kappa; end-extension during <=* fusion |
| High coding | code a block's Z subset mu into X2 subset kappa using B_eta, eta<mu | support of size <kappa (Section 5p); frozen |
| Bottom coding | code X2 into X1 subset omega1 | countable global support; frozen |

The older Section 5m grouping gives size-kappa support to K_hi as a whole.
Section 5p separates out and freezes the high coding with smaller support.
A full definition must specify this split, not alternate between those two
conventions without explanation. The local coding parts are names over
their own blocks, not arbitrary names over the entire product.

For the repair target, the note does NOT yet supply a complete lifted
forcing definition with all of the following: the precise Z produced from
the kill data, canonical names and equality conventions, support rules at
every internal coordinate, and a proved rule for substituting frozen names
while retaining external kill names. The assertions in Section 5p do not
themselves define such a rule. A proof for a simplified evaluated coding
poset below must therefore not be promoted to a proof for the full P0.

### 1.1 The exact local order used in this pass

Fix a universe V, a regular kappa, and a family

```
B = <B_eta : eta<mu>,
B_eta subset kappa unbounded,
B_eta intersect B_xi bounded in kappa whenever eta != xi.
```

Unboundedness is required for an informative bounded-intersection coding;
it is stated explicitly here. Fix Z subset mu. Define Q=Q_kappa(B,Z) by

```
p=(s,S),   s in [kappa]^(<kappa), S in [Z]^(<kappa).

(t,T) <= (s,S) iff
    t end-extends s,
    T contains S,
    (t minus s) intersect B_eta is empty for every eta in S.
```

Here end-extension means that all new points are at least
h(s)=sup{alpha+1:alpha in s}, with h(empty)=0. Every stem is bounded in
kappa by regularity. Side inclusion is part of this standard persistent-side
order. The printed FFZ line on page 3 explicitly displays the stem and
avoidance clauses but does not display side inclusion. Omitting it
literally would destroy transitivity: `(empty,{eta})` could be followed by
`(empty,empty)` and then `({beta},empty)` for beta in B_eta. Thus the local
results here use the explicit persistent-side order, as assumed in the
J2 report, not a literal nontransitive reading of that printed line.

The lifted main note points to this sort of higher coding rather than
spelling out all clauses. This is a reconstruction of its local component,
not an extra global preservation hypothesis silently added to P0.

## 2. Exact compatibility and the natural internal restriction

**Lemma A (proved here).** Let r=(s,S) and z=(t,T) be conditions of the
same evaluated Q, with t end-extending s. Then r and z are compatible iff

```
(t minus s) intersect union{B_eta: eta in S} = empty.
```

When the test holds, `(t,S union T)` is a common extension.

**Proof.** Any common extension's stem includes t. If t already adds a
forbidden point relative to r, no later end-extension can remove it. This
proves necessity. Conversely the union of two side sets still has size
<kappa and is contained in Z. With stem t it extends z without adding stem
points, and extends r by the displayed avoidance test. QED.

Suppose M is elementary in a sufficiently large H(theta), with Q,B,Z in M,
kappa subset M and kappa in M, and M^(<kappa) subset M. For r=(s,S),

```
pi_M(r) = (s, S intersect M)
```

is an internal weaker condition. Indeed s is a <kappa subset of M, so
closure puts s in M; S intersect M is also a <kappa subset of M and belongs
to M. Side inclusion and no added stem points give r<=pi_M(r).

That correct membership statement is much weaker than the needed
compatibility statement. The next proposition rules out a tempting
overstrong way of closing the gap.

## 3. No universal internal reduction for an external side label

Call u in Q intersect M a *universal internal reduction of r* if every
t in Q intersect M with t<=u is compatible with r. This is stronger than
the dense-set requirement in FFZ Claim 2.5. The distinction is essential.

**Proposition B (proved here).** Suppose eta in Z minus M and eta<mu.
If r=(s,S) has eta in S, then no u in Q intersect M is a universal
internal reduction of r.

**Proof.** Fix any u=(a,A) in Q intersect M. Since A belongs to M, has size
<kappa, and kappa subset M, every member of A belongs to M: apply an
enumeration of A of length <kappa in M. Thus eta is different from every
xi in A.

For each xi in A, B_eta intersect B_xi is bounded in kappa. There are
<kappa such bounds; their supremum, h(a), and h(s) are all below kappa.
Since B_eta is unbounded, choose beta in B_eta above them all. Then beta
is outside every B_xi for xi in A. Moreover beta<kappa implies beta in M.

Put t=(a union {beta},A). This is an end-extension of u, because beta is
beyond a and avoids all old side constraints. It belongs to M, being
definable from u and beta. But t is incompatible with r: any common
extension would include beta beyond r's old stem, forbidden by eta in S.
Lemma A, or the extension definition directly, gives the contradiction.
This works even if u happened already to be incompatible with r. QED.

The singleton test from J2 is the special case r=(empty,{eta}). Merely
dropping eta from the internal restriction is therefore NOT a repair.
Adding <kappa internal side labels as a fence cannot make every internal
extension safe either; the same proof applies to any such internal u.

This proposition is an obstruction to a specific strong approximation
criterion. It is not an impossibility theorem for master conditions,
stationarity preservation, or the aleph-four construction.

### 3.1 Why this does not contradict local master-condition behavior

**Proposition C (proved here).** If kappa^(<kappa)=kappa in V, this fixed
ground Q is kappa+-cc. If Q,E,kappa belong to M as above and E is open
dense, E intersect M is predense below every r in Q.

**Proof.** There are only kappa possible stems. Two conditions with the
same stem are compatible by union of their side sets. Thus an antichain
has size at most kappa. Choose a maximal antichain A contained in E with
A in M by elementarity. In V, |A|<=kappa; an enumeration in M and kappa
subset M imply A subset M. Maximality gives an element of A compatible
with any prescribed r. It belongs to E intersect M. QED.

So the weaker dense-set conclusion can hold although no universal internal
reduction exists. The correct repair of the full mixed forcing must not
accidentally demand Proposition B's impossible property. Proposition C
does not apply to the complete P0: its club-shooting factors intentionally
destroy selected stationary subsets of mu, and no mu-chain-condition
argument for the entire construction has been established.

## 4. Bounded external traces are internal, but this is not uniform control

**Lemma D (proved here).** Under M^(<kappa) subset M and kappa subset M,
for any delta<kappa the trace

```
U_delta = delta intersect union{B_eta: eta in S}
```

belongs to M, even when S does not belong to M. If h(s)<=delta and
z=(t,T) has t end-extending s with t subset delta, compatibility in
Lemma A is equivalent to `(t minus s) intersect U_delta = empty`.

**Proof.** U_delta is a subset of delta of size <kappa, hence a <kappa
subset of M. Closure puts it in M. All new points of t lie below delta,
so truncating the forbidden union to delta changes none of the tests.
QED.

This gives an exact internal, bounded compatibility test, not an internal
forcing condition whose arbitrary extensions remain safe. A dense set in
M may require a stem higher than any delta chosen in advance. The whole
sequence `<U_delta:delta<kappa>` need not belong to M; for the singleton
external eta, that sequence would recover B_eta. If B_eta belonged to M,
the injectivity of eta->B_eta and B in M would recover eta in M, a
contradiction. Thus even the local fixed-ground problem separates bounded
traces from a uniform internal trace function.

A successful dense-set argument could conceivably choose a suitable
bounded trace and an internal dense-set member together. Nothing proved
here guarantees that simultaneous choice. Repeatedly lengthening the stem
through kappa many stages would reintroduce the original non-condition
union problem, so that is not a completed repair either.

## 5. Why the local results do not yet lift to the block names

The local lemmas take Q,B,Z in M in a fixed evaluated universe. In the
intended P0, Z is produced by a block's lower forcing and kill data, and
the coding entries are names. There are at least three further checks:

1. Give an internal dense-set/antichain construction that can be performed
   before evaluating all block names, while handling external side labels.
   Proposition C's antichain argument for a single fixed Q is not that
   construction for the mixed product.
2. Show that the internal z and external r have side-label admissibility
   in a common lower extension. For high coding, the new stem points
   must avoid r's external B_eta constraints. For bottom coding, the
   membership of its side labels in X2 also depends on the changed high
   coding. The validity of this stacked substitution needs a proof.
3. Verify mixed support bounds and block locality for the combined object.
   An arbitrary name over the whole product cannot replace a block-local
   name without justification.

The preprint's page-4 normalization says that its frozen entries can be
chosen in L_(omega1). That literal assertion cannot include a coding
condition carrying an ordinal side label eta>=omega1: a transitive
L_(omega1) containing the pair would contain eta. This source wording is
therefore not a supplied higher-cardinal normal-form proof. It is recorded
as a source/presentation caveat, not a refutation of the published FFZ
theorem. This pass does not inspect an unprovided corrected formulation.

The earlier J2 report already notes the direction issue in Claim 2.5's
displayed frozen comparison. Any replacement must specify the direction
actually used for the common extension; citing the claim number alone is
not a compatibility proof.

## 6. Status and next bounded task

| Item | Status after this pass |
|---|---|
| Local persistent-side coding order and exact compatibility | Explicitly reconstructed; Lemma A proved |
| Natural internal restriction | Membership and weakening proved; universal compatibility fails |
| Universal internal reduction/fence | Refuted by Proposition B for an external side label |
| Fixed ground coding block's dense-set property | Proposition C proved under kappa^(<kappa)=kappa |
| Bounded external traces | Internal and sufficient for the bounded test, Lemma D; uniform choice unproved |
| Actual higher-coding Claim 2.5 lift | **Open**: no full block-name/mixed-support amalgamation lemma obtained |
| Bottom quotient/cardinal preservation (J2 17d/16a) | Separate remaining obligation; not repaired in this pass |
| Canonical-name dense presentation (J2 17e) | Separate remaining obligation; not repaired in this pass |
| Lemma L4 / Theorem 28 | **Conditional / unestablished**, unchanged |

The next bounded task should formalize the complete high kill/coding block
and attempt a WEAKER dense-set selection argument, using the exact
bounded-trace test while proving simultaneous selection of its bound and
z in E intersect M. It must not require that every internal extension of
one condition be compatible with r; Proposition B rules that out. It must
also prove side-label admissibility under the eventual amalgamated lower
names. If that cannot be done, record the precise failure without declaring
the aleph-four conclusion impossible.

No commit or publication is made by this agent. These notes are the
first bounded repair output for parent review.
