# J1 Sigma-1-2 parameter passage: bounded third pass

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Started 2026-11-30. Jensen remains paused. No other review queue job is
resumed. This is an originating-agent paper argument, not Lean
verification or an independent audit of the new results below.

**Independent-review disposition, 2026-11-30.** The
[S1-S5 review](J1-SIGMA12-PARAMETER-INDEPENDENT-REVIEW.md), pinned to
`8dbcf68b8aaf4fde1079f7f2d01c140dcc90f086` / blob
`9036801d0dde5555a8f21d5ff703e683852ecd1e`, supports S1, S2, S4 and S5,
and S3 conditional on the corrected analytic theorem. Its one wording fix
is incorporated below: the analytic theorem is applied in W with inner
model M; the supplied z need not belong to M. The general claims remain open.

## Frozen inputs and scope

- Main source: `43ed9099f0a14b2ff86913ad039d5a744360c12b`,
  `large-numbers/CH-AS-COMPRESSION.md`, Sections 7o-7q, especially the
  same-omega1 reduction in Section 7p.
- First repair checkpoint: `002b394398b885f5cc3d9c2f9fb2b88247e7b75e`,
  `large-numbers/reviews/J1-REPAIR-NOTES.md`.
- Analytic checkpoint: `f5a28f001659cc0a4d38ff0d360decfff82be961`,
  `large-numbers/reviews/J1-ANALYTIC-REPAIR-NOTES.md`, frozen blob
  `607eda782edef9de1a16d0486e82e03e52003129`.
- Independent analytic audit, read before starting this pass:
  `audit-inventory-draft/j1-analytic-independent-review/J1-ANALYTIC-INDEPENDENT-REVIEW.md`.
  It finds the substantive analytic conclusion HOLDS, with FIXes to its
  source-proof certification: Zapletal's analytic-to-Borel reflection,
  Schrittesser's finite-front decision in place of the false instruction
  to decide an entire later tree, and full-support bookkeeping. The
  audited analytic theorem INCLUDING those corrections is the dependency
  used here. Neither frozen repair note is edited by this pass.

Let X=2^omega, M=L[r], delta=omega1^M and kappa=omega1^W, where W is a
universe of ZFC. A sequence z in X^omega is strongly new over r when
z_n is not in L[r,z restricted to n] for every n. Whole finite sequences
of reals are coded by the fixed elementary pairing of natural numbers.
The hypothesis H, when invoked, means every real parameter t has a real
outside L[t]. An iterated-perfect condition q is understood through its
closed branch-space code and continuous earlier-coordinate perfect fibres.

This pass proves a same-omega1 parameter reduction, conditional only on
the audited analytic theorem. It also tests, and refutes, the proposed
SAME-POINT analytic-piece lemma when delta<kappa. It does not upgrade
general M_omega, Theorem 50, longer iterations, or the headline conjecture.

## 1. An explicit rank-labelled Shoenfield presentation

Fix a Sigma-1-2(r) definition of Y subset X^omega. By the effective
coanalytic tree normal form, uniformly in this definition and r there
is an oracle-recursive family of trees S_(x,y) on omega, with

```
x in Y iff exists y in omega^omega, S_(x,y) is well founded.
```

Here X^omega is first identified with a single Cantor real by the fixed
bit pairing (i,j)->paired(i,j); this is a recursive homeomorphism, so the
normal form's real-input hypothesis applies literally.

The complement of the coanalytic relation is analytic; its standard
closed-tree presentation gives this family by taking sections. Trees
are closed under prefixes, and each individual node-membership test
uses only finitely many bits of x and y and the fixed oracle r. In
particular the rule has a code in M and is interpreted by the same
finite tests in W and outer universes. The source and normal-form
dependency are pinned in Section 6 below. We do not assume that an
arbitrary externally chosen tree presentation has a code in M.

Here are the additional representation and bounded-witness steps,
with proofs. Fix an enumeration e:omega -> omega^(<omega) and let
rho:omega -> eta label all node indices, ignoring indices of absent
nodes. For an ordinal eta>=omega impose

```
if e(j) is an immediate successor of e(i), and both belong to S_(x,y),
then rho(j)<rho(i).
```

This is a closed condition on (x,y,rho). Each violation involves two
ordinal values and finitely much oracle data; hence its complement
is open. A tree U_eta representing it is obtained by retaining a
finite approximation exactly when no violation has yet been certified
by its available bits and ordinal labels. Equivalently intersect
all finitely checkable rank inequalities as the input length grows.
One explicit schedule at stage n considers only node indices below n,
runs their oracle membership tests for n steps, and defers any test
asking for an x- or y-bit outside the current finite approximation.
It checks a rank inequality only when both node memberships and both
labels have been supplied. This gives a decidable finite-node predicate
relative to r and ordinal comparison. Requiring all earlier stage tests
ensures prefix closure. Every actual violation is eventually detected.
Any violation is eventually detected, so the branch set is EXACTLY
the displayed closed relation, not merely a projection agreeing on
old reals. The rule defining U_eta from r and eta is absolute and
belongs to M whenever eta belongs to M. Witnesses consist of the
natural sequence y and the ordinal sequence rho; their coordinates
may be interleaved rather than making a noncanonical ordinal coding.

**Lemma S1 (rank bound, proved here).** In W,

```
x in Y iff exists eta with omega<=eta<kappa and exists (y,rho)
            with (x,y,rho) in [U_eta].
```

For EVERY set ordinal eta, a branch through U_eta implies x in Y.

**Proof.** A decreasing ordinal labelling forbids an infinite branch
of S_(x,y), since that branch would give an infinite strictly decreasing
sequence of ordinals. Conversely suppose S=S_(x,y) is well founded.
Recursion gives

```
rank_S(s)=sup{rank_S(t)+1:t is an immediate successor of s in S}.
```

Each rank is a countable ordinal. Indeed, inductively each is a
countable supremum of countable ordinals, and the tree has countably
many successors at each node. Since S itself is countable, its entire
set of ranks is bounded by a countable ordinal. More explicitly put
gamma=sup{rank_S(s)+1:s in S}, and choose
eta=max(omega,gamma+1)<kappa. Label present nodes by their ranks and
absent nodes by zero. This supplies rho:omega->eta and a U_eta branch.
This argument takes place in W; it does NOT assert eta is countable
inside M. The forward and converse arguments apply to any x,y in W,
including new reals. QED.

Regularity of omega1 in W is used only in its standard form that a
countable set of countable ordinals has countable supremum. There is
no assertion that an arbitrary omega-sequence of ordinals is bounded
below an ordinal of countable cofinality. In particular no bound below
delta follows from S1 when delta<kappa.

## 2. Real coding of a bounded piece

For a real c coding a wellordering <_c on omega of order type
eta>=omega, define

```
B_c={x: exists y in omega^omega and f:omega->omega such that
  e(j) immediately succeeds e(i) in S_(x,y) implies f(j)<_c f(i)}.
```

The pair relation on (x,y,f) is closed by the same finite-failure
test. Thus B_c has an actual analytic tree code recursive in (r,c),
and it is the recoding of p[U_eta] under the unique order isomorphism
(omega,<_c)->eta. The analytic witness is the pair (y,f), a real.

**Lemma S2 (old-code analytic piece, proved here).** If c belongs to M,
the analytic code for B_c belongs to M. In every outer universe
containing these codes,

```
B_c subset Y.
```

If a particular x has a U_eta witness and c in M codes eta, then x
belongs to B_c without changing x or assuming its witness belongs to M.

**Proof.** Arithmetic construction from old real parameters produces
the code in M. Wellfoundedness of <_c persists: its ordinal rank/order
isomorphism in M remains a rank/order isomorphism externally. Hence a
B_c witness forbids every infinite branch of S_(x,y), and the fixed
normal form implies x in Y. For the last assertion compose the given
ordinal labelling rho with the inverse of the order isomorphism
(omega,<_c)->eta. The resulting f need only exist in W. The CODE of the
relation, not every point or witness in its interpretation, is old.
QED.

## 3. The repaired same-omega1 case

**Theorem S3 (proved using the audited analytic theorem).** Suppose
delta=kappa, Y is Sigma-1-2(r), q has its iterated-perfect closed code
in M, and Y intersect [q] contains a strongly-new z over r in W.
Then an iterated-perfect refinement P subset [q] exists with its real
code in M, projection-keeping continuous parametrization, and coherent
rank-labelled witnesses certifying P subset Y. The containment and
structure persist for new branches in outer universes containing the
codes. H is not needed for this scoped implication.

**Proof.** Use S1 at the given z to choose y, eta<kappa and rho.
Since eta<delta and M satisfies ZFC, M has a bijection omega->eta
(eta was chosen infinite). Pull its ordinal ordering back to omega;
this gives a real c in M coding exactly eta. This uses the definition
of delta=omega1^M, not an externally selected enumeration. S2 gives
z in the analytic B_c with its code in M.

For every finite whole prefix u,

```
L[r,c,u]=L[r,u],
```

because c in L[r] and each of these transitive constructible classes
contains exactly the same parameters after closing under L. Thus the
SAME z remains strongly new over the enlarged displayed parameter
(r,c). There is no appeal to newness surviving an external code.

Apply the audited analytic theorem in W with inner model M to
B_c intersect [q] and z. Its positivity/forcing construction is internal
to M, but the given strongly-new z need not belong to M.
It gives P and a continuous reading of a full analytic witness (y,f),
with coherent C1 tables using natural-number labels, all coded in M.
The finite failure tests give absolute containment in B_c and [q].
S2 gives containment in Y in every outer universe. Applying the old
order isomorphism to the continuously read f gives coherent ordinal
rank labels below eta for the fixed U_eta presentation. They certify
the closed tree tests; no fresh witness choice is made at later
branches. The analytic theorem also supplies the nonanticipating
perfect fibres and projection-keeping map. QED.

The certificate here is for the explicitly fixed rank-labelled
Shoenfield presentation U_eta. No transformation into an independently
specified different tree is silently assumed. The original general
M_omega complexity clause and its arbitrary-witness presentation are
not certified by S3. For the restricted class delta=kappa the analytic
certificate has an old real code, which is stronger containment data
than a mere statement that an ordinary perfect subset exists.

The same proof works without delta=kappa whenever the particular z has
a coanalytic witness with a rank bound eta<delta. Equality of omega1's
is a sufficient way to obtain that bound, not a necessary assumption
for every individual instance.

## 4. The mixed-case same-point obstruction

The proposed missing lemma cannot be that EVERY strongly-new z in a
Sigma-1-2(r) Y lies in some analytic subset of Y coded in M. That lemma
is false whenever delta<kappa, even for a coanalytic Y. We give the
full boundedness argument and counterexample below.

### A constructible-code boundedness lemma

**Lemma S4.** Let D be analytic with code in M, and suppose in M that
D consists of codes of wellorderings of omega. There is beta<delta,
in M, such that every member of the reinterpreted D in any outer
universe codes an ordering of type less than beta.

**Proof.** If D is empty internally, analytic nonemptiness absoluteness
keeps it empty externally. Otherwise choose in M a continuous surjection
f:omega^omega->D. For completeness the standard analytic representation
gives a nonempty closed C subset omega^omega and a continuous map onto D.
Prune C's countable tree to its extendable nodes inside M. Enumerate
the nonempty successor sets at each node; use successive input integers
to select successors, repeating entries if a successor set is finite.
This supplies a continuous surjection omega^omega->C. Composition gives
the asserted f, with its code in M. The same code is interpreted on new
inputs, and every new D member has a closed-tree witness, so is still
in the range by this construction.

Choose a standard monotone continuous code g for f: g(s) is a finite
initial segment of the output, g(s) extends along input extensions,
and union_n g(a restricted to n)=f(a). Such a code exists for every
continuous map on Baire space: at s of length n retain at most n output
bits known to be constant on its cylinder. These lengths tend to infinity
along every branch. All choices and the code belong to M.
This code remains total externally: for each desired output length m,
the ground tree of input strings whose output prefix still has length
less than m is well founded in M and has an old rank function. It gains
no new infinite branch. Consistency of decided output bits is a finite
code condition. Thus interpreting f by g on new inputs is justified.

Form a countable tree V in M whose length-n nodes are lists

```
((s_0,t_0),...,(s_(n-1),t_(n-1))),
```

where the s_i are strictly increasing finite input strings, their
lengths are at least i+1, the t_i are natural numbers, and for i+1<n,
g(s_(i+1)) has already decided the bit coding t_(i+1)<_(f(a)) t_i to
be 1. The empty list is included. An infinite branch of V would have
input a=union_i s_i and an infinite descending chain (t_i) in f(a).
Since f(a) is internally a wellordering for every a in M, V has no
branch in M. M's ZFC therefore supplies an ordinal rank function on
V. The tree is countable in M, so its root rank theta is below delta;
the rank function remains valid in outer universes.

Fix ANY a in an outer universe. The tree of finite descending sequences
in the ordering f(a) embeds into V: for each finite descending sequence,
choose successively sufficiently long prefixes of this a deciding its
new last comparison, extending the earlier chosen prefix. Make choices
recursively on the descending-sequence tree, so predecessors retain
their previous choices. This is possible by continuity. The empty
sequence maps to the root. Consequently f(a) has no infinite descending
chain, and its descending-sequence tree has rank at most theta. The
root rank of the latter tree is precisely its order type: induction
assigns a nonempty descending sequence the order-position of its last
entry, and takes the supremum of positions plus one at the root.
The ordering axioms of f(a) hold externally as well, since failure is
finite and would give an old basic input cylinder witnessing failure
internally. Thus f(a) is a wellordering of type at most theta.

Take beta=theta+1<delta. The external surjectivity established above
proves the claimed bound for all D members. QED.

This is the usual analytic boundedness theorem, proved in this
code-persistent form to make its parameter use explicit. The printed
source locator for the standard theorem is given in Section 6.

### Counterexample to keeping the same sequence

**Proposition S5 (proved here).** Assume delta<kappa and H in W. With
q the full condition, there are a parameter-free coanalytic Y and a
strongly-new z over r in Y such that NO analytic B with code in M can
satisfy both z in B and B subset Y (where these are interpreted in W).

**Proof.** Let

```
Y={x in X^omega: x_0 codes a wellordering of omega}.
```

Codes are characteristic functions of binary relations under a fixed
pairing; wellordering is a Pi-1-1 property, hence also Sigma-1-2 by a
dummy existential real. Since delta is countable in W, choose z_0
coding a wellordering of order type delta. It cannot belong to M:
otherwise M's wellfounded recursion would compute its same order type
delta and an isomorphism omega->delta, contradicting delta=omega1^M.
For each n>=1 use H with a real coding (r,z restricted to n) to choose
z_n outside L[r,z restricted to n]. Countable dependent choice produces
the required strongly-new sequence, and z in Y.

Suppose B as claimed existed. Its projection D onto coordinate 0 is
analytic with code in M. Externally D subset WO. Internally M also
regards D as consisting of wellorder codes: its own analytic witnesses
give actual members of D in W, and externally wellfounded relations
are internally wellfounded. Apply S4 inside M and persist its bound
to W. Every member of D has order type below some beta<delta. But
z_0 in D has order type delta, a contradiction. QED.

This refutes the same-point analytic-piece bridge also in the mixed
case delta<kappa<=omega2^M, including the endpoint kappa=omega2^M.
The proof uses only delta<kappa and H, not a counting argument about
omega2^M. It is NOT a counterexample to iterated-perfect existence:
Y contains an explicitly constructible iterated-perfect set. For its
first coordinate let arbitrary input bits independently swap the order
of the two elements in each successive pair {2n,2n+1}, retaining the
order of the pairs. Every resulting ordering has type omega, and the
bit-to-order-code map is a continuous injection. Leave later coordinates
free. This gives a projection-keeping perfect parametrization coded
without parameters. The old bounded piece can contain OTHER strongly-new
sequences, even though it cannot contain the chosen z of order type delta.

## 5. Exact remaining boundary and stopping point

| Item | Status | Scope / remaining obligation |
|---|---|---|
| Uniform rank-labelled presentation of Sigma-1-2(r) Y | Proved from the effective coanalytic normal form, S1 | Fixed oracle rule in M; selected witness rank bound is countable in W. |
| Recoding a bound eta<omega1^M by an old real | Proved, S2 | No external ordinal code is adjoined. |
| Same-omega1 iterated-perfect refinement | Proved conditional on audited analytic theorem, S3 | Length omega; explicit rank-labelled presentation; old codes and absolute containment. No H needed for the implication. |
| General same-point analytic-piece lemma when omega1 differs | False, S5 | Fails even for coanalytic Y under H. |
| Mixed-case iterated-perfect conclusion | Still open | S5 does not rule it out; replacing the chosen strongly-new sequence may be essential. |
| General M_omega, original presentation/complexity clause, Theorem 50 and headline conjecture | Not upgraded | Additional parameter/representation and downstream arguments remain. |

For this method the precise sufficient missing principle in the mixed
case would be: whenever Y intersect [q] contains a strongly-new sequence,
it contains SOME strongly-new sequence z' admitting, in the fixed
coanalytic normal form, a witness rank bound eta<delta. That would supply
an old analytic piece and allow S3's argument. S5 shows that one cannot
require z'=the originally supplied z. No proof of this replacement
principle is given, and it must not be inserted as an extra hypothesis
while claiming a repair under H. It is also stronger than merely
obtaining an external iterated-perfect set unless another equivalence
is proved. A different mixed-case route could avoid old analytic pieces
altogether.

The exact failed step for delta<kappa is now explicit: the countable W
rank eta supplied by S1 can be at least delta; then M has no real coding
that ordinal. Choosing an external code changes L[r] and can destroy
strong newness. In S5 no different old-code analytic subset containing
the same z repairs this failure. The size of omega2^M does not fix that
local obstruction. No claim about the separate generic-counting argument
of source Proposition 43 is audited or upgraded here.

The next bounded task should be an independent check of S1-S5, especially
the persistent boundedness proof and exact restricted statement S3,
before any source-status update. After that, one can investigate a
replacement-sequence principle or a mixed-case argument that does not
require constructible analytic pieces. This pass stops here.

## 6. Primary-source dependencies and locators

1. Joan R. Moschovakis and Yiannis N. Moschovakis,
   *Intuitionism and effective descriptive set theory*, author PDF
   typeset 2017-07-21, Section 5A, Theorems 5.2-5.3, printed pp19-20:
   [author PDF](https://www.math.ucla.edu/~joan/moschovakis-brouwer.pdf).
   The normal forms are uniformly equivalent; the tree-code operation
   is recursive from the analytic/coanalytic code. Classical ZFC
   identifies its grounded trees with well-founded trees. This verifies
   that the chosen tree rule comes from r, rather than an external code.
2. Yiannis N. Moschovakis, *Descriptive Set Theory*, second edition,
   2009 author-posted version, Theorem 8F.8 (Shoenfield's Lemma), printed
   pp407-409; standard analytic boundedness is Exercise 4A.6, printed
   p150, following Theorem 4A.4, pp149-150:
   [author book](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf).
   Read the complete rank-labelled proof of 8F.8 and the boundedness
   locator. Our S1 explicitly spells out the countable witness bound,
   and S4 supplies its own persistent boundedness proof. Relativization
   uses the fixed real r as an oracle; all displayed finite rules
   retain that oracle in M.
   These passages were read through the web PDF text extraction. Attempts
   to render screenshots through the web tool failed; no visual PDF
   inspection or nonexistent local download is claimed in this pass.
3. The audited analytic theorem is the second-pass result with the
   independent report's explicit finite-front, reflection and full-support
   corrections. It uses Zapletal, *Hypergraphs and proper forcing*,
   2017-11-23 manuscript, Theorem 5.18(3), and corrected finite-front
   fusion for Schrittesser, arXiv:1610.03331v2, Lemmas 3.11/3.13.
   This pass does not recertify the false whole-tree-decision instruction.

No original source, review queue, status register, first/second-pass
checkpoint, or Jensen note was edited. No commit or publication was
performed by this agent. All new claims remain subject to parent review
and independent audit before integration.
