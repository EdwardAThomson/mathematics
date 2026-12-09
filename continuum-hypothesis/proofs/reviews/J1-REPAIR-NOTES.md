# J1 repair notes: first bounded pass

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Started 2026-11-30. This is an incremental working record, not a replacement
proof or an upgrade of the current research statuses. Jensen remains paused.
J2, J3, and the other queue assignments are outside this repair pass.

## Pinned inputs and scope

- Main: `43ed9099f0a14b2ff86913ad039d5a744360c12b`, the merge of PR #71.
- Source: `large-numbers/CH-AS-COMPRESSION.md`, principally §§7o–7q;
  `large-numbers/reviews/J1-J2-DEPENDENCY-STATUS.md` and the J1 brief.
- Existing J1 report: commit `25200bcdfb70493dd0c9e7e86d4ffbe4d9c4c0a6`,
  `large-numbers/reviews/reports/J1-PR54-main-chain-a.md`.
- No applicable tracked AGENTS.md was found in the pinned tree, and no
  AGENTS.md was found in the local working folders.

Target: lambda=omega. Separate the rooted survival invariant, representation
through ordinal derivative limits, and actual nonanticipating fusion with
coherent witnesses. Do not infer the last two from the first.

## Initial diagnosis

The reported fixed-first-coordinate example is eliminated by asking that
the empty root survive, not that some descendant survive. A repair must also
preserve the complete strongly-new branch: merely pruning away descendants
of deleted ancestors can repair downward closure without producing a finite
node representation or continuous perfect fibres.

## 1. A precise rooted derivative

All objects and all constructibility tests in this section are evaluated in
one fixed ambient universe W of ZFC. Let X=2^omega. Fix a nonzero SET ordinal kappa
and a tree T whose level m consists of nodes

```
((t_i : i<m), s),    t_i in 2^m, s in kappa^m.
```

The restriction from level m+1 to m deletes the last coordinate, truncates
each remaining binary string to m, and truncates the ordinal string to m.
Put

```
(z,b) in [T] iff for every m,
    ((z_i restricted to m : i<m), b restricted to m) in T.
```

This is a fixed finite-node presentation. Let Q be the corresponding
triangular binary tree coding the closed set [q], and require that the
binary part of every node of T belongs to Q. For this fragment assume
Y intersect [q] = p[T] in W. In an application T is the chosen Shoenfield
tree, intersected with this Q constraint; no new theorem about that
presentation is being proved here. In particular kappa is fixed before
taking derivatives. The finite Q constraint, not merely a ground-model
equality of projections, supplies containment in the reinterpreted [q]
in outer universes.

The nodes used by the derivative are NOT these finite binary-string nodes.
They are pairs v=(u,s) with u in X^n and s in kappa^n. Thus u consists of
n WHOLE reals. Let

```
A_0 = { (u,s) : some (z,b) in [T] has z restricted to n=u,
                                      b restricted to n=s }.
```

The predecessor of (u,s) at j<=n is (u restricted to j,s restricted to j).
A_0 is predecessor closed. For A contained in A_0 and v=(u,s) of length n,
write

```
S_A(v,beta) = {x in X : (u concatenated with x,
                        s concatenated with beta) in A}.

D(A) = {v=(u,s) in A : some beta<kappa has
                         S_A(v,beta) not contained in L[r,u]}.

R(A) = {v in D(A) : every predecessor of v belongs to D(A)}.
```

Use the repaired recursion

```
A_(alpha+1) = R(A_alpha),
A_delta = intersection_(alpha<delta) A_alpha,  for limit delta.
```

The restriction of u to its full finite domain is harmless here, so the
predecessor condition can equivalently be imposed just on proper
predecessors after separately requiring v in D(A).

**Proposition R1 (proved here, elementary).** The recursion is decreasing;
each A_alpha is predecessor closed; and if z is strongly new over r with
(z,b) in [T], then (z restricted to n,b restricted to n) belongs to every
A_alpha, for every n. Consequently the empty root survives every stage.

**Proof.** If A is contained in B, each S_A(v,beta) is contained in
S_B(v,beta). Noncontainment in L[r,u] is upward monotone, so D and then R
are monotone. Also R(A) is contained in A. It is predecessor closed by its
definition; intersections of predecessor-closed collections are
predecessor closed. This proves the structural assertions by induction.

For survival, prove simultaneously for ALL n that v_n=(z restricted to n,
b restricted to n) belongs to A_alpha. Stage zero follows from the fixed
witness (z,b). If all v_n belong to A_alpha, then z_n belongs to
S_(A_alpha)(v_n,b(n)), because v_(n+1) belongs to A_alpha. Strong newness
gives z_n not in L[r,z restricted to n]. Hence v_n belongs to D(A_alpha)
for every n. Every predecessor of v_n is one of these v_j and also belongs
to D(A_alpha); thus v_n belongs to R(A_alpha). Limit stages are immediate.
The simultaneous induction is essential: it prevents pruning a required
ancestor while claiming that its later strongly-new descendant survives.
No tree code in L[r] was used in this argument. QED.

Since A_0 is a set, this decreasing recursion stabilizes at some set ordinal
theta. For example it must stabilize before |A_0|^+ in W: otherwise choosing
one newly removed element at each strictly decreasing successor would
inject that cardinal into A_0. This uses choice in W and gives no useful
countability or constructibility bound on theta.

**Proposition R2 (proved here, elementary).** The following are equivalent:

1. p[T] contains a sequence strongly new over r in W.
2. The root belongs to the stabilized A_theta.
3. A_theta is nonempty.

**Proof.** (1) implies (2) by R1; (2) implies (3) trivially. Predecessor
closure gives (3) implies (2). Suppose now that the root belongs to A_theta.
At the fixed point A_theta=R(A_theta), every v in A_theta belongs to
D(A_theta). Starting at the root, select beta<kappa and then
x in S_(A_theta)(v,beta) outside L[r,u]. This produces an immediate
successor in A_theta. Countable dependent choice constructs compatible
v_n=(u_n,s_n) at all finite lengths, and their unions z,b satisfy strong
newness by construction. For each m, v_m belongs to A_0. Its definition
provides a branch (z^m,b^m) of T agreeing with z on the first m whole
coordinates and with b on the first m ordinal values. Therefore
((z_i restricted to m : i<m),b restricted to m) belongs to T. This holds
for every m, so (z,b) belongs to [T], and z belongs to p[T]. QED.

**Exact extent of this repair.** R2 repairs the mismatch between nonempty
descendants and the root. It is an equivalent rooted test for existence of
a strongly-new branch, NOT a perfect-set theorem. In particular it does
not make the original Lemma 49 or Theorem 50 true by itself. H was not
needed for R1/R2; it may matter for the still-missing uniform refinement.

### Finite endpoint convention

For a finite length N, use derivative nodes (u,s) at n<=N and let Terminal
be the length-N nodes of A_0. Define instead

```
D_N(A) = (A intersect Terminal)
         union {v in A of length n<N : some beta<kappa has
                          S_A(v,beta) not contained in L[r,u]},
R_N(A) = {v in D_N(A) : every predecessor of v belongs to D_N(A)}.
```

For clarity, the finite-length tree presentation has level m nodes
((t_i:i<min(m,N)),s), with t_i in 2^m and s in kappa^m. Its branch condition
tests the first m bits of coordinates i<min(m,N), together with b restricted
to m. Define A_0 at coordinate length n<=N using z in X^N and a FULL
b in kappa^omega witnessing that presentation of Y; a derivative terminal
carries only b restricted to N. Thus a terminal in A_0 already guarantees
u in Y, even though its finite ordinal string alone is not a complete
witness. The same simultaneous
induction proves survival, using the Terminal clause at n=N. Conversely a
root at the fixed point can be extended N times outside L[r,u] to a terminal,
which belongs to A_0 and hence has a full T-witness. This repairs the finite
endpoint convention only; it is not a new proof of Proposition 42.

### Two obstruction tests

**Fixed-first-coordinate test.** Let c=0^omega, r recursive, q the full
condition, Y={z:z_0=c}, and use a dummy all-zero ordinal witness. The root's
only next real is c in L[r]. Thus the root is absent from D(A_0), and every
node is absent from R(A_0) because its root predecessor is absent. Therefore
A_1 is empty. The original counterexample's surviving descendants cannot
give a false positive in the repaired rooted recursion.

**Diagonal-fibre test.** Let Y={z:z_1=z_0}, again with dummy witness and
unrestricted later coordinates. Every length-one node (u,s) has only
x=u_0 as its next real, which belongs to L[r,u]. Thus no such node survives
D(A_0); the rooted pruning deletes all their descendants as well. At most
the root survives A_1, and it has no successors there, so A_2 is empty.
The ordinary perfect diagonal in the first two coordinates therefore does
not count as an iterated perfect set or give a rooted fixed-point witness.

For N=1 and Y=X, terminal nodes are retained. If a nonconstructible real
over r exists, the root is retained too. The repaired finite convention
therefore passes the specific endpoint test that the uncorrected rule fails.

## 2. Why this does not repair representation at derivative limits

R is an operation on collections of finite lists of WHOLE reals and
ordinal values. Predecessor closure of A_alpha is a combinatorial property
of that collection. It does not turn A_alpha into a finite-bit tree coded
in L[r], and does not prove that A_alpha is a projection of such a tree.

The J1 report's arbitrary-intersection obstruction remains applicable.
Intersecting actual subtrees of one fixed finite-node tree would be a
legitimate common-tree operation. Intersecting independently existential
projections is different. R1/R2 supply no choice of coherent representatives
on a fixed finite-node tree through all derivative stages. Even knowing
that theta is a set ordinal supplies no code for A_theta in L[r].

Accordingly there is no application of Mansfield to the stabilized sections
in this note. That step needs a new representation or regularity theorem.

## 3. An explicit sufficient fusion certificate

The following replaces the vague phrase 'dovetail over all finite
assignments' by countably many finite tables. Existence of these tables
is NOT derived from R1/R2. The statement here is the sufficient-certificate
implication, including nonanticipation and absolute containment.

Work with lambda=omega and the fixed T of Section 1. For m>=1 choose
nondecreasing positive integers k_m,d_m,l_m, with k_m>=m, d_m>=m,
l_m>=m and all three unbounded. Let

```
E_m = (2^(d_m))^(k_m).
```

These are finite rectangular grids of input strings. E_(m+1) restricts
to E_m by retaining the first k_m coordinates and first d_m bits.
For every sigma in E_m specify output strings

```
t_(m,i)(sigma) in 2^(l_m),    for i<m,
v_m(sigma) in kappa^m.
```

Require all of the following finite-table conditions.

1. **Coherence.** At a refinement tau in E_(m+1), each t_(m+1,i)(tau)
   extends t_(m,i)(tau restricted to E_m), for i<m. Also v_(m+1)(tau)
   extends v_m(tau restricted to E_m).
2. **Nonanticipation.** If sigma,tau in E_m agree on their first i+1
   coordinates, then t_(m,i)(sigma)=t_(m,i)(tau). Ordinal labels v_m
   may depend on the whole finite grid; they need not be nonanticipating.
3. **Fibre separation.** If sigma,tau in E_m agree on coordinates <i
   and their i-th input strings differ already in their first m bits,
   then t_(m,i)(sigma) and t_(m,i)(tau) are incompatible binary strings.
4. **T-membership.** For every sigma in E_m,
   ((t_(m,i)(sigma) restricted to m : i<m),v_m(sigma)) belongs to T.

The grid parameters k_m and d_m are allowed to increase: arbitrary
continuity does not justify insisting that output/witness depth m depend
on exactly the first m bits of exactly the first m input coordinates.
In particular the witness labels may need finitely many later coordinates.

**Proposition C1 (proved here).** Such a certificate determines a closed
iterated perfect subset q' of p[T]. Its containment in p[T] holds for
new branches in any outer universe containing the same certificate and T.

**Proof.** For a in X^omega, let a[m] be its finite grid point in E_m.
Define

```
F(a)_i = union_(m>i) t_(m,i)(a[m]),
b(a)   = union_m v_m(a[m]).
```

Coherence and unbounded l_m make each F(a)_i a real; the labels give a
full ordinal witness b(a). The finite tables make F continuous. By
nonanticipation F(a)_i depends only on a restricted to i+1. Fix the
earlier inputs a restricted to i and two distinct choices x,y at coordinate
i. Choose m>i so that their first m bits differ. The corresponding grid
points agree on coordinates <i, so fibre separation gives distinct output
reals. Thus, for fixed earlier inputs, the i-th coordinate map is a
continuous injection of Cantor space and its image is a nonempty perfect
set.

F is globally injective: for different input sequences take their least
differing coordinate i and use that fibre argument. Compactness of X^omega
and the Hausdorff product topology make F a homeomorphism onto its closed
image q'. It preserves, and reflects, equality of every finite initial
coordinate segment. Reflection follows inductively: equality of the first
i output coordinates identifies the first i input coordinates, and then
fibre injectivity identifies coordinate i.

Consequently the first i output coordinates are themselves a continuous
homeomorphic image of X^i. Expressing the next fibre in terms of these
earlier output coordinates by that inverse homeomorphism gives a continuous
map of nonempty perfect compact fibres: joint continuity on a compact
domain makes the image sets vary continuously in the Hausdorff metric.
This is the required iterated
perfect-set structure, not merely an ordinary perfect image in the coded
product space.

Finally, finite-table T-membership gives every level-m node of (F(a),b(a))
in T, so (F(a),b(a)) belongs to [T]. Thus q' is contained in p[T], which
was defined to include the original q restriction. The same construction
works for new a in an outer universe: each a[m] is still one of the OLD
finitely many grid points, the output/witness unions are coherent, and
all finite T-tests still hold. No new choice of a pointwise embedding or
ordinal label is needed. The inverse-map/fibre arguments are likewise
proved from the finite certificate, so the conclusion persists. F is the
continuous-map code supplied by the same finite tables, reinterpreted on
new inputs. Here q' means the closed-set code reinterpreted in the outer
universe, including its new branches, not merely the old collection of
ground-model points.
QED.

Each stage has only finitely many cells and finitely many ordinal entries.
There are countably many stages; no enumeration of all finite assignments
from an uncountable ordinal alphabet is used. The certificate is a set of
countably many finite tables. This alone does NOT prove a projective
complexity bound or a real coding for arbitrary ordinal labels. Such an
encoding must be justified separately for the actual Shoenfield tree.

**Tests.** No such certificate can land in the fixed-first-coordinate set:
fibre separation at coordinate 0 makes that output vary injectively. Nor
can it land in the diagonal-fibre set: fix the first input coordinate and
vary the second; nonanticipation fixes output 0 whereas fibre separation
changes output 1. Hence the two reported obstructions cannot be certified
as iterated perfect sets by C1.

**Still missing:** a theorem deriving this certificate, or another equally
precise iterated-perfect refinement, from H plus a strongly-new branch.
No such theorem is proved in this pass. In particular the last paragraph
of the original Lemma 49 sketch is justified only AFTER these coherent
labels have actually been supplied.

## 4. Bounded source check and the Fubini-ideal alternative

I looked for an existing countable-iteration ideal formulation as an
alternative to the invalid arbitrary-projection-intersection argument.
The following are primary mathematical sources, read only for the stated
scope in this pass:

- V. Kanovei, *Non-Glimm–Effros equivalence relations at second projective
  level*, Fundamenta Mathematicae 154 (1997), Section 1, printed page 6:
  [PDF](https://matwbn.icm.edu.pl/ksiazki/fm/fm154/fm15411.pdf).
  The indexed PDF excerpt of the definition was read; a direct full-PDF
  fetch returned 403. The definition of iterated perfect sets uses a homeomorphism preserving
  and reflecting equality on initial coordinate segments. This supports
  the structural criterion checked directly in C1; it is not an invocation
  of a new Sigma-1-2 perfect-set theorem.
- V. Kanovei, M. Sabok and J. Zapletal, *Canonical Ramsey Theory on Polish
  Spaces*, available manuscript, Section 3.1, printed page 33:
  [PDF](https://www.cs.umd.edu/~gasarch/COURSES/752/S26/BOOKS/CanRamseyPolishSpaces.pdf#page=37).
  This identifies the countable Sacks iteration ideal with a transfinite
  Fubini power of the countable ideal. The manuscript is an earlier,
  shorter version; section numbers must not be silently transferred to
  later versions.
- Jonathan Schilhan, *Sigma-1-3 sets in the Sacks model*, v1, Section 2:
  [HTML](https://arxiv.org/html/2506.15308v1). Its iterated-perfect-set
  presentation is contextual input already named in the original note,
  not a proof that H implies the desired iterated Mansfield theorem.

A search also located later book excerpts discussing Fubini iterations,
but the full relevant text was not accessible through the attempted links.
No theorem inferred from a search snippet is used in R1/R2/C1.

**Finding:** this pass did not verify a Fubini theorem with the actual
Sigma-1-2 hypothesis and conclusions of M_omega, under assumptions that
follow from H. A theorem stated only for Borel or analytic positive sets
would not by itself settle that question. Likewise, identifying the
iteration with a quotient ideal does not prove that a strongly-new
sequence belongs to an ideal-positive definable subset, or produce the
needed continuous witnesses. The proposed ideal route remains a research
lead, not a repaired application.

### Ordinal-bound coding is an extra parameter, not a free change

Suppose an ordinal bound on a Shoenfield witness is countable in W and a
real c is chosen to code it. Strong newness over r does NOT automatically
imply strong newness over r joined with c. Even a code for the fixed order
type omega can encode z_0: permute the pairs {2n,2n+1}, swapping their
order exactly when z_0(n)=1, and use the resulting order on omega as the
code. Its order type is omega, but comparisons within each pair recover
z_0. Hence z_0 belongs to L[r,c], and the first strong-newness test fails.
This is not a proof that every code is bad (for omega there is also a
constructible good code). It shows why an arbitrary external choice is
insufficient. When c belongs to L[r], by contrast, L[r,c,u]=L[r,u], so
there is no loss of strong newness. A reduction requiring an external code
must prove a suitable parameter-preservation property, not merely that a
code exists.

## 5. Outcome and next bounded task

**Proved in this pass:** rooted survival R1; exact strongly-new-branch/root
equivalence R2 with explicit fixed witness convention; the finite terminal
variant; the two obstruction calculations; and the explicit sufficient
finite-table certificate C1 with nonanticipating perfect fibres and
outer-universe containment.

**Not proved:** a finite-node constructible representation of the rooted
derivatives through the needed limits; extraction of the C1 certificate
from H and strong newness; M_omega, Theorem 50, Lemma G', or the headline
conjecture. The current main statuses must remain unestablished/conditional.
These are originating-agent paper proofs, not Lean verification or a fresh
independent-agent audit.

**Parent-review checkpoint, 2026-11-30.** The parent read the R1/R2
induction/fixed-point construction and the C1 nonanticipating injection
argument, and requested the explicit outer-universe code/Q-constraint
clarifications now supplied. This was a preliminary scope/argument read,
not an independent referee audit or validation of a complete J1 repair.
It does not change the unestablished status of M_omega or Theorem 50.

**Proposed next bounded task:** address the analytic case alone, first with
a closed/analytic set B coded in L[r]. Seek an EFFECTIVE countable-Sacks
Fubini dichotomy: either B has an iterated perfect refinement, or B is
covered by countably many next-coordinate obstruction relations whose
sections at u are contained in L[r,u]. All relevant codes must remain in
L[r] or be otherwise justified from the existing parameters. If such a
dichotomy is found, prove it excludes a strongly-new branch and produces
coherent witnesses. Only after that ask whether the required analytic
piece of a Sigma-1-2 set has a code in L[r]. That last passage is not
automatic, especially when the relevant countable ordinal has no code in
L[r]. Do not retry an unrestricted intersection of projections or assume
iterated regularity equivalent to the desired result.

No original source, checklist, queue file, proof-status label, or Jensen
file was edited. This note is the bounded first-pass output for parent review.
