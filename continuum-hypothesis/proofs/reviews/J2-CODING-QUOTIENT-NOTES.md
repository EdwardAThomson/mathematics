# J2 actual coding quotient: fifth bounded pass

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Date: 2026-11-30. These are originating-agent paper arguments for review,
not an independent audit or Lean verification. Jensen remains paused.
No source, checklist, queue, earlier note or proof-status label is edited.

## 1. Frozen inputs and exact scope

Current fetched main is `07c6b06eecdd6e3bc41292eea7cbca8a948b7e9c`.
Its Sections 5m-5p retain the unestablished L4/Theorem 28 status. The
mathematical input here is the precisely specified persistent-side block
product in the four J2 repair notes at verified PR #75 head
`2835801fe501496a1cfa0bb788c4cd15537f9b2c`, together with
`J2-SAFE-ENDPOINT-INDEPENDENT-REVIEW.md` at that head. This pass reads
committed objects without switching the shared checkout.

The fresh review supports normalization, the low-plus-kill master
argument and the P-to-A complete projection for this template. Its
clarification is essential: a forced absent tree node makes its unique
designated kill coordinate inactive. Inactivity alone is not a
stationary-preservation theorem. The reviewed master construction uses
the separate diagonal safe-model argument.

All forcing data below are fixed in L. Set kappa=omega2, mu=omega3 and
I=omega4. Each block is

```
K_alpha = R_alpha * C_alpha * H_alpha * D_alpha.
```

Here R_alpha is the specified countably closed, size-omega1 local Jech
block; C_alpha shoots the selected closed bounded sets in mu, avoiding
fixed targets contained in cof(kappa), with at most kappa local kill
coordinates; H_alpha is the countable high persistent-side coding of
fixed local R_alpha*C_alpha-names Z_alpha,n subset mu; D_alpha is the
countable bottom persistent-side coding of the resulting X_alpha,n subset
kappa. High stems and side sets have size <kappa. Bottom stems and side
sets are countable. The actual order is the local iteration order:
stems end-extend, side sets increase, and new stem points avoid the old
protected almost-disjoint sets.

P is the suborder of the GROUND product of these local iterations with
countable low support, kill support <=kappa, high support <kappa, and
countable bottom support. Names are block-local. A deletes high and
bottom coordinates. The reviewed projection rho:P->A retains precisely
the low and kill data. It has the strong lifting property

```
a <= rho(p)  ==>  exists p'<=p with rho(p')=a,
```

by retaining p's old tail names under the stronger lower prefix.

Use the normalized dense presentation D from the third-pass notes:
clubs are local R_alpha-names, high pairs are local R_alpha-names,
bottom tuples are ground tuples, and high first-stem names belong to
fixed canonical families of size <=kappa. Fix the decoding maps and
syntactic lifts as ground forcing data. Normalization is an ordinary
dense extension, not pure closure. Earlier notes' bounds give a set-sized
canonical presentation of P and A of size at most omega4. Arbitrary
iteration-name aliases can be replaced by their representatives whenever
needed; this does not enlarge the forcing or its support bounds.

Every theorem below is for this template and EVERY fixed choice of the
local Z-names. It does not identify the intended source-specific encoding
with those data or verify its formula/certificate interpretation.

## 2. Cardinal prerequisites for A

### 2.1 The low product and term product preserve kappa

Let R be the countable-support product of the R_alpha. In L it is
countably closed and kappa-Knaster. For the latter assertion, a
kappa-sized family of countable supports has a kappa-sized Delta system
under CH. On its countable root there are at most

```
(omega1)^omega = omega1 < kappa
```

assignments of local low conditions. Thin to equality there and take
unions off the root. Thus R preserves omega1, kappa, mu and the
regularity of kappa and mu.

For each alpha let T_alpha consist of canonical TOTAL R_alpha-names
tau with 1_R_alpha forcing tau in C_alpha, ordered by

```
sigma <=_term tau iff 1_R_alpha forces sigma <= tau.
```

The local club-closure lemma supplies <kappa-closure of T_alpha: for
a ground descending list of length lambda<kappa, R_alpha forces the
list has a club lower bound, and the maximum principle selects a total
name for one. This involves no low strengthening. Canonical equivalent
representatives can then be chosen.

Let T be the product of these term orders with global kill support
<=kappa. It is <kappa-closed in L. A union of <kappa many supports of
size <=kappa has size <=kappa, and the local term lower bounds give its
values. The nontrivial block support also has size <=kappa; each block
has at most kappa internal kill coordinates.

There is a complete projection R x T -> A, preserving the low projection.
To see this in the precise local-name setting, send (u,tau) to the same
low conditions and club names. For an arbitrary a in A, its club names
are only required valid below their local low conditions. Fill them in
with the trivial club condition off those low conditions, by a local
antichain mix. They become total term names agreeing with a where
needed. This proves surjectivity modulo forcing equivalence.

For lifting, suppose a' is stronger than the image of (u,tau). Its low
part u' strengthens u. At alpha, locally mix a'_alpha's club name on
the branch u'_alpha and tau_alpha on a maximal antichain off that
branch. The resulting sigma_alpha is forced by 1_R_alpha to extend
tau_alpha, while u'_alpha forces sigma_alpha equal to a'_alpha's club
name. Hence (u',sigma) is a product extension whose image is equivalent
to a'. New term support is contained in the union of the old term and
a' kill supports, still <=kappa. Low support is precisely u', hence
countable. No mixing may consult another block's low generic.

This is the usual term-forcing projection, with its local/support
details made explicit here; compare [Unger, Definition 2.8 and the
following projection observation](https://www.math.cmu.edu/~sunger/Revised-MoreonCF.pdf).
The closure just proved uses descending sequences, so does not require
his stronger directed-closure hypothesis in Proposition 2.11.

Easton's lemma, applied to R kappa-cc and T <kappa-closed, says that
the GROUND T is <kappa-distributive in the R extension. See [Levine,
Lemma 6.6.10, with the <kappa convention in Definition 6.6.2](https://home.mathematik.uni-freiburg.de/maxwell/coursenotes-settheoryandindependenceproofs.pdf).
Thus R x T adds no <kappa ordinal sequences after its R stage. A is an
intermediate extension with that SAME R-generic, since the projection
preserves the low part. Therefore A/R adds no such sequences either.
It follows that A preserves omega1 and regular kappa=omega2. This
argument concerns A only; it is not the still-missing full-P bottom
preservation theorem. It does not say A adds no omega1 sequences over L:
R itself can add them.

### 2.2 A preserves regular mu

Here use the independently checked Proposition A, not a chain condition
for A. Safe initial low bases are ordinarily dense: make one ground tree
node absent before freezing. Its target rho has its unique designated
shooting coordinate inactive below that base. Given any prescribed set
of ground parameters, the reviewed diagonal selection supplies an
elementary M with

```
|M|=kappa, kappa subset M, M^(<kappa) subset M,
i=M intersect mu in S_rho,
i not in S_beta for every other target beta indexed in M.
```

The checked fusion yields an (M,A)-generic q_A below the safe base.
This means E intersect M is predense below q_A for each ground dense
E in M. The construction permits adding arbitrary specified ground
parameters, such as an A-name, to M.

Suppose some a forces that f:kappa->mu is cofinal. First extend a to a
safe base p and choose such M containing p,f and all forcing data. Let
q_A<=p be the master condition. For every xi<kappa, xi is in M. The
dense set deciding f(xi) belongs to M, and master genericity implies

```
q_A forces f(xi) in M intersect mu = i.
```

Consequently q_A forces the whole range bounded by i<mu, a contradiction.
No collapse or singularization of ground mu is possible either: any
cofinal map from an ordinal lambda<mu can be precomposed with a ground
surjection kappa->lambda (or with its range enumeration). This would
give the forbidden cofinal map from kappa. Thus A preserves regular mu.
Together with 2.1 and ground bijections for ordinals between kappa and
mu, mu remains kappa+ in the A extension.

The safe target premise here is the independently reviewed low-tree
setup and globally injective kill-index map. It is not an invented
reserved stationary set and is not inferred from the full unproved L4.

## 3. The actual quotient and its dense normalized suborder

Let G be A-generic over L. Define in L[G]

```
Q_G = {p in P^L : rho(p) in G},
```

with the ORIGINAL ground P order. Its separative quotient, or Boolean
completion, is the coding quotient meant here. Two raw representatives
p,z are compatible precisely when there is y in P^L with

```
y<=_P p,z and rho(y) in G.
```

This criterion is preserved on passing to the separative quotient, so
it suffices to prove its chain condition on raw representatives. A
stronger separative order must not be confused with a newly enlarged
collection of evaluated coding conditions.

Equivalently rho(p) can be required compatible with every g in G.
For a ground a, the ground dense set of conditions extending a or
incompatible with a shows that compatibility with the whole generic
filter implies a in G. Mere compatibility with ONE member of G, or
mere compatibility of p,z somewhere in P, is insufficient.

The ground normalized D remains dense in Q_G. Fix ground p in Q_G.
Below rho(p), the downward closure of

```
{rho(d): d in D, d<=p}
```

is dense: given a<=rho(p), first lift a to p'<=p, then normalize below
p'. Its projection extends a. G meets this dense set below rho(p), so
for some d<=p in D its projection belongs to G. In the final implication
use upward closure of the filter: the member of G may be stronger than
rho(d). This argument is necessary; ordinary ground density alone
would not justify pointwise density in a quotient.

Members of D intersect Q_G are ground condition codes, although a
sequence of them in L[G] can be new. We impose no bound on the number
of new subsets of omega1 and do not thin such a new sequence by a
ground Delta-system argument.

## 4. Ground-code reflection through an A-master condition

The next elementary-model fact is stated explicitly because it is the
replacement for the failed external-side-label reduction.

**Lemma R.** Choose a sufficiently large regular Theta with A,P,D and
the relevant names and enumerations in H_Theta. Let M elementary in
H_Theta be one of the safe ground models above and q_A its A-master
condition. If G contains q_A, put

```
M[G] = {tau^G : tau in M is an A-name in H_Theta}.
```

Then M[G] is elementary in H_Theta^{L[G]}, and

```
M[G] intersect Ord = M intersect Ord,
M[G] intersect D subset M.
```

**Proof.** Take Theta larger than the set forcing's size and the ranks
and sizes of all data. It may be chosen so large that forcing by A
preserves it; the trivial size bound gives a chain condition strictly
below Theta. Names for H_Theta objects can then be taken in H_Theta,
and its forcing theorem and standard witness-name construction apply.

For a formula with parameter names in M, take in M a maximal antichain
deciding its existential statement, with witness names on affirmative
branches. Master genericity makes G meet that antichain in M. If the
statement is true in the extension, its met branch is affirmative;
the witness-name choice can be made in M by elementarity. This is
Tarski-Vaught for M[G].

For an ordinal name tau in M whose value is an ordinal, use instead
the dense set deciding whether it is an ordinal and, on affirmative
branches, its exact value. Where a condition in M decides the value,
that ordinal belongs to M by elementarity. Master genericity supplies
such a condition in G intersect M. Thus no new ordinal enters M[G].
Conversely check names give every ordinal already in M.

Finally fix in M a ground bijection e:chi->D. If d in D belongs to
M[G], its unique ground index e^{-1}(d) is an ordinal in M[G], hence
in M by the preceding paragraph. Evaluation of e then gives d in M.
This final assertion concerns individual GROUND codes. It does not
say a new family of those codes belongs to M. QED.

An equivalent proof can use the forcing/name version of Tarski-Vaught
throughout; no closure of M[G] under new short sequences is assumed.
Only ground M has the <kappa sequence closure used next.

## 5. Compatibility from matching internal first stems

For a normalized ground condition p write

```
supp_cd(p) = supp_high(p) union supp_bottom(p).
```

It has size <kappa. Trivial values at absent coordinates are always
represented by the fixed empty first-stem names.

**Lemma C.** Let M be as above, G contain its A-master condition, and
p,z belong to D intersect Q_G. Suppose z belongs to M and the high
first-stem names and bottom first stems of p and z agree literally at
every block in

```
K = supp_cd(p) intersect M.
```

Then p,z are compatible in the ACTUAL Q_G, regardless of whether their
high side labels belong to M.

**Proof.** Since z is a ground M-element and its coding support has
size <kappa, that support is a subset of M: enumerate it inside M
using an ordinal <kappa and use kappa subset M. Thus all coding overlap
between p,z is contained in K. Choose a in G below both rho(p) and
rho(z), using the directedness of the filter.

Construct a ground condition y with lower restriction EXACTLY a.
At a common high block and each internal n, keep the common first-stem
name and union ONLY the two original high side-set names. The stronger
local low/club prefix a forces each original side set subset Z, so
also their union. Their union has size <kappa. Equal first stems add
no new points relative to either old high condition, hence the
protection clauses are vacuous for this high extension. At a block
where only one high entry is nontrivial, retain it. A top entry on the
other side imposes no protection. This gives actual common high
extensions under a, with names still local to R_alpha.

At common bottom blocks the ground bottom first stems agree. Union
ONLY their original bottom side sets. Each original lower prefix
forced its own side set to be in the actual X_alpha,n; the new high
prefix is a common stronger extension of both original high prefixes.
Iteration monotonicity therefore forces both original bottom side sets
to remain admissible. The common bottom stem adds no new points, so
both protection requirements hold. Off the overlap retain the sole
nontrivial bottom tuple. These tuples remain ground data. In particular
no unrelated substituted high generic is used to justify bottom labels.

High supports are finite unions of <kappa sets, bottom supports finite
unions of countable sets, while y's low and kill supports are a's
countable and <=kappa supports. Thus y belongs to the original ground
mixed-support P, y<=p,z, and rho(y)=a belongs to G. If canonical side
representatives are required, choose equivalent local representatives
for the unions, retaining first-stem names; this changes no support
or forced validity. All three inputs a,p,z are individual ground
conditions. These local union/representative operations are ground
operations on those inputs, so y is a ground condition even though a
was selected from G in the extension. Consequently y witnesses actual quotient
compatibility. QED.

This lemma neither drops external labels nor claims all internal
extensions of a reduction are compatible with p. The first-pass
singleton external-label obstruction therefore does not apply.

## 6. Actual quotient mu-cc

**Theorem Q (originating-agent proof).** For the specified ground-L
persistent-side mixed product and every fixed family of local Z-names,

```
A forces Q_G is mu-cc, where mu=(kappa+)^{L[G]}=omega3^{L[G]}.
```

**Proof.** If false, some a0 forces a sequence F of mu distinct,
pairwise-incompatible members of Q_G. By Section 3, replace each
representative by a stronger member of the ground D. Choice yields a
name for a mu-long antichain of normalized representatives, still
denoted F. The resulting name is ground data; the evaluated sequence
need not be.

Extend a0 ordinarily to a safe low base p_A. Choose a safe M containing
p_A, the name F, D, all canonical stem-family maps and a ground
enumeration of D, as well as the fixed forcing data. Apply Proposition
A to obtain q_A<=p_A. Work in an A-generic extension containing q_A.
Lemmas in Sections 2 and 4 apply, and F belongs to M[G]. Since mu
is preserved and M has size kappa, choose a member p of F with p not
in M.

Although F is a new sequence, p is an individual GROUND normalized
condition. The ground set K=supp_cd(p) intersect M has size <kappa
and is a subset of M. Ground sequence closure therefore gives K in M.
No claim that p's whole restriction to K belongs to M is being made.

At every alpha in K, record just the countable tuple of p's canonical
high first-stem names and ground bottom first stems, including the
fixed trivial values. Each high stem name belongs to M: its canonical
family belongs to M, has size <=kappa in L, and an enumeration in M
with kappa subset M puts every member in M. Each bottom stem is a
ground countable subset of omega1 subset M, and so belongs to M by
closure. The tuple over K has length <kappa, since kappa is regular
and the internal product is countable. Thus its graph t belongs to M.
High side names are deliberately absent from t. The fact that one of
them can contain an eta outside M has no bearing on this conclusion.

In H_Theta^{L[G]} the following statement is true, witnessed by p:

```
there exists z in range(F) intersect D whose high first-stem names
and bottom first stems on K are exactly the recorded tuple t.
```

All parameters F,D,K,t and the decoding functions belong to M[G].
Lemma R supplies such z in M[G]. Because z belongs to ground D,
Lemma R gives z in M. Since p is not in M, z is distinct from p.
They satisfy Lemma C, so are compatible in Q_G. This contradicts F
being an antichain. Hence no condition can force such a sequence. QED.

This proof is a single reflection/compatibility route, with the local
term-factor argument used only to establish the required cardinals.
It makes no use of ground free-shadow mu-Knaster transferring through
A. No Delta-system thinning in L[G], no bound on 2^(omega1) there,
and no closure of the global coding quotient is assumed. Its use of
canonical ground names is substantive: it would not prove the same
theorem for a fresh full product admitting arbitrary new block-family
patterns as conditions.

## 7. Tests, limits and next obligation

The following proof checks are part of this bounded pass.

1. **External singleton label.** At an internal high block allow the
   constant side name {eta} with eta outside M, whenever forced
   admissible. The reflected data still contain only its first stem.
   Lemma C retains eta in y; the proof never puts {eta} in M.
2. **New patterns.** F and the selected index of p can be new after A.
   Only the selected condition p and its stored local names must be
   ground. K and t are formed from p and M in L, not by asserting
   closure of M under a new sequence. The reflected z is ground by
   Lemma R. No new full-product condition is silently introduced.
3. **Projection membership.** The common extension uses a in G and
   has rho(y)=a. Ground P-compatibility alone would not suffice and
   is not the conclusion used.
4. **Stacked labels.** Bottom validity is preserved through an actual
   common HIGH extension with the two original side sets, not through
   a free shadow. Each subsequent admissibility assertion follows
   from forcing monotonicity in its own block.
5. **Literal equality.** First stems in the reflected formula are the
   stored canonical names, not just accidentally equal evaluated sets.
   The proof uses the fixed syntax/lifts from Theorem N and starts
   with its dense normalized suborder.
6. **Supports.** The reflection involves <kappa coding blocks only.
   No requirement to internalize all <=kappa kill support is imposed.
   The common lower restriction handles low/kill overlap; a finite
   union handles high/bottom support. There is no length-kappa coding
   union or forbidden pure endpoint limit.
7. **Cardinals.** A's kappa preservation comes from its own low/term
   projection and Easton lemma. Its mu preservation comes from the
   checked safe master construction. Neither is inferred from full P
   or L4, and no mu-cc of A is asserted.

| Item | Status after this pass |
|---|---|
| Correct raw/separative actual quotient | Defined, with projection-in-G compatibility test |
| Dense ground normalized presentation in that quotient | Proved using complete-projection lifting and genericity |
| A preserves omega1 and regular kappa | Proved by the local-name term-factor argument |
| A preserves regular mu=kappa+ | Proved from the independently checked safe master construction |
| M[G] ground-code reflection | Lemma R proved; uses master genericity, not new-sequence closure |
| Actual quotient mu-cc | Theorem Q proved for the precise persistent-side template; awaiting independent review |
| Source-specific lifted Z and formula/certificate realization | Not supplied or verified here |
| Full weak preparation O(E,p) in its original syntactic form | Not constructed by this quotient proof |
| Full P-master/stationary-preservation consequence | A potential factor consequence; not established as a new theorem in this bounded pass |
| Full-P omega2 preservation/global bottom quotient | Still a separate obligation; mu-cc alone does not preserve kappa |
| Suslin-tree preservation and intended full stage/model | Not established by this pass |
| L4 / Theorem 28 | Remain conditional/unestablished; no source-status upgrade |

The next bounded task should first independently audit Lemma R and the
root-stem reflection in Theorem Q. If those survive, work out the exact
factor master/stationary-preservation consequence and, separately, the
full-P kappa/bottom preservation argument. Even a correct quotient
mu-cc theorem does not identify the intended lifted encoding or discharge
every preservation requirement of L4. No new blanket impossibility or
completion claim is made here.

Primary material consulted for this pass is the pinned J2 notes/review,
the current-main Sections 5m-5p for scope, the term-forcing definition and
projection in Unger's paper, and Easton's lemma with explicit closure
conventions in Levine's course notes. The FFZ September 11, 2012
[preprint, Section 2](https://www.dmg.tuwien.ac.at/zdomskyy/coding_ma_final_2012.pdf)
was read in the earlier bounded passes and by the fresh independent
review; this pass does not silently assume a corrected or stronger
version of its lifted argument. No Lean build or mathematical computation
was performed, and no pre-existing file was edited by this pass.
