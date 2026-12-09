# J2 safe endpoints and weak selection: fourth bounded pass

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Started 2026-11-30. This pass uses the normalized persistent-side template
specified in the frozen normalization notes, committed in PR #75 at
`fa83c24963583f75599aca3002b7dba1669ee385`. The source baseline is main
`8e92f1d052eb8eb04bd10f516d479369961a340a`. Earlier J2 notes remain frozen.
Jensen remains paused. No source/checklist/queue edit, publication or
unrelated audit is authorized by this note.

**Fresh-review disposition, 2026-11-30.** The
[independent report](J2-SAFE-ENDPOINT-INDEPENDENT-REVIEW.md) audits frozen
commit `698ebac8a11d22d8abb5203f681a505474ac7201` / blob
`c4eead0ea497ca739ecaf257e4b0a7c27bb9f009`. It supports Lemmas S/L,
Proposition A and the P-to-A projection for the specified template. Its
wording qualification is incorporated below: inactivity of the designated
shooting coordinate does not itself prove stationarity preservation.
The actual coding quotient, full-P preservation and downstream conclusions
remain unproved. This is a paper review, not Lean or human-referee verification.

## 1. Scope and the actual available safe target

Use kappa=omega2, mu=omega3 and the fixed local persistent-side block
iteration of the normalization pass. All construction remains in L.
The stationary family <S_beta:beta<omega4> lies in mu intersect cof(kappa)
and has pairwise nonstationary intersections. The kill index map
rho=xi(alpha,n,gamma) is taken to be injective, as required for the source's
pairing/certificate interpretation. A kill coordinate for rho is active
exactly when gamma belongs to the corresponding low tree T_alpha,n.

The fixed-base hypothesis needed here is

```
p_low forces gamma0 not in T_alpha0,n0,
rho = xi(alpha0,n0,gamma0).
```

Then S_rho's designated shooting coordinate remains inactive below p.
Injectivity prevents another coordinate from being its designated shooter;
this alone does NOT assert stationarity preservation through other factors.
That requires the later low-plus-kill argument, and full coding preservation
remains open. An ordinary dense extension z<=p cannot
reverse that low-tree decision. In particular the pure order does not
need to change p_low to retain this fact.

This is the ACTUAL premise used when proving preservation of an unkilled
target, not a new globally reserved stationary set. The source does not
specify an unused target that one may silently reserve for every fixed p.
If p_low has not decided a particular absent tree node, this premise must
not be asserted for that p merely because the generic tree eventually
omits some node.

**Dense initial bases, before freezing.** The usual Jech block forces
countable tree levels and preserves omega1. The ground candidate nodes
at level omega form a set of size omega1, so the generic tree cannot
contain all of them. Below any low condition an ordinary extension can
therefore decide some ground gamma at that level absent. Alternatively,
extend the countable tree condition beyond that level and choose a node
outside its now fixed countable level. Activating one low block if needed
preserves countable support. This makes safe bases ordinarily dense, but
is NOT a pure extension of an already frozen low condition. The argument
below is conditional on having selected the safe base in advance.

## 2. Safe auxiliary elementary models

Choose regular theta<Theta large enough that H_theta contains the forcing
and all the objects in use, while H_theta itself and the relevant model
constructions belong to H_Theta. Let M elementary in H_Theta, with
|M|=kappa, kappa subset M, kappa in M, and M^(<kappa) subset M. All these
are ground-L models. Include theta, p, E, the block data and rho in M.

**Lemma S (proved, using the reviewed diagonal selection).** There exists
N elementary in H_theta such that

```
|N|=kappa, kappa subset N, N^(<kappa) subset N,
p,E,rho and all fixed forcing data belong to N,
delta=N intersect mu is in S_rho,
delta is not in S_beta for every beta in N intersect omega4, beta!=rho.
```

Moreover one may choose N in M. Then N subset M, delta in M, and
delta<M intersect mu.

**Proof of existence.** This is the same ground-L diagonal argument as
J2 item 17c, applied to the target S_rho and the specified additional
parameters. Build an increasing mu-chain N_j of size-kappa models closed
under <kappa sequences, continuous at indices of cofinality kappa. The
union A of their target indices has size mu; enumerate it by e:mu->A.
Club closure points of the enumeration and entry-stage maps give, at
the relevant cofinality-kappa indices j,

```
N_j intersect mu=j,
N_j intersect A={e(beta):beta<j}.
```

For e(beta)!=rho choose a club C_beta avoiding S_rho intersect
S_e(beta). The diagonal intersection of these clubs is club in mu.
Choose j in its intersection with the closure club and S_rho. Then
N=N_j has the required safety. Closure under <kappa sequences follows
from the usual Skolem construction under kappa^(<kappa)=kappa and
continuity at cofinality kappa. No disjointness of all the S_beta is used.

This proves a set-sized existence assertion in H_Theta from parameters
in M. Elementarity supplies such N in M. Since |N|=kappa and kappa subset
M, an enumeration of N of length kappa in M shows N subset M. The cut
delta=N intersect mu is definable from N,mu and hence is in M; it is below
M intersect mu. All relevant sequences/models lie in the chosen H_Theta,
so the closure and intersection assertions are actual ones, not merely
closure under a smaller transitive model's sequences. QED.

For completeness, N intersect mu is an initial segment: if beta belongs
to that intersection, an enumeration of beta of length <=kappa in N,
together with kappa subset N, puts all smaller ordinals in N. Its
cofinality is kappa. A shorter cofinal sequence would belong to N by
<kappa closure and recover delta in N, a contradiction; its cardinality
is at most kappa.

The existence of N does not require external r or its high side labels
as parameters. This is why it is anticipatable by an outer construction.

## 3. A scheduled kappa-stage lower bound internal to M

**Lemma L (proved).** Let a pure decreasing sequence <v_xi:xi<kappa>
of normalized P-conditions lie in N, with v_0=p and all frozen names
equal to p's. Suppose each potentially active kill coordinate indexed in
N receives endpoint-extension requirements cofinal in delta. Then its
coordinatewise union, with delta appended on each active coordinate, is
a valid pure lower bound v*. If the sequence and schedule are selected
from parameters in M as below, v* belongs to M.

**Why every stage's club is below delta.** For alpha in N the local low
poset R_alpha is in N and has size <kappa. An R_alpha-name in N for a
bounded subset of mu has, below the current low condition, a uniform
bound b<mu: choose a maximal antichain deciding its supremum; the set of
possible values has size <kappa. This bound can be selected in N by
elementarity, so b<delta. Thus every stage's club values lie below delta,
uniformly in the local low generic. Merely saying a name belongs to N
would not by itself supply this value bound.

**The schedule.** The potential kill-coordinate indices in N form a set
of size <=kappa. So do the bounds below delta. Because N,delta belong
to M, an enumeration in M of all pairs (coordinate,bound) has length
kappa. Its individual values belong to N, even if the whole enumeration
does not. At a scheduled pair (iota,b), purely extend the club name at
iota so that its maximum is above b whenever that coordinate is active.
One can append a successor above its old maximum and b; a successor is
outside the target in cof(kappa). On the inactive low branch keep the
trivial entry. This is a local low-name operation and requires no new
low condition. An element of N realizing it exists by elementarity.

At proper limits below kappa use the proved <kappa pure closure. The
previous sequence is a <kappa list of elements of N and is in N, so a
lower bound can again be selected in N. This can be interleaved with the
greedy dense-set steps when those steps exist. The support may acquire
kappa kill coordinates over the whole schedule, which is allowed; no
frozen low/high/bottom support grows.

**Final validity.** Each active club union is cofinal in delta by the
schedule. No new limit point below delta is missing: a later stage has
maximum above any such candidate, after which end-extension fixes the
earlier segment and its closure. The only new final limit point is delta.
Its target index belongs to N. It is not rho, because p_low already
forces that coordinate inactive; every other target avoids delta by
Lemma S. Thus appending delta is legitimate. The total kill support is
<=kappa. Each union is still a local R_alpha-name, with ground sequence
coefficients; it does not consult other block generics. All frozen names
remain unchanged, so their forced validity persists under the stronger
club part. This proves v*<=*v_xi for every xi.

To obtain internality in M, choose enumerations of N and the schedule in
M, and use them to select the first available witnesses to each step.
Every proper stage's parameters are in N; the relevant existence tests
are the actual H_theta tests. The full length-kappa recursion is a
set definable in H_Theta from those M-parameters, even though it need not
belong to N. It and the final local union names can therefore be chosen
in M. In particular v* belongs to M. No closure of M under arbitrary
kappa sequences has been assumed. QED.

This solves the previously identified endpoint/internality issue for
ONE suitably scheduled run. It is a club lower-bound statement, not yet
the required weak predensity preparation.

## 4. The selection problem survives one safe run

The second-pass greedy construction picks z_xi in E with pairwise
incompatible frozen shadows, and resets the base's frozen part after
each choice. The schedule in Lemma L can be inserted between those
steps without losing earlier club alignment. If the greedy construction
stops before kappa, its selected family is shadow-predense below the
current base, and the desired preparation follows there. But nothing
proved forces that stopping.

**Concrete test: a safe run can end with a nonmaximal family.** Let the
base have trivial high/bottom data, and fix one high coordinate in N.
Take E to require a nonempty stem at that coordinate (an open dense
requirement). For kappa stages let the greedy step choose singleton
stems {beta}, with empty side sets, enumerating all 0<beta<kappa. These
are pairwise incompatible because of end-extension. Such choices can
be made in N and with the currently extended club part. Resetting after
each keeps the pure base's high entry trivial. The endpoint schedule can
still be carried out, giving v* in M by Lemma L.

Yet the actual extension of v* with high stem {0}, empty side set and
unchanged remaining data is incompatible with every chosen singleton.
Thus the kappa-sized selected family is not shadow-predense below v*.
This is a counterexample to declaring that particular run successful,
NOT a counterexample to O(E,p): in this example another family including
the omitted first stem is available. It shows exactly why kappa+-cc,
which permits kappa-sized antichains, does not certify maximality after
one safe kappa-stage run.

Choosing a fresh auxiliary safe N after every unsuccessful run is not an
automatic repair either. Safe endpoints themselves need not form a
closed set. For example fix another target S_beta. The set
S_rho minus S_beta is stationary, so choose
gamma in S_beta intersect acc(S_rho minus S_beta). Select kappa many
points delta_xi in S_rho minus S_beta cofinal in gamma. Closing each
proper prefix adds only limit points of cofinality <kappa, hence none
in S_beta. This yields an end-extension chain of allowed clubs, each
ending at an individually safe delta_xi. Their final union is cofinal
in gamma, which belongs to S_beta; it has no lower bound. A larger safe
endpoint cannot remove that forbidden internal limit point.

This example does not say every carefully designed sequence of auxiliary
models fails. It rules out treating a succession of safe endpoints as
arbitrary pure kappa-closure or as a reason that a longer greedy recursion
can continue. A successful recursion must control those accumulation
points as well as choose each endpoint safely.

## 5. One alternative: factor the low-plus-kill forcing

This is the only alternative considered in this pass. Let A be the
mixed product with just the low and kill coordinates, deleting the high
and bottom coding. The restriction map P->A is an ordinary complete
projection for this template: given a stronger lower restriction, keep
the old tail names. Their validity persists by monotonicity, and the
same support bounds still hold. Thus P has the corresponding coding
quotient over an A-generic extension. This does not identify that quotient
with a freshly enlarged full product or a free shadow.

### 5.1 The weaker dense-set assertion is provable for A

**Proposition A (proved).** Suppose p's fixed low part omits the specified
gamma0, and M has a safe cut i=M intersect mu for S_rho as above. The
scheduled pure fusion of length kappa through M's pure dense families
produces an (M,A)-generic q_A.

**Proof.** The safe endpoint proof is Lemma L with M in place of N
(q_A need not itself belong to M). Let r<=q_A and E in M open dense.
Set K=supp_low(r) intersect M. It is countable, contains p's low support,
and belongs to M. At alpha in K, the individual r_alpha belongs to M:
R_alpha is in M, has size <kappa, and kappa subset M puts every element
of R_alpha in M. The countable tuple a=r_low restricted to K is therefore
in M. No analogous assertion about external high side data is used.

Define O(E,K,a,p) to consist of pure bases v<=*p for which there exists
z in E below p satisfying: z_low extends a on K, and v's club part
extends z's under every compatible common low extension. This predicate
uses only parameters in M.

O is pure dense. Given t<=*p, replace its low part by a on K, keeping
its club names. This is an ordinary condition w<=t: a strengthens
p's low part on the entire old low support. Choose z in E below w.
The local reset lemma produces v<=*t with club alignment to z; z_low
extends a as required. All mixing is within the relevant low block.

The fusion anticipates O because it belongs to M. Choose an encountered
v in M with q_A<=v. Its witness z can be chosen in E intersect M by
elementarity. Since z's low support is countable it lies inside M. Its
overlap with r's low support is K, where z_low extends r_low. Their
remaining low coordinates are disjoint. Combine z's low entries with
r's outside M to obtain a common low extension b of countable support.

Keep r's club part. Below b it extends q_A's, then v's, then z's club
part by the alignment predicate. It remains a valid local-name family
and its support is r's <=kappa support. This gives y<=r,z in A. Thus
E intersect M is predense below q_A. QED.

This establishes the low-plus-kill master argument without the greedy
shadow-antichain construction. It is not the full P argument: the high
coding restriction of r on internal blocks may contain external side
labels and does not yield the internal parameter a used here.

### 5.2 What the factor alternative would still need

One could finish a preservation argument if the lower A stage preserved
the relevant cardinals/stationary set and forced its ACTUAL coding
quotient to be mu-cc. The quotient chain condition would preserve that
stationary set, and a corresponding quotient genericity argument could
be used for the full model calculation. This pass does not prove that
quotient assertion.

In particular, the ground free shadow's mu-Knaster property cannot simply
be transferred through A. The lower stage intentionally kills stationary
sets at mu and is not mu-cc. Its available quotient closure is only
<kappa, not the stronger pure closure that failed in the earlier notes.
Neither the shadow count nor no new <kappa ordinal data by itself proves
preservation of mu-chain conditions for the actual global coding quotient.
The actual quotient also carries the Z-admissibility and block-local-name
restrictions; it is not the free poset that ignores those constraints.
No literal small-block Q29 bound is used here.

## 6. Outcome and next exact obligation

| Item | Status in this pass |
|---|---|
| Existing inactive shooting target below a specified fixed low base | Checked: use its forced absent tree node; this alone does not assert stationarity preservation |
| Arbitrary fixed base has that specific decision | Not assumed; safe bases can be selected by an initial ordinary extension before freezing |
| Auxiliary N in outer M with safe delta | Lemma S proved using diagonal/normality selection and elementarity |
| Support/name bounds and cofinal endpoint schedules | Explicit in Lemma L |
| Internal lower bound for one scheduled kappa-stage run | Proved; does not certify maximality of its selected family |
| One run automatically gives O(E,p) | False as a general inference; singleton-stem test shows the gap |
| Concatenating safe runs gives arbitrary pure closure | False as a general inference; safe endpoints can accumulate at a forbidden point |
| Low-plus-kill A master-condition argument | Proposition A proved for the stated template and safe base |
| Actual coding quotient mu-cc | **Not proved** |
| Full weak preparation O(E,p), full P-master condition | **Open** |
| Source-specific Z/model realization and global bottom preservation | Separate remaining obligations |
| Lemma L4 / Theorem 28 | **Conditional / unestablished**, unchanged |

The next exact obligation is either a weak selection argument controlling
the unresolved maximality/accumulation issue, or a proof of mu-cc for the
actual coding quotient over the lower A stage. The latter is a specific
factor-preservation problem, not a consequence of the free shadow's
ground chain condition. No further alternative was attempted here.

These are originating-agent paper arguments for parent review. No Lean
build, mathematical computation, source/checklist/queue edit, commit,
publication, further delegation or Jensen work was performed by this
agent. Earlier notes remain frozen, and no source status is upgraded.
