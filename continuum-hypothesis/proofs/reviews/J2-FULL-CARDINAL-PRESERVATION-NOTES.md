# J2 full cardinal preservation: sixth bounded pass

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Date: 2026-11-30. These are originating-agent paper proofs, awaiting
independent review. They concern the precisely specified persistent-side
mixed-support template, for arbitrary fixed local Z-names. They do not
establish source-specific encoding, Suslin preservation, L4 or Theorem 28.
Jensen stays paused; no J20 or other queue job is inspected or resumed.
All earlier notes are frozen. Only this new file is created in this pass.

## 1. Frozen inputs and scope

Use merged main `1578644c761ab73e9d167647c5ccc3ed372f3c5e` throughout.
The relevant committed inputs and exact blobs are:

| Input | Git blob |
|---|---|
| J2-NORMALIZATION-NOTES.md | `a09353201b97dbfad84b140e38db89855c8ec918` |
| J2-SAFE-ENDPOINT-SELECTION-NOTES.md, corrected version | `ea2df33effc9ab9f3920302a5bc19d9ba7c05100` |
| J2-CODING-QUOTIENT-NOTES.md | `88aa827faf745a0e8fb9724563d387f2537bca22` |
| J2-QUOTIENT-INDEPENDENT-REVIEW.md | `fb3b774ec763b20edc269ab11e273c0f7a36d539` |

The fresh quotient review was read, including its partial-name/cone
clarification and its distinction between the proved quotient theorem
and the still-separate bottom/cardinal obligation. The normal-form and
local-closure arguments were reread in their committed versions.
Earlier safe-endpoint review and first/second-pass notes remain the
same dependencies described there; their open statuses are not silently
changed. The checkout is not switched or reset. No source/checklist/queue
or proof-status label is edited. No applicable AGENTS.md was found in
the prior ancestor checks or the current tracked-path search.

In L put kappa=omega2, mu=omega3, and I=omega4. For each alpha<I the
fixed local iteration is

```
K_alpha = R_alpha * C_alpha * H_alpha * D_alpha.
```

R_alpha is the countably closed size-omega1 Jech-tree block. C_alpha
shoots closed bounded subsets of mu, of size <=kappa, avoiding its
selected stationary targets contained in cof(kappa), by end-extension.
It has at most kappa internal kill coordinates. H_alpha is the
countable product of persistent-side high codings Q_kappa(B,Z_alpha,n),
where each Z_alpha,n is a FIXED local R_alpha*C_alpha-name for a subset
of mu. D_alpha is the countable product of the bottom codings
Q_omega1(A,X_alpha,n), where X_alpha,n is the corresponding high generic
union. Extension end-extends the stem, enlarges the side set, and avoids
each old protected almost-disjoint set at new stem points. High stems
and side sets have size <kappa; bottom stems and side sets are countable.

P is the original GROUND product of those local iterations, restricted
to countable low support, kill support <=kappa, high support <kappa,
and countable bottom support. All names are block-local. The source's
fixed almost-disjoint families and literal name conventions are retained.
No freshly enlarged full product in a later extension is substituted.

For the reviewed mu-preservation dependency used in Section 7, retain
the SAME ground stationary family <S_beta:beta<I> with pairwise
nonstationary intersections, the globally injective kill-index map,
and the specified Jech setup supplying ordinary dense absent-node
decisions and safe models. This pass does not replace those hypotheses
by an arbitrary family of stationary targets. Sections 2-6 need only
their stated local closure/coding properties, but the final combination
uses the full reviewed A/quotient hypotheses.

Define two ground subforcings:

```
A = P with high and bottom coordinates deleted;
B = P with only bottom coordinates deleted.
```

Use pi_B:P->B for the latter restriction, and pi_R:B->R for the low
restriction, where R is the countable-support product of the R_alpha.
The old rho_A:P->A remains the reviewed low-plus-kill projection.
These definitions make B a forcing, not a new name for a free shadow.

## 2. The local closure input, in the correct universe

The following argument is included to specify exactly what is used for
the term factor. In the R_alpha extension, kappa and mu remain regular
because |R_alpha|=omega1<kappa. The ground target points of cofinality
kappa retain that cofinality. A descending club chain of length
lambda<kappa has coordinatewise union of size <=kappa, bounded in mu.
If a final supremum is missing, its cofinality is at most |lambda|,
so is less than kappa and it avoids the target. Append it. All internal
supports remain <=kappa. Thus C_alpha is <kappa-closed there.

Consequently C_alpha preserves regular kappa and adds no <kappa ordinal
sequences over that local low extension. After evaluating its fixed Z,
H_alpha is <kappa-closed: union the stems and side sets of a chain of
length <kappa. Their sizes stay <kappa, end-extension is retained, and
every old avoidance clause is inherited from a later member of the
chain. The full countable product has the same closure. This proves

```
R_alpha forces C_alpha*H_alpha is <kappa-closed.
```

For clarity, the iteration-closure step uses the usual name argument.
First take a C_alpha lower bound of the projected chain. Below it the
H names form a descending chain; the maximum principle chooses a name
for a high lower bound. This is done in the R_alpha extension. The
fixed Z is not changed during that high forcing. No assertion about
closure of a freshly enlarged global product is involved.

Both local club and high lower bounds can retain the top at every
coordinate that was top throughout the chain. This support-preserving
version will be used in Sections 3 and 6. No length-kappa closure is
asserted: the old forbidden-club-endpoint counterexample still applies.

## 3. A ground term projection onto B

### 3.1 Definition and closure of the term factor

Let Q_alpha denote the local R_alpha-name C_alpha*H_alpha. Its
conditions have a club component and a subsequent C_alpha-name for a
high component. They need not already have the normalized high
R_alpha-name representation. This is the actual post-low iteration.

A total term at alpha is a canonical ground R_alpha-name tau_alpha
with

```
1_R_alpha forces tau_alpha in Q_alpha.
```

Its order is the term order: sigma<=tau when 1_R_alpha forces
sigma<=_Q_alpha tau. Fix equivalent representatives in a set-sized
term presentation. Define T to be the ground product of these terms,
with global kill support <=kappa and global high support <kappa.
Outside those prescribed supports the appropriate component is forced
to be top, using the fixed syntactic top convention. In particular T
does not use kill-sized support for its high terms. The separate
support bounds are part of T's definition.

**Lemma T.** T is <kappa-closed in L.

**Proof.** Given a descending ground list of length lambda<kappa, the
union of its high supports has size <kappa by regularity of kappa.
The union of its kill supports has size <=kappa. At each block in
these supports, R_alpha forces that the corresponding post-low
conditions form a descending lambda-list in Q_alpha. Section 2 and
the maximum principle give a TOTAL R_alpha-name for a lower bound.

If high was top throughout at this block, choose a club lower bound
and keep high top; no high block outside the high-support union is
activated. Choose club lower bounds with top outside the union of
the old local kill supports. At most kappa internal coordinates per
block and at most kappa blocks are involved, so the resulting global
kill support is <=kappa in any case. Outside the union of all block
supports use top. Equivalent canonical representatives can be chosen
without changing those forced top properties. These local terms are
a T lower bound. QED.

This proof handles names over each R_alpha individually. It does not
ask uncountably many low conditions to be strengthened and therefore
does not violate R's countable support.

### 3.2 Complete projection with local mixing

The association of a local R_alpha*Q_alpha condition with its usual
R_alpha*C_alpha*H_alpha condition is the ordinary regrouping of a
finite iteration. Define

```
Phi:R x T -> B
```

by retaining the low field and interpreting each total term as its
post-low iteration field. This map preserves order and the low
projection. The support definitions ensure its image lies in B.

**Lemma P.** Phi is a complete projection, allowing equivalent
canonical aliases for its image.

**Proof: covering conditions.** A B condition b has a low field
u_alpha and a post-low term valid below u_alpha. Take a maximal
R_alpha antichain containing u_alpha. On its u_alpha branch use that
post-low condition, and on all incompatible branches use top. This
local mix is a total term equal to b's old post-low field below
u_alpha. Do this at each supported block. Only b's existing kill and
high supports can be nontrivial, so their sizes remain <=kappa and
<kappa. The low field remains exactly b_low, which is countable.
Thus b has an equivalent image.

**Proof: lifting.** Let b'<=Phi(u,tau) and put u'=b'_low. At each alpha
the local condition u'_alpha forces b'_post,alpha valid and below
tau_alpha in Q_alpha. On a maximal R_alpha antichain containing
u'_alpha, mix b'_post,alpha on that branch with the OLD tau_alpha
on the other branches. Call the result sigma_alpha. Then

```
1_R_alpha forces sigma_alpha<=tau_alpha,
u'_alpha forces sigma_alpha=b'_post,alpha.
```

Consequently (u',sigma)<=(u,tau), and its image is equivalent to b'.
The high support of sigma lies in the union of the old and requested
high supports, a finite union of <kappa sets. Its kill support lies
in the corresponding union of kill supports, of size <=kappa. The
low support is precisely u', hence countable. Names remain local:
no mix tests a global-low-product branch. This proves the lifting
property. QED.

The definition/projection pattern is the general term-forcing mechanism
after [Unger, Definition 2.8](https://www.math.cmu.edu/~sunger/Revised-MoreonCF.pdf).
The separate supports, local mixing and support-preserving closure
above are the additional template checks supplied in this pass.

## 4. What B preserves

The earlier independent reviews check that R is countably closed and
kappa-Knaster in L. For completeness, CH gives a kappa-sized Delta
system among a kappa-family of countable supports. Its countable root
has at most (omega1)^omega=omega1 assignments of local low conditions.
Thinning to equality there gives pairwise compatible conditions.
Coordinatewise local lower bounds show countable closure. Thus R
preserves omega1 and regular kappa, and adds no countable ordinal
sequences or reals. It retains CH.

By Easton's lemma, ground R kappa-cc and ground T <kappa-closed imply
that R forces the GROUND T <kappa-distributive. See [Levine, Lemma
6.6.10 and Definition 6.6.2](https://home.mathematik.uni-freiburg.de/maxwell/coursenotes-settheoryandindependenceproofs.pdf)
for the precise less-than-kappa convention. Closure itself need not
survive after forcing with R; distributivity is what is used.

Phi preserves the low projection, so a B extension is intermediate
between the SAME R extension and an R x T extension. Hence B/R adds
no <kappa ordinal sequences. This is a forcing statement for every
B-generic, by the complete-projection factorization, not just for one
chosen product generic. In particular:

```
B preserves regular kappa=omega2 and omega1;
B adds no countable ordinal sequences over L;
B forces CH.
```

The first conclusion uses R's preservation of regular kappa and no
new shorter cofinal map in the upper extension. The second combines
R's countable closure with B/R distributivity. CH follows from the
unchanged reals and preserved omega1. No restriction on 2^(omega1)
in the B extension is imposed or needed below.

## 5. The actual bottom quotient is kappa-Knaster

### 5.1 Projection, quotient and normalization

The restriction pi_B:P->B is an onto complete projection. Extend any
B-condition by the trivial bottom name. If a<=pi_B(p), retain p's old
bottom names under the stronger local low/club/high prefixes. The
iteration forcing relation preserves validity and gives p'<=p with
pi_B(p')=a. Low/high/kill support comes from a, and bottom support is
p's old countable support. This proves strong lifting without changing
the forcing's local name dependencies.

Let G_B be B-generic over L. The ACTUAL raw bottom quotient is

```
U_G = {p in P^L : pi_B(p) in G_B},
```

with the old P order. Its separative quotient is the bottom quotient
meant here. Compatibility requires a ground y<=p,z with pi_B(y) in
G_B; ground P-compatibility alone is insufficient.

The ground normalized D from Theorem N is pointwise dense in U_G.
For a ground p with pi_B(p) in G_B, consider below pi_B(p) the downward
closure of {pi_B(d):d in D, d<=p}. It is dense: lift any lower B
condition to p', then normalize below p'. G_B meets that dense set,
and upward closure puts the resulting pi_B(d) itself in G_B. Thus
one gets a normalized extension in the actual quotient, not merely
somewhere below p in P. In particular bottom tuples can be taken to
be ground tuples on this dense suborder.

### 5.2 Thinning in the correct extension

Work now IN L[G_B]. By Section 4, omega1 and regular kappa=omega2 are
preserved and CH holds. Take kappa many distinct normalized members
p_i of U_G. Their bottom block supports are countable. The countable
Delta-system lemma under CH supplies a kappa-sized subfamily with
common countable root J. If fewer than kappa distinct supports occur,
regularity first gives kappa many equal supports, which gives the same
conclusion. The thinning is performed here, on a possibly NEW family.

The needed hypothesis of the generalized Delta-system lemma is

```
for every alpha<kappa, |alpha|^omega <= (omega1)^omega = omega1 < kappa.
```

Thus no small value of 2^(omega1) is assumed. The usual statement is
[Levine, Theorem 6.6.8](https://home.mathematik.uni-freiburg.de/maxwell/coursenotes-settheoryandindependenceproofs.pdf),
with the small-set bound omega1 and family cardinal kappa.

A bottom first stem is a countable subset of omega1. CH gives at most
omega1 such subsets, since (omega1)^omega=omega1. There are only
countably many pairs (alpha,n) in J x omega, so there are at most
omega1 assignments of all bottom first stems on the root. Thin once
more to a kappa-sized subfamily with exactly the same ground first
stems there, including the fixed trivial representation when needed.
The side sets are NOT matched or discarded.

The argument does not presume the family of supports or the thinning
belongs to L. Each individual selected p_i is a ground P code, because
that is how U_G was defined. That is sufficient for the amalgam below.

### 5.3 An actual ground common extension with exact projection

Take any two p,z in the thinned subfamily. Choose a in G_B below both
pi_B(p) and pi_B(z). Construct y with B field EXACTLY a. On a common
bottom block and each internal n, keep their equal ground first stem
and take the union of ONLY the two original ground side sets. Each
original B prefix forced its own side set subset X_alpha,n. Since a
is an actual stronger B prefix than both, forcing monotonicity implies
it forces both inclusions and hence the union. The union is countable.
No new stem point is added relative to either old bottom condition,
so both protection clauses hold. On a block where only one bottom
tuple is nontrivial, retain that tuple; it extends the other top tuple.

The bottom support is the union of two countable sets, and the other
supports are exactly a's allowed countable / <=kappa / <kappa supports.
The side and first-stem tuples are ground data. Moreover a,p,z are
INDIVIDUAL ground conditions even though they were selected in the
extension. Their local tuple unions and the insertion of fixed check
names are ground operations on these three inputs. Thus y belongs to
the original ground P and has pi_B(y)=a in G_B. No new pattern of
block-local names is admitted, and no further arbitrary strengthening
of a is requested. Therefore p,z are compatible in the actual U_G.

**Theorem Bottom.** B forces that the normalized dense suborder of
the actual P/G_B is kappa-Knaster, and hence P/G_B is kappa-cc.

**Proof.** The previous two subsections give pairwise compatibility
on a kappa-sized subfamily of any kappa-sized normalized family. An
antichain of size kappa in the whole quotient could be refined,
pointwise using 5.1, to such a normalized antichain, a contradiction.
Passing to the separative quotient or completion preserves this chain
condition. QED.

It follows from Section 4 and Theorem Bottom that P preserves regular
ground kappa. This is the lower-cardinal conclusion missing from the
previous mu-cc quotient theorem. It says nothing by itself about new
reals or omega1, which are addressed separately next.

## 6. P is countably closed in the ground universe

This assertion is proved for P itself. Closure is not being inherited
from a complete projection, and no closure of P/G_B is assumed.

**Lemma Local.** Each ground K_alpha is countably closed, with lower
bounds that keep a field top when that field was top throughout.

**Proof.** R_alpha is countably closed and forces C_alpha*H_alpha
countably closed by Section 2. Hence the ground local prefix
R_alpha*C_alpha*H_alpha is countably closed. In its extension omega1
is regular. A countable descending list in one bottom coding has a
lower bound by unioning its countable stems and countable side sets.
End-extension and each old protection clause are inherited; side sets
remain subsets of the same fixed evaluated X. The full countable
bottom product is countably closed too.

Here is the iteration-name lower-bound step, to make locality explicit.
For a countable descending list in S*Q with S countably closed and
S forcing Q countably closed, take an S lower bound s*. It forces
that the old Q names form a descending list. The maximum principle
below s* supplies a Q-name for a lower bound, yielding a ground S*Q
lower bound. When a field is top in every member, keep top at that
field; take lower bounds only in the preceding or following fields as
needed. This is valid because top imposes no further restriction.
For example, if all low fields are top, their lower bound is top and
the post-low lower-bound name is chosen without low strengthening.
Club lower bounds keep unused internal kill coordinates top. Thus the
whole K_alpha has the claimed type-preserving closure. QED.

**Theorem Countable.** P is countably closed in L.

**Proof.** For a descending countable ground sequence p_m in P,
let L0, K0, H0, D0 be the unions of its low, kill, high and bottom
supports respectively. In L:

```
|L0|<=omega, |K0|<=kappa, |H0|<kappa, |D0|<=omega.
```

The high bound uses ground regular kappa; a countable union of its
<kappa sets remains <kappa. At each block in the union of all block
supports, choose the local lower bound of Lemma Local. Its low field
stays top off L0, high stays top off H0, and bottom stays top off D0.
Choose coordinatewise club lower bounds supported on the old kill
union. Even allowing every internal kill coordinate in the involved
blocks gives at most kappa times kappa=kappa coordinates. Outside
the union of block supports choose top. Ground choice over the set
of involved blocks produces a family of block-local names in L.

These choices yield a P condition below every p_m with exactly the
allowed mixed supports. No block's name consults another block's
generic, and no uncountable family of low fields is activated. If a
canonical presentation is required, choose equivalent representatives
or an ordinary normalized extension afterwards; the lower-bound
order is retained. QED.

A countably closed forcing adds no countable sequences of ordinals:
successively decide each coordinate of a putative new sequence and
take the lower bound just proved. Thus P adds no reals, preserves
omega1 and, starting from L, preserves CH. This supplies omega1/CH
without making an unproved quotient-closure assertion.

## 7. All old cardinals and cofinalities

Combining this pass with the MERGED, independently reviewed inputs
now yields a cardinal-preservation theorem for the precise template.

**Theorem Cardinal.** For every fixed family of the allowed local
Z-names, the ground persistent-side mixed product P preserves all
L-cardinals and all ordinal cofinalities. It adds no reals and retains
CH. In particular the ground ordinals omega1, kappa, mu and I remain
omega1, omega2, omega3 and omega4 in its extension.

**Proof.** The dependencies are deliberately separated:

| Ground range | Preservation argument |
|---|---|
| omega, omega1 and reals/CH | Ground countable closure, Section 6 |
| regular kappa=omega2 | B's term projection, Section 4, followed by actual bottom quotient kappa-cc, Section 5 |
| regular mu=omega3 | Reviewed A preserves regular mu; reviewed actual P/G_A is mu-cc |
| every cardinal/cofinality >=I=omega4 | Reviewed ground P is I-Knaster on its normalized dense presentation, hence I-cc |

These are compatible factorizations of the SAME ground P; no exchange
of enlarged evaluated products is made. The mu argument no longer
leaves open the final name of that ordinal, since this pass separately
preserves kappa and omega1. The I-chain-condition argument preserves
all higher cardinals, including singular cardinals. Ground bijections
for each old noncardinal remain bijections, so there are no new
cardinals inserted between the old ones. The stated aleph
identifications follow.

For cofinalities, the table preserves the regularity of each ground
regular cardinal: omega1, kappa, mu are explicit, while regulars >=I
are covered by I-cc. If an ordinal delta has ground cofinality tau,
fix a ground increasing cofinal map tau->delta. It remains cofinal.
A new shorter cofinal sequence in delta would, by taking the first
indices above its entries in that ground map, give a cofinal map
from an ordinal <tau into the still-regular tau. This is impossible.
The cases tau finite or omega are immediate. Hence all ordinal
cofinalities are unchanged. QED.

This is a template theorem with originating-agent proofs for the new
steps. It does not assert that the source has supplied its intended
Z encoding, nor that a cardinal-preserving forcing preserves its
Suslin trees or the stationary targets needed for its formula.

## 8. Countertests and remaining obligations

1. **High support at term limits.** Only a union of fewer than kappa
   high supports is taken in Lemma T. Size-kappa high support is not
   substituted for <kappa support. The old length-kappa club-limit
   obstruction remains valid and is not used as a closure step.
2. **Frozen low countable support.** Term totalization/lifting uses
   LOCAL antichain mixes and exactly the requested countable low
   field. No simultaneous low decision at kappa blocks occurs.
3. **New antichain/support family.** Section 5 thins in the B extension,
   where CH and regular kappa have been proved. The selected individual
   conditions and the common lower condition are ground codes.
4. **Large 2^(omega1).** Neither root count uses it. Only the count of
   countable subsets of omega1 and their countable tuples is needed.
5. **External side labels.** Bottom labels may be arbitrary allowed
   ordinals below kappa. They are retained in the union. Their
   admissibility is inherited through the ACTUAL common B extension,
   including its high data. No free-shadow substitution occurs.
6. **Projection exactly generic.** The amalgam has pi_B(y)=a in G_B.
   Mere ground compatibility, or a further uncontrolled lower
   strengthening, is never substituted for that requirement.
7. **Raw closure versus projections.** Section 6 explicitly constructs
   a ground mixed-support lower bound. No inference of closure from
   a projection, and no closure claim about a quotient, is made.
8. **Arbitrary fixed Z.** Closure uses only fixedness and the actual
   prefix forcing relation; amalgamation uses monotonicity. Neither
   proof assumes a special coding implementation or certificate
   property that the source has not yet supplied.

| Item | Status after this pass |
|---|---|
| Local C*H term closure with separate supports | Proved in the correct local low extension and then in the ground term order |
| R x T complete projection onto actual B | Proved by local totalization/lifting with support checks |
| B preserves omega1, CH, regular kappa | Proved; no new countable ordinal sequences over L |
| Actual P/G_B with ground tuples pointwise dense | Defined and proved using complete projection/genericity |
| Bottom quotient normalized kappa-Knaster / quotient kappa-cc | Proved in the B extension under its proved CH |
| Ground P countable closure | Proved with local name bounds and typewise support unions |
| P preserves omega1, CH, regular kappa | Proved by the new arguments, awaiting independent review |
| All ground cardinals/cofinalities | Theorem Cardinal, combining new proofs with merged reviewed mu and I results |
| Source-specific lifted Z and certificate/formula realization | Not specified or checked by this theorem |
| Full stationary-target preservation and full P-master consequences | Separate; not developed in this bounded pass |
| Suslin-tree preservation | Separate; not established here |
| Original syntactic O(E,p), L4, Theorem 28 | No completion or source-status upgrade claimed |

The next bounded task should independently audit Lemmas T/P, the
bottom-quotient amalgam and Theorem Countable. If those survive, the
remaining mathematical work is the exact intended encoding and its
stationary/tree preservation requirements, with their hypotheses made
explicit. A correct full cardinal theorem for the template alone is
not a proof of the full proposed L4 statement or its aleph-four model.

Primary material consulted here: the pinned merged J2 notes and fresh
quotient review above; Unger's term-forcing Definition 2.8 and projection
observation; Levine's Definition 6.6.2, Lemma 6.6.10 and Theorem 6.6.8,
with their closure and Delta-system conventions. The FFZ September 11,
2012 [preprint, Section 2](https://www.dmg.tuwien.ac.at/zdomskyy/coding_ma_final_2012.pdf)
was read in the preceding bounded passes and freshly by the merged
review; no stronger lifted or corrected version is silently used here.
No Lean run, computation-based mathematical verification, source/status
edit, commit, publication, further delegation or Jensen work was performed.
