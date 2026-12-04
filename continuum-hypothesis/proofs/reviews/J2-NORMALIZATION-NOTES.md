# J2 normalization: third bounded repair pass

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Started 2026-11-30. Baseline: main
`8e92f1d052eb8eb04bd10f516d479369961a340a`, after the J5 source repairs.
The two previous J2 notes are frozen checkpoints. This file records a new
normalization argument; it does not claim to repair weak dense-set
selection, the bottom quotient, Lemma L4, or Theorem 28. Jensen remains
paused, and no other queue job is started.

## 1. Source scope and exact block specification

Inputs read: the current `CH-PRICE-BOTH-SIDES.md`, Sections 5l-5p; its
checklist; the [first-pass notes](J2-AMALGAMATION-REPAIR-NOTES.md) and
[second-pass notes](J2-MIXED-SUPPORT-DENSE-SET-NOTES.md). PR #74's J5 changes were
already read as context in the second pass. They do not supply the high
amalgamation lemma. No applicable AGENTS.md was found in the pinned tree
or the repository ancestors on the earlier instruction check.

The comparison primary source is the September 11, 2012
[Fischer-Friedman-Zdomskyy preprint](https://www.dmg.tuwien.ac.at/zdomskyy/coding_ma_final_2012.pdf),
Section 2. This pass uses the persistent-side order written explicitly in
the first J2 repair note, rather than relying on the preprint's incomplete
display of side-set inclusion or its literal L_(omega1) normalization
wording. No corrected journal version is silently assumed.

All following constructions are in L. Put kappa=omega2, mu=omega3 and
I=omega4. For each block alpha fix the following actual forcing data:

1. R_alpha is the source's countably closed, size-omega1 Jech-tree block.
2. In the R_alpha extension, C_alpha is the product of the indicated
   club-shooting coordinates. Its internal index set Gamma_alpha has size
   at most kappa (in the described tree coding it is omega times omega1).
   An active coordinate consists of closed bounded subsets of mu minus
   its fixed target in cof(kappa), of size at most kappa, ordered by
   end-extension. Activity is determined by the local low trees; other
   coordinates are trivial.
3. Each Z_alpha,n is a FIXED R_alpha*C_alpha-name for a subset of mu.
   H_alpha is the full countable product over n of the high codings
   Q_kappa(B,Z_alpha,n). A high condition is a pair (s,S) with
   s subset kappa and S subset Z of size <kappa. Extension end-extends s,
   enlarges S and adds no point from any B_eta protected by the old S.
4. X_alpha,n is the union of the corresponding high generic stems.
   D_alpha is the full countable product of the bottom codings
   Q_omega1(A,X_alpha,n), with the analogous countable stem/side pairs.

The B_eta subset kappa and A_xi subset omega1 are the fixed unbounded,
pairwise-bounded-intersection families. The block is

```
K_alpha = R_alpha * C_alpha * H_alpha * D_alpha.
```

The global P is the mixed-support SUBORDER of the ground-model product
of these block iterations: countable low support, <kappa high support,
countable bottom support and <=kappa kill support. All entries are names
over their stated LOCAL prefixes. The actual order is the usual block
iteration order, coordinatewise in the product. It is not a product of
freshly enlarged full coding posets computed after all the low generics
have been added.

This is the precise persistent-side completion of the forcing skeleton in
Sections 5m/5p. The older size-kappa support on the combined K_hi must be
read with Section 5p's later split: kill support <=kappa, coding support
<kappa. The theorem below does not apply to a variant permitting kappa
many high coding blocks while demanding smaller support in its output.

The source still owes the fixed lifted encoding Z_alpha,n if it is to
assert that this forcing realizes its particular formula. The normalization
proof works for EVERY choice of fixed local Z-names as above; it does not
assume a further coding or preservation property of those names. Thus it
does not hide a special encoding hypothesis to obtain normalization.

## 2. Closure in the right local universe

**Lemma C (proved).** R_alpha forces that C_alpha is <kappa-closed.
It also forces that C_alpha*H_alpha is <kappa-closed. The local prefix
R_alpha*C_alpha*H_alpha is countably closed over L.

**Proof.** Since |R_alpha|=omega1<kappa, its chain condition preserves
the regularity of kappa and mu and the ground cofinality-kappa targets.
Work in its extension. For a descending C_alpha-chain of length
lambda<kappa, union each end-extension chain of clubs. The union has
size <=kappa and is bounded below regular mu. If its supremum is not
already attained, its cofinality is at most |lambda|<kappa, so it is
outside the target, which is contained in cof(kappa). Append that
supremum. The coordinatewise operation and the allowed support unions
give a C_alpha lower bound. Empty and already attained cases need no
new forbidden endpoint.

C_alpha therefore adds no <kappa-sequences of ordinals and preserves
kappa's regularity. In that extension a <kappa-chain of high pairs has
a lower bound obtained by unioning stems and side sets: regularity keeps
both sizes <kappa, end-extension is preserved, and every old protection
clause is inherited from later entries. The fixed coded Z does not change
while forcing with this coding. The countable full product over n has
the same closure. The usual two-step iteration lower-bound construction
gives <kappa-closure of C_alpha*H_alpha in the R_alpha extension.

Finally R_alpha is countably closed and forces its subsequent prefix
countably closed. Constructing the lower names by the forcing maximum
principle yields countable closure of the three-step prefix over L. QED.

No kappa-length closure is claimed. The second-pass killed-endpoint
counterexample still applies. In particular the whole R_alpha*C_alpha
prefix need not be <kappa-distributive over L: R_alpha can add a new
subset of omega1. HIGH DATA WILL BE LOW-NAMES, NOT NECESSARILY GROUND DATA.

## 3. Uniform decision to a low-name without low strengthening

**Lemma U (proved).** Suppose R forces that C adds no <kappa-sequences of
ordinals. Let (u,c) be an R*C condition and let tau be an R*C-name forced
below it to be an ordinal-data tuple coded by a <kappa sequence of
ordinals from a fixed ground set of ordinals. There are R-names d,a such
that

```
u forces d<=c and d forces tau=check(a),
```

where a is interpreted in the R extension. The low condition remains u.

**Proof.** In each R extension containing u, the C-name tau has a value
among the SMALL ORDINAL-DATA OBJECTS ALREADY IN THAT R EXTENSION. This
uses the no-new-sequence assertion; it does not say tau has one value
throughout all C generics. Below c, conditions deciding tau to one such
old object are dense. Hence u forces existence of a suitable pair (d,a).
Apply the maximum principle for R to choose R-names witnessing that
existential assertion below u. This step strengthens the C-name and mixes
its choices over low antichains, not the low condition itself. QED.

For high (s,S), the fixed ordinal set is kappa union mu and the pair has
a <kappa ordinal code. By Lemma C, U applies in the correct C_alpha
quotient. The side set S may contain large ordinals eta outside M. They
are preserved in a's low-name; no label is dropped or declared internal.
Admissibility S subset Z remains forced by d, by equality with the
original valid high condition.

## 4. Support-preserving normalization theorem

**Theorem N (proved for the specified mixed-support P).** Below every
p in P there is p^N in P with:

1. club entries R_alpha-named, as their iteration position already requires;
2. high pairs R_alpha-named, with their Z-admissibility still enforced by
   the club part;
3. bottom pairs canonical names for ground ordinal-data tuples;
4. high stem names in fixed families of <=kappa representatives, with
   block-local mixing.

The result is an ordinary extension/dense normalization, not a claim that
an arbitrary p can be normalized by <=* while its old frozen syntax stays
unchanged.

**Proof, stage 1: high data.** Let A be the <kappa set of high-active
blocks of p. For each alpha in A apply U to the WHOLE countable tuple
of high pairs in that block. A countable union of <kappa ordinal tuples
is still <kappa. Strengthen its club name to d_alpha, and replace the
high tuple by the low-name a_alpha it now forces equal. Keep the low
condition exactly as in p. Equality makes the new block condition an
extension; any old bottom name is still valid below the stronger/equal
lower prefix.

No new low block is activated. The high support is unchanged. New kill
coordinates, if used by d_alpha, number at most kappa per changed block.
There are <kappa changed blocks, so their total contribution is at most
kappa; together with the old kill support it still meets the bound.
Each name is an R_alpha-name, not a name over the product of all low
blocks. All these choices are made in L for local block conditions.

**Stage 2: bottom data.** There are only countably many bottom-active
blocks B. In each, the full bottom tuple is countable ordinal data
(countably many countable stems/side sets). By countable closure of
R_alpha*C_alpha*H_alpha it has no new such value over L. Strengthen
that LOCAL lower-prefix condition to decide the tuple to a ground a,
and replace the bottom entry by its canonical check-name.

This stage may strengthen low conditions or activate previously trivial
low blocks. It does so ONLY on B. The union of the old countable low
support and B is countable. It may also activate high coordinates on B,
which adds only countably many blocks to the <kappa high support. New
kill support is at most countably many sets of size <=kappa, still
<=kappa. It does not introduce new bottom-active blocks. Importantly,
this step is not attempted simultaneously on <kappa many high-only
blocks; those were handled by stage 1 without low strengthening.

**Stage 3: restore high normal form.** Deciding the bottom tuple may have
changed a high entry back to a C-dependent name. Apply stage 1 again to
the resulting <kappa high-active blocks. This changes no low condition
and strengthens only clubs before replacing high data by a low-name
forced equal. The already decided bottom ground tuple remains admissible:
the actual lower condition has been strengthened, so its forced validity
persists. This is ordinary iteration monotonicity, not an assumption that
side labels remain valid after an arbitrary unrelated substitution.

**Stage 4: representatives.** Use the canonical low-name representatives
of Section 5 for high stems and canonical ground names for bottom tuples.
These replacements are forced equal below the current lower conditions,
so give equivalent or stronger block conditions without adding support.
Club names can also be replaced by low-forcing-equivalent representatives.
The three support calculations above prove the simultaneous global claim.
QED.

This proof uses only closure of individual local prefixes. It does not
assume that a coding quotient enlarged by OTHER blocks' generics is
closed, or that the entire low extension has small 2^(omega1).

## 5. Canonical low names and literal equality under <=*

In L, kappa^(<kappa)=kappa. Fix the actual low poset R=R_alpha, of size
omega1, and a well-order of its name codes. Every R-name for a <kappa
subset of kappa can, after filling in the empty set off its supporting
low condition, be presented as the range in kappa of an R-name for

```
f:omega1 -> kappa union {dummy}.
```

At each input ordinal choose a labelled maximal antichain deciding f's
value. Each antichain has size <=omega1. There are at most kappa^(omega1)
=kappa choices of such labelled antichains, and at most kappa^(omega1)
=kappa sequences of these choices. The resulting family S_R of range
names therefore has size <=kappa and represents every such stem. The
dummy handles an empty stem. This is a LOW-FORCING name count and remains
a count in L; the product of many low blocks may have many more subsets
of omega1 without changing this local family.

If a name is only forced to have the right type below u in R, mix it with
the empty stem off u using a maximal antichain containing u. The mixed
name is globally of the right type and agrees with the old name below u.
Select the least representative in S_R that is R-forced equal to this
mixed name. This selection is a change of representation allowed in the
initial ordinary normalization, not an invisible <=* change.

Represent a high entry syntactically as the ordered pair of its chosen
stem name and its chosen side-set name. The side name need not lie in M
and is not included in the <=kappa stem count. A bottom tuple uses its
literal canonical ground name. Fix ONCE the standard syntactic lift of
an R_alpha-name to an R_alpha*C_alpha-name. When a high entry is described
as an R_alpha-name above, its actual iteration field uses that fixed lift;
the forgetful shadow reads the stored low-name presentation. Likewise use
the fixed check-name convention for ground bottom tuples. No change of
lift or forcing-equivalent alias is made during pure fusion.

Once p^N has been selected, begin pure
fusion below p^N, KEEPING THESE FROZEN NAMES LITERALLY FIXED. Do not run
the representative selector again at later pure stages merely because
another equivalent name would be convenient. Club names may be changed
or re-canonicalized during <=* because club coordinates are not frozen.

The local mix in the second-pass reset lemma uses only R_alpha
antichains. It cannot consult the generic of another block. The result
preserves the frozen names of its current normalized base exactly.

## 6. Full block codes: the corresponding chain-condition calculation

There is also a concrete consequence for the named presentation in J2
item 17e, for this specified P. In L, GCH gives

```
mu^kappa=mu,  mu^(omega1)=mu,  kappa^(omega1)=kappa.
```

A club entry is an R-name for a subset of mu of size <=kappa. Present it
by a kappa-long enumeration name with labelled R-antichains; there are at
most mu^kappa=mu such codes. At most kappa internal kill coordinates per
block still give mu^kappa=mu tuple codes. High side names are <kappa
ordinal subsets of mu and have at most mu^(omega1)=mu corresponding
codes. The high stem has <=kappa codes, so the whole countable high tuple
has at most mu codes. Ground bottom tuples have at most kappa codes.
Including the low condition leaves at most mu normalized whole-block
codes. Filter these code families to the valid block conditions; filtering
does not increase their cardinalities. Name aliases are replaced by the
chosen representatives, not all counted separately.

These replacements are compatible with Theorem N: first decide the data
as there; then choose equivalent representatives for club/high data and
canonical bottom names. The Z-name is fixed block forcing data, not an
extra freely varying object in every condition. Its syntactic complexity
does not enlarge the number of condition-data codes. This count presumes
the stated <=kappa internal kill-coordinate bound and fixed local data;
it is not a claim for an unspecified variant with more coordinates.

**Corollary CC (proved for this P).** Its normalized dense presentation
is mu+-Knaster (omega4-Knaster).

**Proof.** Each block support has size <=kappa<mu. The generalized
Delta-system lemma in L thins mu+ supports to a mu+-sized Delta system
with root of size <=kappa. On that root there are at most
mu^kappa=mu assignments of normalized whole-block codes. Thin to literal
agreement. Two remaining conditions are amalgamated by keeping the equal
root entries and taking their off-root blocks together. Finite unions
preserve all four mixed support bounds. QED.

Thus the dense normalization and root-counting step are supplied for the
explicit persistent-side product specified in Section 1. This is not a
mu-chain-condition theorem and does not preserve stationary subsets of
mu by itself. The omega3 stationarity/master-condition problem is untouched.

## 7. What changes from the previous conditional pass

For a fixed block completion with exactly the dependencies/orders/supports
in Section 1, Theorem N now proves the normal-form input used previously.
Consequently the previous free-shadow F1/F2, aligned-club amalgamation and
local reset lemmas apply to its normalized dense suborder without taking
N as an additional unproved assumption. Their OTHER hypotheses remain:
in particular the common frozen extension and club alignment must still
be obtained, and the proposed weak dense preparation O(E,p) is not proved.

Normal form does not put arbitrary high SIDE DATA in M. For example, the
constant low-name for (empty,{eta}) with eta outside M is already in normal
form but is not an internal frozen datum. The initial J2 error is therefore
not repaired simply by normalizing. Bounded traces remain distinct from
uniform internal control.

| Item | Status after this pass |
|---|---|
| Local club closure in the low extension | Proved from the stated cof(kappa) targets and support rules |
| High data to low-names without low strengthening | Lemma U and stages 1/3 proved |
| Ground bottom tuples | Decided using local countable closure on only countably many blocks |
| Simultaneous mixed support preservation | Explicit in Theorem N |
| <=kappa high stem representatives/local mixing | Proved; frozen literal-name convention specified |
| <=mu whole-block presentation and omega4-cc | Proved for the specified fixed-data product |
| Fixed lifted Z coding implementation/formula realization | Still needs specification/verification for the intended model; not supplied by normalization |
| Weak dense preparation O(E,p) / safe endpoints | **Open** |
| Actual M-master condition and omega3 stationarity | **Not proved** |
| Global bottom quotient / omega2 preservation | Separate remaining obligation, **not repaired by the local decision argument** |
| Lemma L4 / Theorem 28 | **Conditional / unestablished**, unchanged |

The next exact task is the weak dense-set selection for this normalized
product, with safe cofinality-kappa endpoints or another selection method.
The false arbitrary pure kappa-closure cannot be used. Separately, the
global quotient/cardinal-preservation argument must be completed before
claiming L4. This normalization theorem is not a proof of either.

These are originating-agent paper proofs for parent review, not an
independent referee audit or Lean verification. No source, checklist,
queue or frozen note was edited; no commit/publication or Jensen work
was performed by this agent.
