# Jensen real naming comparisons

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Started 2026-11-28. Research notes following PR #46, branch
`claude/project-thread-a79tdq`, merged at `d14dbe1`. The source question is
§2a of `SECOND-ORDER-RECORDS-ACROSS-UNIVERSES.md`; the syntax and naming
functions are those of `SECOND-ORDER-RUNGS.md` §1. These notes were added
on the existing checkout, without switching branches or editing the PR text.

**Current result [paper; separate-agent review recorded in Section 14].** For the canonical,
single-real Jensen singleton forcing over L, the parameter in a ground-model
eventual upper bound can be removed, at the cost of a finite projective
level. Section 10 sharpens the coarse Section 9 bound to
**j(k) = k+1** by using Jensen's countable construction models.
The detailed audit is in Section 11; the proposed stable proof is in
`JENSEN-NAMING-UPPER-BOUND.md`.
The independent agent found no substantive gap in that proof when read
with Section 11. Its report and three presentation requests are recorded
in Section 14. This is an agent review, not formal verification or an
independent human referee report; the PR remains a draft.
For every fixed k >= 1 there is C = C(k)
such that, for every Jensen-generic a over L,

```
N_k^{L[a]}(n) < N_{k+1}^L(C + 6 log_2(n+2))    for all sufficiently large n.
```

The cutoff may depend on a. Interpret the real-valued symbol budget using
the usual integer rounding convention. The constants and the level do not
depend on a. This rules out the proposed 0#-style comparison in which one
fixed level in L[a] dominates every fixed level of L. It does NOT establish
the same-level upper bound `N_k^{L[a]}(n) <= N_k^L(Cn+C)`.

**Additional restricted result [paper; audit in Section 16].** The extra
level can be removed for one fixed parameter-free Sigma^1_k family that
the top condition forces to be total and functional, k>=2. This has now
been added to the clean proof. The earlier separate-agent review did
not cover this proposition, and the unrestricted same-level comparison
is still open.

Sections 17-18 refine the role of partiality: a fixed partial Sigma^1_k
family can lack every same-level definable total bound, already in L,
whereas a fixed partial Pi^1_k family forced functional still has such
a bound, k>=2. These remain paper arguments; their separate-agent review
is recorded in Section 19, with the earlier forcing lemma as a stated
dependency. Failure of a definable total bound does not
establish failure of a naming-record comparison.

Section 20 starts the direct partial-Sigma naming route. It records a
sufficient negative-domain criterion and a universal-selector reduction,
with separate audits of n log n and linear syntax costs. The general
fixed-partial naming target is still unresolved; these new exploratory
arguments have their own review in Section 21. Section 22 records a
further selector reformulation that is outside that review. Section 23
tries its density test: it gives an equivalent finite positive upper-trace
criterion, identifies what ordinary bounding still lacks, and rules out
negative low-level traces and dense projectively definable conditions.
The subsequent separate-agent review of Sections 22-23 is recorded in
Section 24, with two clarifications supplied and the earlier dependencies
explicit. Density and the full same-level comparison remain unresolved.
Section 25 sets the research plan and scope; Section 26 fixes a canonical
positive candidate hierarchy, tests the actual finite-cover construction,
and proves a restricted postprocessing lemma. Its coverage obligation
remains open, and this new work is outside the completed reviews.

## 1. Scope and sources

J means the canonical Jensen forcing with a construction definable without
parameters over HC^L = L_{omega_1^L}. Merely saying that a forcing adds a
Pi^1_2 singleton does not supply this hypothesis.

The paper cited in the source note, [Kanovei and Lyubetsky,
arXiv:1702.03566](https://arxiv.org/pdf/1702.03566), discusses the original
Jensen forcing in its introductory historical discussion (§2). Its main
forcing is a product of modified factors. The result here concerns the
original single-real forcing, not that full product.

For a concrete reconstruction use [Kanovei and Lyubetsky,
arXiv:1408.3901v2](https://arxiv.org/pdf/1408.3901v2): Definition 6.1
constructs the single forcing P; Proposition 6.2 supplies parameter-free
Delta_1 definability of its stage sequence over HC^L. Lemma 4.4 supplies
finite covers of new fusion trees by old predense sets. Lemma 6.4 captures
countably many such sets at one stage; Lemma 6.3 preserves predensity, and
Corollary 6.5 proves ccc, including for the finite-support product. We use
only the single factor.

For the translation between definability over HC and projective
definability see [Kanovei and Lyubetsky, Mathematics 11 (2023), 2517,
§17, equation (1)](https://www.mdpi.com/2227-7390/11/11/2517): for n >= 1,
Sigma_n definability over HC of a set of reals is equivalent to Sigma^1_{n+1}
definability, with corresponding parameter-free versions. The sharpened
count in Section 10 uses the exact one-level
shift, not just the existence of a finite projective translation.

## 2. Bounding of the particular forcing

**Established from the construction.** Let dot f be a J-name for a function
omega -> omega, and choose maximal antichains A_n deciding dot f(n).
Capture the sequence of these antichains and their assigned values at one
stage. A new fusion tree U below a given condition has a finite cover F_n
from A_n for each n. Finite cover and closure under restrictions make F_n
predense below U. Thus

```
g(n) = max { value decided by T : T in F_n }
```

is constructible and U forces dot f(n) <= g(n) for all n. This is the
bounding conclusion of Lemmas 4.4 and 6.4 above, not an inference merely
from J being a suborder of Sacks forcing.

As a corroborating attribution, [Quickert, CH and the Sacks property,
Fundamenta Mathematicae 171 (2002), p. 93, opening
paragraph](https://www.impan.pl/shop/en/publication/transaction/download/product/88668)
attributes to Jensen's 1970 construction the existence, from diamond, of
ccc forcings with the stronger Sacks property.

## 3. Removing the dependence on the generic filter

**Lemma [paper].** If P is ccc and omega^omega-bounding in a ground model M,
then for each P-name dot f for a function omega -> omega there is g in M
such that

```
1_P forces dot f <=* check g.
```

**Proof.** Bounding makes conditions q that force dot f <=* check h for
some h in M dense. Choose a maximal antichain {q_i : i < omega} of such
conditions; repeat entries if it is finite. This antichain is countable by
ccc. Choose corresponding h_i in M and put

```
g(n) = max { h_i(n) : i <= n }.
```

Below q_i, eventually dot f(n) <= h_i(n) <= g(n). Every generic filter
meets the maximal antichain, so the top condition forces eventual
domination by g. All choices and g are in M. QED.

The eventual qualifier matters. Different generics can give arbitrarily
large values at one fixed input even when one function eventually bounds
all their interpretations. For example, arbitrary constant functions are
all eventually bounded by n |-> n. There need not be a finite maximum of
the possible values at a fixed n.

This fixes the generic-filter problem, but has not yet made g definable.
The next two sections address that separate issue.

## 4. Forcing fixed second-order formulas over HC

**Lemma [paper].** Suppose P is a ccc forcing in L, its conditions belong to
HC^L, and its membership and order are parameter-free first-order definable
over HC^L. For each FIXED second-order arithmetic formula theta, the
ordinary relation

```
p forces theta(number parameters, countable real names)
```

is first-order definable over HC^L, without additional parameters.
This elementary recursion asserts finite definability, not preservation
of a specified projective level and not a uniform satisfaction predicate
for all theta. Section 9 first supplies a coarse quantitative bound;
Section 10 improves it by using the construction models directly.

**Proof details.** By ccc, every real in a P-extension has a countable nice
name. After removing check-name notation, such a name is a countable set
tau of pairs (m,p), with m a natural number and p a condition. Since each p
is hereditarily countable, tau is in HC^L. One may allow all countable
names of this form; niceness is needed for completeness of the supply of
names, not for restricting the quantifier domain.

Write Name(tau) for the first-order HC predicate that all its entries have
this form. Every such name evaluates to a subset of omega in every generic
extension. Names need not encode mutually different reals.

For membership atoms the relation is explicitly first-order over HC:

```
p forces m in tau
  iff for every q in P below p there are r in P below q
      and (m,s) in tau such that r <= s;

p forces m notin tau
  iff p is incompatible with every s for which (m,s) is in tau.
```

Arithmetic atoms without names have their ground-model values.
Conjunction uses conjunction. Disjunction and existential number
quantification use the standard density clauses. Universal number
quantification ranges over omega. For set quantifiers use

```
p forces exists X A(X)
  iff for every q <= p there are r <= q and tau
      with Name(tau) and r forces A(tau);

p forces forall X A(X)
  iff for every tau with Name(tau), p forces A(tau).
```

All variables in these displayed clauses range over HC, or over specified
subclasses of it. Every real in any extension has an eligible name in L,
so these are the ordinary forcing clauses. Induction on the fixed finite
syntax of theta gives a fixed finite first-order HC formula. QED.

For the canonical Jensen forcing, definability of the stage sequence
makes membership in J definable over HC^L, and tree inclusion is
definable there too. If one's presentation omits a largest condition,
adjoin a formal top; this makes no difference to the forcing extensions.

## 5. A definable eventual bound for each fixed naming level

Fix k >= 1. There is a fixed parameter-free projective formula
Gamma_k(n,m) saying m = N_k(n). For example, use a universal Sigma^1_k
truth predicate, test which bounded-size formulas uniquely name a number,
and take their finite maximum, with default 0. Bound-variable names must
be canonically normalized when enumerating formulas of bounded node size.
No uniform finite projective truth predicate for all k is asserted.

For a ground-model function g : omega -> omega define B_k(g) to mean

```
1_J forces exists b forall n >= b forall m
              ( Gamma_k(n,m) implies m <= check g(n) ).
```

The occurrence of Gamma_k is evaluated in the forcing extension. It
therefore describes the extension's N_k, not the ground model's N_k.

Section 4 compiles this FIXED forcing assertion into a parameter-free
first-order formula over HC^L. Ground-model g is supplied via its canonical
countable check-name. This step does not require choosing a particular
nice name for the extension's entire naming function.

Section 3, applied to a name for n |-> N_k(n), proves that some g in L
satisfies B_k(g). The required name exists: the fixed-level truth predicate
defines a real coding the graph of a total function in every extension,
and ccc supplies a countable name.

Let g_k be the least function satisfying B_k under L's canonical
well-order <_L. The restriction of <_L to HC^L is definable over HC^L
without parameters and actually well-orders its domain. Thus g_k exists,
is unique, and is parameter-free first-order definable over HC^L:

```
Good_k(g) iff g : omega -> omega and B_k(g)
              and there is no h : omega -> omega
                  with h <_L g and B_k(h).
```

Every quantifier here is over HC^L, not over all of L. That distinction is
essential: an arbitrary parameter-free set-theoretic definition of a
constructible real need not be projective.

By the HC-to-projective translation, the graph of g_k is parameter-free
projectively definable in L, at some finite level. It follows that so is
the graph of h_k(n) = g_k(n)+1. Choose a finite j(k) for which a graph
definition eta_k(u,x) of h_k is in the liberal Sigma^1_{j(k)} class.

For each n, the formula

```
exists u (u = bin(n) and eta_k(u,x))
```

names h_k(n) in L. It is in that same liberal class and has size at most
C(k) + 6 log_2(n+2), since the numeral is inserted once. In every
Jensen-generic extension, eventually N_k(n) <= g_k(n) < h_k(n). This proves
the displayed upper bound at the beginning of these notes. QED [paper].

The choices of g_k, eta_k, and C(k) depend only on the fixed k and the
fixed canonical forcing definition. The eventual cutoff can depend on
the generic real. Section 10 justifies j(k) = k+1; optimality is unknown.

## 6. What this resolves and what it leaves open

- Taking k = 3 rules out N_3^{L[a]} eventually dominating every N_r^L.
  In fact, for r = 4, even N_r^L at logarithmic input eventually exceeds
  N_3^{L[a]} at input n. Hence N_r^L(n) also eventually exceeds it.
- The lower comparison from the source note remains:
  N_k^L(n) <= N_k^{L[a]}(C_k n+C_k), k >= 3. Combined with the result here,
  the finite ladders bound one another after allowing a change of level.
- The same-level question remains open in these notes: does
  N_k^{L[a]}(n) <= N_k^L(Cn+C) hold? The least-bound definition adds
  quantifiers. Section 10 reduces the overhead to one extra level.
- No conclusion about the growth comparison of the full N_{Z_2}
  functions has been proved here. A uniform application to all k would
  require a uniform finite truth definition that this proof does not have.
- No strict same-level growth increase has been established. The available
  alternatives were not exhaustive: an increase by some finite number of
  levels is compatible with the upper bound proved here.

## 7. Checks and next questions

The proof has been checked on paper in this session, including the
distinction between a bound below one condition and a bound forced by the
top, the supply of countable real names, the absence of an illicit uniform
truth predicate, and inserting each numeral once. It is not machine
checked or independently refereed. This is a proposed research result,
not a literature-priority claim.

Next mathematical tasks:

1. Independently referee Sections 3-5 and the audits in Sections 9-10
   before replacing the source note's open-item wording. The audit below
   is by the same authoring assistant, not an independent referee.
2. Investigate whether the remaining overhead in j(k)=k+1 can be removed.
   Section 10 already uses the construction models to remove the
   arithmetic-forcing overhead. The remaining loss occurs when passing
   from formula truth to the uniform unique-naming bound.
3. Investigate a same-level upper translation or a counterexample at k=3.
   Bounds from arbitrary constructible functions alone cannot settle this.
4. If studying full second-order naming, devise an argument controlling
   formula size across unbounded k; the fixed-k argument here is
   insufficient.

## 8. Earlier referee checks to retain

- The Cohen forcing recursion in Theorem 1.2 uses the correct density
  clauses for disjunction and existential quantification. Nice-name
  eligibility is arithmetic for the countable Cohen poset. Its liberal
  class and linear-size claims survive. Weak homogeneity gives pointwise
  equivalence for number parameters and hence transfers unique naming.
- Theorem 1.3's guarding sketch should be formalized by structural
  induction, stopping at Sigma^1_2/Pi^1_2 subformulas whose free real
  parameters are constructible. This does not require prenex conversion.
- Theorem 2's 0# singleton attribution is accurate: [Sy Friedman, The
  Pi^1_2-Singleton Conjecture: An Introduction, item 8, p.
  114](https://www.logic.univie.ac.at/~dsyfriedman/papers/pi.1.2.singleton.intro.pdf).
  The translation of a naming assertion into a first-order sentence true
  in L is computable, and querying 0# decides it. The finite-maximum test
  is arithmetic. Bind bin(n) once to retain the stated coefficient 6.
- The source's Jensen comparison is an open item in that note, not an
  established open problem in the literature. The finite-level result
  above narrows that local open item.

## 9. Audit and an explicit upper level

Audit dated 2026-11-28. **Verdict [paper]: the parameter-removal argument
survives. A conservative explicit bound is j(k) = k+4.** This is the
coarse audit; Section 10 improves it to j(k)=k+1. The argument
below supplies the complexity control missing from the initial proof.
It does not establish that four extra levels are necessary.

### 9.1 Ambient structure and forcing presentation

All Levy classes in this section refer to the structure
H = (HC^L, membership), evaluated inside L. They do not refer to HC of
the extension. Quantification over natural numbers, over a given
countable name, or over an explicitly supplied countable family is
bounded quantification in H.

Proposition 6.2 of arXiv:1408.3901v2 gives a Delta_1^H definition of the
stage sequence U_alpha. Consequently

```
T in J iff exists alpha, U
               (U = U_alpha and T in U)
```

is Sigma_1^H. **Do not infer that the union J is Delta_1^H** merely because
its stage sequence is Delta_1^H. Tree inclusion is bounded/arithmetic.
For the calculation below, compatibility is conservatively represented by

```
Compat(p,q) iff exists r (r in J and r subseteq p and r subseteq q),
```

which is Sigma_1^H. No special arithmetic test for compatibility is used.

As before, Name(tau) permits every countable set of pairs (m,p) with
m in omega and p in J. This predicate is Sigma_1^H. Closure of Sigma_1
under bounded quantifiers uses Collection in HC; countably many
hereditarily countable witnesses still form an element of HC in L.
Every admitted name is a total name for a subset of omega. Ccc says that
these names suffice for every real that could occur in any extension.

The correctness argument uses ordinary SET forcing in L, where J is a
set. We then show that its restricted forcing predicates have definitions
over H. We do not invoke a class-forcing theorem internal to H and do not
assume J is an element of H.

### 9.2 Why the initial recursion was not a quantitative proof

Section 4 is correct as a finite-formula definability argument. However,
each density clause may add unbounded condition quantifiers in H. Thus
counting its literal expansions could depend on the length and arithmetic
depth of a formula, rather than only on its projective level. One needs
a uniform bound for the entire arithmetic matrix first.

### 9.3 Arithmetic forcing has a Delta_3 definition over H

**Lemma [paper].** For this presentation of J, forcing an arithmetic
formula with countable real names is Delta_3^H. The bound is independent
of the arithmetic formula's number-quantifier depth. A uniform version
also allows the arithmetic formula code as a natural-number argument.

**Certificate.** Fix an arithmetic formula theta and the finitely many
names for its free real variables. For every subformula occurrence of
theta and every assignment of its free number variables, choose a
countable maximal antichain of J whose conditions decide that instance,
with labels 0 or 1. There are countably many such instances. Ccc and
countable choice in L therefore put the entire family in one C in HC^L.

A proposed C is verified using the following conditions, with all
quantifiers over its constituent antichains and over number assignments
bounded by the supplied sets and omega:

1. Every labelled antichain consists of conditions, its distinct members
   are incompatible, and it is predense in J. The predensity check is
   `forall q in J exists a in A Compat(q,a)`.
2. Atomic labels are correct. For membership in a countable name, a
   positive label at a requires density below a of conditions extending
   a pair in the relevant section of the name. A negative label requires
   incompatibility with every condition in that section. Arithmetic
   atoms without real names have their ordinary number-theoretic values.
3. Boolean connectives respect labels on common extensions. For example,
   for conjunction, no condition of J can extend a parent condition and
   two child conditions with parent label different from the conjunction
   of the child labels. Use common extensions of all three conditions;
   pairwise compatibility would not suffice.
4. At an existential number quantifier, below each positive parent
   condition, the union of positive child conditions, over all numbers,
   is predense. Each negative parent condition is incompatible with all
   positive child conditions. For a universal number quantifier, apply
   the dual requirements, using negative children.
5. The positive part of the root antichain is predense below p.

Each item is at most Pi_2^H. For example, a density check expands to a
formula of the shape

```
forall q [ q in J and q <= a
           implies exists r (r in J and r <= q and Witness(r,C)) ],
```

where any selected antichain member or natural number is bounded by C or
omega, and Witness is bounded. Substitute the Sigma_1 definition of J
and move its witnesses: this has a universal H block followed by an
existential H block. Incompatibility exclusions are Pi_1^H. Checks that
entries belong to J are Sigma_1^H, hence also Pi_2^H. Countably many
checks indexed by a supplied countable set do not add unbounded blocks.

Thus

```
p forces theta iff exists C Verify_theta(p,C,names)
```

is Sigma_3^H. Soundness follows by induction on the subformulas: the
antichains represent Boolean truth values, the Boolean checks enforce
the finite operations, and the number-quantifier checks enforce the
countable joins or meets. Completeness follows by choosing actual
deciding antichains in ordinary set forcing in L.

For valid conditions and names, the Boolean forcing identity

```
p does not force theta
  iff exists q in J (q <= p and q forces not theta)
```

gives a Sigma_3^H definition of the complement, using the preceding
certificate construction for the arithmetic dual of theta. This proves
Delta_3^H. Domain validation can be included without increasing level 3.

Nothing here supplies second-order truth by a single HC certificate:
there are only countably many number assignments, whereas there are
uncountably many real names. The certificate argument stops at the
arithmetic matrix.

### 9.4 Set quantifiers and the maximum principle

Normalize a fixed projective formula into set-prenex form, with all
number quantifiers in its arithmetic matrix. ZFC in L and its forcing
extensions supplies the countable choice needed for the liberal-class
normal form. No linear-size assertion about this normalization is needed:
we use it on a fixed truth predicate for each fixed k, not separately on
each input naming formula.

The maximum principle and ccc justify

```
p forces exists X A(X)
  iff exists tau (Name(tau) and p forces A(tau)).
```

Here the witness can be a name that varies along a maximal antichain.
Mix the witnesses on that antichain, which is countable by ccc, then take
a countable nice name. A witness initially defined only below p can be
extended by the empty real off p. Its countable reduced name belongs to H.
This is the step that removes the extra `forall q exists r` of the
literal existential density clause. It is not an appeal to homogeneity.

The universal clause is

```
p forces forall X A(X)
  iff forall tau (Name(tau) implies p forces A(tau)).
```

Starting from the Delta_3^H arithmetic case, induction on alternating
set-quantifier blocks gives, for l >= 1,

```
forcing a Sigma^1_l formula is Sigma_{l+2}^H;
forcing a Pi^1_l formula is Pi_{l+2}^H.
```

For l=1, the existential name quantifier is absorbed by the Sigma_3
presentation of arithmetic forcing; the universal name quantifier is
absorbed by its Pi_3 presentation. Thereafter each alternation adds one
level. The Sigma_1 Name guard does not increase any of these levels.

These are coarse bounds for this fixed canonical forcing, not the
same-level complexity preservation proved for Cohen forcing in PR #46.

### 9.5 The naming function and the eventual-bound predicate

Let T_k(e,m) be a universal Sigma^1_k truth predicate for eligible liberal
formulas. For k >= 1 such a fixed predicate exists, even though the
arithmetic matrix depths of the input formulas are unbounded. Standard
effective normalization supplies the reduction from input syntax to the
universal predicate; there is no uniform arithmetic truth predicate being
silently treated as arithmetic.

For an eligible formula code e, unique naming is the conjunction

```
T_k(e,m) and forall u (u=m or not T_k(e,u)).
```

This combines a Sigma^1_k predicate with a Pi^1_k predicate, so it is
Delta^1_{k+1}. Define Bad_k(n,t) by existential NUMBER quantification over
e,m with size(e) <= n and m>t, asserting that e uniquely names m.
Then Bad_k is also Delta^1_{k+1}. Hence

```
R_k(g) iff exists b forall n >= b not Bad_k(n,g(n))
```

is Delta^1_{k+1}: both liberal Sigma and Pi classes at that level are
closed under number quantifiers. It says exactly that g eventually
bounds N_k in the universe where R_k is evaluated.

Normalize R_k separately into equivalent Sigma^1_{k+1} and
Pi^1_{k+1} formulas. Applying Section 9.4 to both presentations shows

```
B_k(g) := [1_J forces R_k(check g)] is Delta_{k+3}^H.
```

The equality of the two forcing predicates follows from ordinary forcing
invariance under equivalence in ZFC. This use of BOTH presentations saves
a level in the minimization step.

### 9.6 Least-bound selection and the final count

The canonical well-order of HC^L has the good-initial-segment property:
`I(g) = {h in HC^L : h <_L g}` is an element of HC^L, and its graph as a
function of g is Delta_1^H. A precise source is the proof of Theorem 22.1
in [Kanovei and Lyubetsky, arXiv:1702.03566, printed p.
32](https://arxiv.org/pdf/1702.03566): it states both Delta_1 definability
of the ordering and Delta_1 definability of its initial segments. Whether
the displayed source uses the strict or non-strict segment only changes
the bounded exclusion of g itself.

Set s = k+3. Because B_k is Delta_s^H, the formula

```
Good_k(g) iff Func(g) and B_k(g)
              and forall h in I(g)
                    (not Func(h) or not B_k(h))
```

is Delta_s^H. The universal quantifier over I(g) is BOUNDED. Substituting
the total Delta_1-definable function I preserves Sigma_s and Pi_s for
s >= 1: use an existential definition of its graph for the Sigma form,
and a universal implication for the Pi form.

Section 3 ensures that B_k has a solution. Thus Good_k defines exactly
one function g_k. The graph of h_k(n)=g_k(n)+1 has a Sigma_s^H definition

```
exists g (Good_k(g) and x=g(n)+1).
```

Its alternative universal formulation also makes it Pi_s^H, using unique
existence of g_k; only the Sigma formulation is needed. Translate to
second-order arithmetic in L using the HC/projective correspondence:

| Predicate | Sufficient complexity |
|---|---|
| J membership | Sigma_1^H |
| Name eligibility | Sigma_1^H |
| Arithmetic forcing | Delta_3^H |
| Sigma^1_l / Pi^1_l forcing | Sigma_{l+2}^H / Pi_{l+2}^H |
| R_k(g): eventual naming bound in an extension | Delta^1_{k+1} |
| B_k(g): top forces R_k(check g) | Delta_{k+3}^H |
| Good_k(g): least such bound | Delta_{k+3}^H |
| Graph of h_k in H | Sigma_{k+3}^H |
| Graph of h_k in second-order arithmetic of L | Sigma^1_{k+4} |

This establishes **j(k)=k+4**. In particular,

```
N_3^{L[a]}(n) < N_7^L(C + 6 log_2(n+2))    eventually.
```

If one uses only the Delta_1 ordering relation, without its good initial
segments, an unbounded minimality test gives the weaker explicit choice
j(k)=k+5. The sharper bound above uses a verified property of the
canonical order, not an assumption that unbounded quantification is free.

The symbol bound still follows by inserting bin(n) once into the FIXED
graph formula for h_k. Constants absorb all normalization, certificate,
and HC-coding formulas. The eventual cutoff may depend on the generic
real; no uniform cutoff was proved.

### 9.7 Audit conclusion and remaining limits

The qualitative theorem in Sections 3-5 does not need to be withdrawn.
Its original finite recursion was insufficient for the quantitative
count, which is supplied above. The new arithmetic certificate lemma,
maximum-principle reduction, and complexity accounting are paper
arguments in these notes, not quotations of a literature theorem.

No step assumes full set-theoretic forcing over HC, that J belongs to
HC, that all real names form a set in HC, or that the entire second-order
truth predicate has a finite definition. At each use of a second-order
truth predicate, k is fixed. The supply of countable names and the
existence of deciding antichains are justified in L by ccc set forcing.

The same-level growth comparison and the optimal value of j(k) remain
open in these notes. This audit was not performed by an independent
agent or human referee, and no formalization is claimed.

## 10. Sharpening arithmetic forcing using the construction models

Follow-up dated 2026-11-28. **Result [paper, pending independent review]:
j(k)=k+1 suffices.** The intermediate improvement obtained by treating
arithmetic formulas alone is j(k)=k+2. Passing to bounded formulas about
arbitrary HC names and using the HC/projective correspondence in both
directions saves a further level.

The coarse Delta_3^H arithmetic certificate of Section 9 remains valid.
It is superseded by a Delta_1^H description ON VALID INPUTS. This domain
qualification is essential: the graph extended by false to invalid
conditions would define J by forcing a tautology, and we have not shown
J itself is Delta_1^H.

### 10.1 Countable construction models preserve generic filters

Use Definition 6.1 and the single-factor case of Lemma 6.3 of
[arXiv:1408.3901v2](https://arxiv.org/pdf/1408.3901v2). Write

```
S_alpha = union { U_beta : beta < alpha },
M_alpha = the canonical countable transitive construction model,
```

where S_alpha belongs to M_alpha and is countable there. Every predense
D in M_alpha for S_alpha remains predense in J. The models M_alpha are
the actual construction models, not arbitrary countable models that
merely contain S_alpha.

**First check: preservation of incompatibility.** Predensity preservation
alone for an arbitrary pair of posets would not suffice. In this tree
presentation it does give the needed additional property. If S,T in
S_alpha are incompatible in S_alpha, let

```
D_{S,T} = { R in S_alpha : [R] intersect [S] intersect [T] is empty }.
```

This set belongs to M_alpha and is dense in S_alpha. Indeed, no R in
S_alpha can have all its branches in [S] intersect [T], since then R
would itself be a common extension. The complement of that closed
intersection therefore contains a nonempty relatively open part of
[R]; restrict R to a suitable finite node to avoid the intersection.
Closure under restrictions keeps that condition in S_alpha.

By Lemma 6.3, D_{S,T} is predense in J. If a new condition Q of J were
below both S and T, it would have to be compatible with a member of
D_{S,T}, which is impossible from the displayed disjointness. Thus old
incompatibility remains incompatibility in J. This argument also works
for a finite tuple of old conditions with no common extension.

Now let G be J-generic over L and G_alpha = G intersect S_alpha. It meets
every dense set of S_alpha belonging to M_alpha: such a dense set is
predense in J, and G is upward closed. It is a filter. For directedness,
given S,T in G_alpha, use in M_alpha the dense set

```
{ R in S_alpha : R <= S,T or R incompatible with S
                              or R incompatible with T }.
```

G_alpha meets it. The last two alternatives are impossible by preserved
incompatibility and the fact that G is a filter. Consequently
G_alpha is S_alpha-generic over M_alpha and

```
M_alpha[G_alpha] is a transitive submodel of L[G].
```

This does not say that S_alpha is a complete suborder for EVERY dense
subset in L. The completeness being used is relative to M_alpha.

### 10.2 Local forcing agrees for bounded formulas

Let theta be a bounded formula of set theory. Suppose p is in S_alpha,
and the finitely many names sigma_i belong to M_alpha and are
S_alpha-names there. Then

```
p forces_J theta(sigma_i)
  iff M_alpha satisfies [ p forces_{S_alpha} theta(sigma_i) ].
```

**Forward soundness of a local decision.** If M_alpha makes the displayed
local forcing assertion, every full generic G containing p restricts as
in Section 10.1. Evaluation of these names agrees in the two extensions,
by recursion on names. Bounded formulas are absolute between the
transitive models M_alpha[G_alpha] and L[G]. Hence p forces theta in
the full forcing.

**Converse without lifting local generics.** If M_alpha does not think
p forces theta, its ordinary forcing theorem gives q <= p in S_alpha
with M_alpha satisfying q forces not theta. The negation of a bounded
formula is bounded. Applying the soundness direction to this local
negative decision yields q forces_J not theta. That contradicts p
forces_J theta. This proves the equivalence. We never need to claim that
every M_alpha-generic filter can be extended to a generic filter over L.

Arithmetic formulas with reduced real names are covered too: their
number quantifiers are bounded by check omega in set theory. Include
the canonical names for the standard arithmetic structure when needed.

### 10.3 The complexity of the local certificate

For any finite list of hereditarily countable J-names and any condition p,
there is a sufficiently large construction index alpha such that p lies
in S_alpha and all these names belong to M_alpha and are S_alpha-names.
Their condition supports are countable, hence bounded in the stage
sequence; the constructible ranks of the names are also countable.

The canonical stage data (alpha,S_alpha,M_alpha) admit a Sigma_1^H
certificate. To check this explicitly, supply the actual stage prefix,
an initial constructible hierarchy long enough to include M_alpha, and
its countable satisfaction predicates. Proposition 6.2 checks the prefix
by Delta_1 formulas. The definition of M_alpha is then checked by the
specified least-model condition, testing earlier candidate levels in the
supplied hierarchy. All these levels, their satisfaction predicates, and
the initial segments used to verify leastness are countable in L.
Their remaining verification uses bounded quantifiers. Existence of this
countable certificate is Sigma_1^H. This is not a test that an arbitrary
model is correct about J; the certificate identifies the actual canonical
construction stage.

Truth in a supplied countable set model M is uniformly Delta_1 over H:
supply its satisfaction relation, check the Tarski clauses on M and the
formula codes using bounded quantifiers, and use uniqueness. Computing
the syntactic forcing transform of a bounded formula is effective; its
code can be checked using number quantifiers. Therefore the assertion

```
exists alpha,S,M [ canonical-stage certificate
                   and p in S and sigma_i in M are S-names
                   and M satisfies p forces_S theta(sigma_i) ]
```

is Sigma_1^H. Section 10.2 proves its correctness. On valid inputs, the
complement has the Sigma_1 certificate

```
exists q <= p exists alpha,S,M
    [ q in S, the names are captured at this stage,
      and M satisfies q forces_S not theta(sigma_i) ].
```

Consequently bounded-formula forcing, and in particular arithmetic
forcing, has both a Sigma_1 and a Pi_1 definition on valid arguments.
The bound is uniform in bounded-formula codes. This is the promised
improvement from the coarse Delta_3 bound.

Existence of a stage certificate for sigma also gives a Sigma_1^H
predicate HCName(sigma) for valid hereditarily countable J-names. In
universal quantifier clauses the guard is written as an implication;
outside the valid domain, the two forcing presentations need not agree.
No conclusion that HCName or J membership is globally Delta_1 follows.

### 10.4 Names for all of HC in the extension

To use bounded set formulas rather than only arithmetic ones, one needs
HC names for every HC object in the extension. This has a precise
reference: **Goldstern's name reduction lemma**, Lemma 1.2.2 in
[Schlicht, Advanced Topics in Mathematical Logic, Bonn 2016 lecture
notes, pp. 6-7](https://www.math.uni-bonn.de/people/schlicht/2016%20Lecture%20notes%20on%20forcing.pdf).
Its hypothesis is P SUBSET OF H_kappa, with kappa regular and P
kappa-cc. If p forces a name to belong to H_kappa, it has an equivalent
name in ground-model H_kappa below p. Apply it with kappa=omega_1 and
P=J. Lemma 1.2.1 in the same source shows that HC names evaluate in HC.

This application does not use Lemma 1.2.3 from that source, which assumes
P IS AN ELEMENT OF H_kappa. J is not an element of HC^L. Section 10.2
supplies the replacement for its bounded-formula base case.

For completeness, the name-reduction proof enumerates the transitive
closure of the named object in membership-compatible order of some
countable ground-model length. Ccc bounds that length below omega_1.
Choose countable antichains for the membership decisions and recursively
rebuild the names along that countable order. The resulting entire name
is hereditarily countable.

### 10.5 Preservation of the Levy level over HC

Let theta be a Sigma_n or Pi_n formula of the Levy hierarchy over HC,
n >= 1. Interpret its quantifiers in HC of the forcing extension, not
in the full universe. Normalize to unbounded blocks followed by a bounded
matrix. HC satisfies Collection; bounded quantifiers can be handled by
the usual Levy normal forms. No formula-size bound is needed at this
step, since the naming-level predicate will be fixed for each k.

Use Section 10.3 for the bounded matrix. At an existential HC quantifier,
the ordinary maximum principle plus Goldstern's lemma gives

```
p forces exists x in HC A(x)
  iff exists sigma (HCName(sigma) and p forces A(sigma)).
```

A name originally defined only below p is extended by the empty set off
p. At a universal quantifier use every sigma with HCName(sigma), because
all of them evaluate to HC objects and together they supply all possible
HC witnesses. Thus, on valid parameter names,

```
forcing a Sigma_n^{HC} formula has a Sigma_n^H definition;
forcing a Pi_n^{HC} formula has a Pi_n^H definition.
```

The Sigma_1 HCName guard is harmless in the first existential block.
In the first universal block its negation is Pi_1 and combines with the
Pi_1 matrix presentation. At subsequent alternations the corresponding
guards are absorbed. This is an external definition of the ordinary
forcing predicate restricted to HC formulas, not a class-forcing
theorem proved inside H.

Using real quantifiers alone at this point would yield Sigma_l^H /
Pi_l^H definitions for Sigma^1_l / Pi^1_l forcing, and hence the
intermediate bound j(k)=k+2. The full HC language saves one more level.

### 10.6 The improved naming count

Section 9.5 proved that R_k(g), eventual domination of the extension's
N_k by g, is Delta^1_{k+1}. Apply the HC/projective correspondence in
the EXTENSION first: R_k has equivalent Sigma_k and Pi_k definitions
over HC of that universe. These are the usual uniform translations,
valid in ZFC, so they may be used inside ordinary forcing. In particular,
well-founded real codes may use countable ordinal rank witnesses in HC.

Section 10.5 then gives

```
B_k(g) = [ 1_J forces R_k(check g) ] is Delta_k^H.
```

Here top and the check-name of g are valid parameters. The domain
qualification from Section 10.3 therefore creates no ambiguity.

Choose the <_L-least g with B_k(g), exactly as in Sections 5 and 9.6.
The good initial segments of <_L make Good_k(g) Delta_k^H. The graph of
h_k(n)=g_k(n)+1 is Sigma_k^H, since its definition existentially
quantifies over that unique g. Translating back to second-order
arithmetic of L gives a Sigma^1_{k+1} formula for h_k. Inserting bin(n)
once gives

```
N_k^{L[a]}(n) < N_{k+1}^L(C_k + 6 log_2(n+2))    eventually.
```

| Step | Section 9 bound | Section 10 bound |
|---|---|---|
| Arithmetic forcing on valid inputs | Delta_3^H | Delta_1^H |
| Bounded set-formula forcing on HC names | not used | Delta_1^H |
| Forcing Sigma_n / Pi_n formulas over HC | not used | Sigma_n^H / Pi_n^H |
| Eventual bound predicate B_k | Delta_{k+3}^H | Delta_k^H |
| Least-bound graph in H | Sigma_{k+3}^H | Sigma_k^H |
| Final sufficient j(k) | k+4 | k+1 |

For k=3 this gives level 4 in L instead of level 7. The constants and
selected bound are independent of the generic real; the eventual cutoff
may depend on it. The original PR file remains unedited.

### 10.7 What is still missing for the same-level comparison

The arithmetic-forcing overhead has been removed. The remaining extra
level enters earlier: uniform unique naming combines Sigma^1_k truth
with Pi^1_k uniqueness. Its Boolean combination, and the uniform bound
on all such names, was placed in Delta^1_{k+1}. The least-bound procedure
does not lower that level. Nothing above proves that this placement is
optimal for the special eventual-bound predicate.

A same-level result therefore needs either a lower-complexity definition
of the relevant bounds or a different argument acting on individual
naming formulas, with their sizes controlled. Full homogeneity gave
such a formula-wise translation for Cohen forcing. The construction-model
argument here supplies only the uniform eventual function bound; it does
not turn an arbitrarily chosen condition's forced value into the value
in the actual generic extension.

One additional consequence locates the issue more precisely: for k >= 2,
translate Sigma^1_k truth to Sigma_{k-1} over HC, apply Section 10.5,
and translate back. Thus forcing a fixed Sigma^1_k formula has a
Sigma^1_k definition with the fixed valid ground parameters. The analogous
Pi statement holds on the valid domain. This restores level preservation
for the forcing predicate itself. It does not remove the condition p,
select which forced numerical value occurs in the actual generic, or
establish a linear-size translation for every liberal input formula.
Those are separate requirements for the same-level growth comparison.

In particular, a logarithmic-budget same-level bound on the WHOLE naming
function would be too strong already in L: N_k^L is nondecreasing, so it
cannot satisfy N_k^L(n) < N_k^L(C+6 log_2(n+2)) eventually. The correct
same-level target remains a linear rescaling, not the logarithmic form
of the present one-level-higher theorem.

This section is a paper proof with references for its ingredients, not a
claim that the final naming comparison appears in those references.
It has been audited in this session but remains unformalized and awaits
independent review.

## 11. Audit of the one level bound and PR readiness

2026-11-28. **Verdict [paper]: j(k)=k+1 survives this audit.** The
construction certificate and the first Levy levels needed more explicit
justification; those details are supplied below. No independent referee
or formal proof has been obtained. The proposed stable statement and
proof have been extracted into `JENSEN-NAMING-UPPER-BOUND.md` so a reviewer
does not have to reconstruct the theorem from the exploratory history.

### 11.1 An explicit construction-stage certificate

Use alpha for the active nonzero stage throughout. Write u for the
canonical prefix <U_beta : beta<alpha>, S for its union, and M=L_kappa
for the specified least construction model. This consistent binding of
the active index should be stated in any clean write-up of Definition
6.1. Do not mix an arbitrary transitive model into this predicate.

Let UGraph(beta,V) be the Delta_1^H graph from Proposition 6.2. Then

```
Prefix(alpha,u) := u is a function on alpha
                  and forall beta in alpha UGraph(beta,u(beta))
```

is Delta_1^H. Bounded universal quantification does not add an unbounded
block; countable collections of Sigma_1 witnesses can be collected in H.

For the least-model test, supply an actual constructible hierarchy
transcript h up to kappa, with h(beta)=L_beta for every beta<=kappa,
and satisfaction relations T_beta for these set models. Also supply the
sets of finite assignments used by those relations. All this data is
hereditarily countable in L. The transcript is checked as follows:

- Start with the empty level, take the union at limits, and take Def at
  successors. Def is verified in BOTH directions: every proposed subset
  has a defining formula with parameters, and every formula and finite
  parameter tuple yields a subset in the next level. Formula codes are
  bounded by omega, parameter tuples by the supplied finite-assignment
  sets, and proposed subsets by the next level. There is no quantifier
  over all subsets of a level.
- Check every Tarski clause for every formula and assignment, with
  quantifiers bounded by the supplied sets. A supplied full satisfaction
  relation is unique; this is satisfaction for a countable SET model,
  not a truth predicate for H.
- Let Q(beta) say that h(beta) contains u and satisfies the construction's
  fixed model requirements: ZFC', active alpha below its omega_1, and
  countability there of the earlier U_beta. Test model requirements via
  T_beta. The ZFC' schema is tested by its recursively enumerable axiom
  codes, bounded by omega. The active alpha and u are actual parameters
  in the candidate model whenever Q holds.
- Require Q(kappa) and forall beta in kappa not Q(beta). EVERY smaller
  candidate ordinal occurs in h. Candidates of height greater than
  kappa cannot defeat leastness, so no unbounded universal quantifier
  over other models is needed.

Thus the stage relation can be displayed schematically as

```
Stage(alpha,S,M) iff exists u,kappa,h,T,...
    [ Prefix(alpha,u) and S=union ran(u) and M=h(kappa)
      and HierarchyAndTruthCheck(h,T,...)
      and Q(kappa) and forall beta in kappa not Q(beta) ].
```

After taking the Sigma_1 presentation of Prefix and bringing its
witnesses into the front block, the remainder is bounded. Hence Stage
is Sigma_1^H. The hierarchy and truth checks guarantee that an alleged
earlier model cannot be omitted or assigned a false satisfaction relation.
Existence follows from the actual canonical construction.

This closes the compressed step in Section 10.3. It does not claim that
an arbitrary model that BELIEVES it is a construction stage is acceptable.

### 11.2 Generic restriction and incompatibility

Section 10.1 is correct. The dense set avoiding [S] intersect [T] belongs
to M_alpha because emptiness of the intersection of the three compact
tree bodies can be tested by the finite-level tree criterion. That test
is arithmetic and absolute. No appeal to the model having all ambient
reals is involved. Predensity preservation then prevents old
incompatibilities from becoming compatibilities.

As an external cross-check, [Wansner, Aspects of Forcing in Descriptive
Set Theory and Computability Theory, Section 3.4.2, immediately after
Lemma 3.4.7, printed p.
104](https://www.math.uni-hamburg.de/en/personen/loewe/pdf/wansner.lucas.pdf)
explicitly states the generic-restriction consequence for its
Jensen-sequence presentation. This corroborates the mechanism; the
specific stage certificates above continue to use Definition 6.1 of
arXiv:1408.3901v2, not a silent substitution of the thesis's presentation.

### 11.3 The local forcing theorem uses enough of the local theory

M_alpha need not be a model with every power set. Nevertheless its
S_alpha is internally countable, and it has an internal P(omega).
A bijection with a subset of omega supplies P(S_alpha) inside M_alpha.
The regular-open completion of S_alpha is therefore a set there. Its
joins and meets exist for every family belonging to M_alpha.

The ordinary Boolean-value recursion for bounded formulas with its set
names and the density of deciding conditions are available in this
setting. These are the local forcing facts actually used in Section
10.2. We do not need to infer that M_alpha[G_alpha] satisfies full ZFC.
Its transitivity and agreement on evaluated names suffice for bounded
absoluteness. This makes explicit why the negative-decision argument
is legitimate for the stated ZFC' construction models.

The converse direction still does NOT require lifting each local generic
to a full generic. If local positive forcing fails, a local negative
deciding condition exists; soundness sends that condition to a full
negative decision. This contradicts a full positive decision below it.

### 11.4 The first Levy levels with their name guards

Let A(sigma) be the Sigma_1^H eligibility predicate HCName. For a fixed
bounded matrix delta, let F_0^+ and F_0^- be respectively Sigma_1 and
Pi_1 presentations of its forcing predicate. They agree on VALID inputs.
No statement about their agreement on invalid names is required.

For an existential Sigma_1 formula over HC, use

```
exists sigma (A(sigma) and F_0^+(p,sigma,parameters)).
```

This is Sigma_1^H: the eligibility witnesses and local positive forcing
certificate are all existential. The maximum principle chooses a name
for an HC witness, and Goldstern's lemma replaces it, below p, by an
actual hereditarily countable name. Such a name evaluates in HC in every
generic extension, so its eligibility is genuine.

For a universal Pi_1 formula, use

```
forall sigma (not A(sigma) or F_0^-(p,sigma,parameters)).
```

Both disjuncts are Pi_1. The resulting formula is Pi_1, and no invalid
name can impose a false requirement.

At level 2 write A(sigma) as exists u a(sigma,u), with a bounded, and
write a Sigma_1 forcing predicate as exists v f(sigma,v). Then the
universal step has the form

```
forall sigma forall u exists v
    (not a(sigma,u) or f(sigma,v)),
```

which is Pi_2. The existential step combines the eligibility witness with
an existential name, followed by a Pi_1 forcing predicate, and is Sigma_2.
Thereafter the same induction adds exactly one block per alternation.
Repeated quantifiers of the same polarity are absorbed in that block.

For the Levy normal-form reduction, HC in each ZFC forcing extension is
a model of Collection: an HC domain is countable, and a countable choice
of HC witnesses has an HC union of transitive closures. Thus bounded
universal quantifiers preceding existential blocks can be collected
without increasing the Levy level. The dual steps use negation. No
Power Set axiom for HC is needed.

This establishes Section 10.5, including its level-1 cases. It is a
definability statement for forcing; it does not assert that the local
models are elementary submodels of the full extension at higher levels.

### 11.5 The correct name-reduction hypothesis

Goldstern's lemma applies with J SUBSET OF HC^L, ccc, and regular
omega_1^L. These are exactly the assumptions of Lemma 1.2.2 in the cited
Bonn notes. It gives an HC name for a witness below the relevant
condition. The value of any such name is HC, since J preserves omega_1.
The different hypothesis J IN HC^L, present in Lemma 1.2.3, has not been
used. That distinction is essential to this proof.

### 11.6 The final count still gives k+1

For fixed k, the two projective presentations of R_k are equivalent in
ZFC, not just in the ground model. Translate each to HC in the extension
before applying the forcing preservation result. This gives B_k both
Sigma_k^H and Pi_k^H definitions. The map from a ground-model function
g to its canonical check-name is a total Delta_1 map on the intended
domain; substituting it preserves these classes for k>=1.

Least-bound selection uses the good initial segments of <_L, as already
checked in Section 9.6. It stays Delta_k^H; projection to g_k(n)+1 is
Sigma_k^H. The final HC-to-projective conversion yields Sigma^1_{k+1}.
The numeral is inserted once into this fixed graph formula. No
normalization of the arbitrary size-n naming formulas is counted as
free linear overhead: the compiler operates on the fixed universal
naming predicate for this k.

The top-forced eventual bound exists by the countable-antichain diagonal
argument in Section 3. It does not give a generic-independent numerical
cutoff. All constants and the selected function are ground-model
objects independent of the generic, while the eventual cutoff may vary.

### 11.7 Audit verdict

| Step | Verdict | Detail retained for review |
|---|---|---|
| Canonical-stage certificate | Correct after expanding the check | All earlier candidate levels and all Tarski clauses are tested |
| Generic restriction | Correct | Old incompatibility is preserved, not merely predensity |
| Bounded local forcing | Correct | Internal countable forcing has a Boolean completion in the stated local theory |
| HC witness names | Correct | Use the subset version of Goldstern's lemma |
| Levy-level preservation | Correct on valid parameters | First universal guard is Pi_1; higher levels are counted explicitly |
| Final j(k) | k+1 remains supported | This is a sufficient bound, not an optimality result |
| Same-level comparison | Unresolved | Uniform naming and formula-wise size control remain distinct issues |

These verdicts refer to the paper proof above, including the added
justifications. Repeated audits by the originating agent are not independent review.
No novelty or publication-priority claim has been made.

### 11.8 Proposed PR scope

A focused DRAFT research PR is now appropriate for review of the stable
candidate theorem. Suggested title: "Add a one level Jensen naming upper
bound". Suggested summary:

```
Add a paper proof that, for canonical Jensen forcing and each fixed k,
N_k^{L[a]}(n) is eventually below N_{k+1}^L(C_k+6 log_2(n+2)). The proof
uses canonical construction-stage certificates, forcing definability
over HC, and a definable ground-model eventual bound. Record the full
audit trail and retain the same-level question as open.

Validation: checked the named construction, predensity, name-reduction,
and HC/projective ingredients against their sources; audited the stage
certificate and first Levy levels on paper. Not formalized or
independently refereed. No literature novelty claim.
```

Keep the theorem note, research notes, and DEVLOG as the initial scope.
Do not relabel the original PR's same-level question as settled. The
original PR file is still untouched. A draft allows review of this
specific result before treating it as a merged theorem.

At completion of that audit, no remote PR, commit, or push had been made.
The checkout was still on the unrelated EP488 branch. The other local
untracked files are unrelated to this work.

## 12. Draft PR preparation

2026-11-28. A draft PR was opened for the clean proof and
research notes, retaining the same-level comparison as open. The branch
`codex/jensen-naming-upper-bound` was created from current main at
`c04776f3da13800edae97e37a7e1f2094ba0f889` (after PR #47). The prepared
change includes only `JENSEN-NAMING-UPPER-BOUND.md`, these research notes,
and the DEVLOG entry. It leaves the original PR #46 file untouched.

The proposed theorem remains a paper proof pending independent review.
The same-level linear-rescaling comparison remains open. Publication is
being performed through the GitHub API; the local EP488 branch and all
unrelated files are left in place.

## 13. The remaining level and the limits of uniform bounds

2026-11-28. Follow-up to draft PR
#50.
**The full same-level comparison remains open.** This investigation
establishes a ceiling for the current method and a positive same-level
result for fixed total naming families. These are paper arguments,
using the forcing lemmas of the draft, pending independent review.

The distinction below corrects the earlier suggestion that one might
simply lower the complexity of the single selected bounding function.
For the entire record function, that particular strategy is impossible.

### 13.1 Berry obstruction to a same-level total bounding function

**Lemma [paper].** Let f : omega -> omega be total and have a fixed
parameter-free Sigma^1_k graph in L, k>=1. For every total computable h,

```
N_k^L(n) > f(h(n))    eventually.
```

**Proof.** With n inserted once as bin(n), a fixed Sigma^1_k formula
names f(h(n))+1: existentially quantify the number h(n), verify the fixed
arithmetic computation of h, use the graph of f, and add 1. All added
quantifiers are over numbers and preserve the liberal class. Its size is
C_{f,h}+6 log_2(n+2), which is at most n eventually. QED.

The same conclusion holds for a fixed Pi^1_k graph: total functionality
converts it to a Sigma^1_k graph using the naming-duality construction.
Finite numerical constants in a definition do not evade the lemma.
Arbitrary real parameters WOULD change its hypotheses.

**Corollary [paper].** No single total function with a parameter-free
Sigma^1_k or Pi^1_k graph in L eventually bounds N_k^{L[a]}.

For k>=3, use the existing lower comparison
`N_k^L(n) <= N_k^{L[a]}(A n+A)`. If such an f bounded the extension's
record eventually, f(A n+A) would eventually bound N_k^L(n), contrary
to the lemma. For k<=2 use exact absoluteness and h(n)=n.

Thus the k+1 level of the total ground-model bound constructed in
Sections 5 and 10 is OPTIMAL FOR SUCH A DEFINABLE BOUNDING FUNCTION.
It is not proved optimal for a naming-function comparison. In a proposed
same-level inequality, the bound `N_k^L(Cn+C)` need not itself have a
Sigma^1_k graph. There is no contradiction between that inequality and
this corollary.

In particular, further improvements to arithmetic forcing cannot make
the existing single-function argument yield a same-level theorem. Its
bounded-forcing base is already Delta_1; the Berry obstruction remains.

### 13.2 A sharper obstruction to lowering the bound predicate

For k>=2, the nonempty predicate B_k(g) from Section 10.6 cannot have a
parameter-free Sigma_{k-1}^H definition.

**Proof [paper].** Put s=k-1>=1 and suppose B_k(g) is Sigma_s^H. Write
it as `exists w C(g,w)`, where C is Pi_{s-1}; include the bounded test
that g is a function. Choose the <_L-least PAIR (g,w) satisfying C.
The matrix C and bounded exclusion of earlier pairs give a Delta_s^H
definition of this selected pair, using the good initial-segment map.
For s=1 the bounded matrix and the Delta_1 initial-segment map give the
same stated bound. Project to the selected g and its numerical values.
Its graph is Sigma_s^H, hence Sigma^1_k in L. It satisfies B_k, so it
eventually bounds the extension's records, contradicting Section 13.1.
QED.

This rules out the straightforward positive existential improvement of
B_k. It does NOT prove that B_k is not Pi_{k-1}^H, nor does it give a
completeness classification of B_k. Lower-complexity hypotheses must be
tracked by polarity rather than treated as interchangeable.

### 13.3 Same-level bounds for fixed total naming families

Audit update, 2026-11-28: Section 16 checks this proposition in detail.
It survives with its stated hypotheses and has been added to the clean
proof. The separate-agent report in Section 14 did not review it.

**Proposition [paper, using the draft's forcing lemmas].** Fix k>=2 and
a parameter-free Sigma^1_k formula phi(n,m). Suppose the top condition
forces that phi is the graph of a total function f : omega -> omega.
Then there is a fixed parameter-free Sigma^1_k-definable total function
g in L such that

```
1_J forces f <=* check g.
```

Consequently, for some C_phi independent of the generic,

```
f^{L[a]}(n) < N_k^L(C_phi+6 log_2(n+2))    eventually.
```

**Proof.** Define two eventual-bound tests for a ground-model g:

```
R_plus(g)  := exists b forall n>=b exists m<=g(n) phi(n,m);
R_minus(g) := exists b forall n>=b forall m
                             (not phi(n,m) or m<=g(n)).
```

R_plus is Sigma^1_k and R_minus is Pi^1_k, since number quantifiers
are free in the liberal classes. They are equivalent in every J-generic
extension by the FORCED totality and uniqueness of phi. Apply the
HC/projective correspondence at level k-1, then the draft's Levy forcing
preservation to the two presentations. Their top-forcing predicates
agree and are Delta_{k-1}^H. Ccc plus bounding gives a solution in L.
Its <_L-least choice has a graph at the same HC level, and hence a
Sigma^1_k graph in L. Add 1 and insert the numeral once to obtain the
displayed naming bound. QED.

This removes the extra level for an individually fixed, uniformly total
family of names. It does not bound the full record function by a
same-level definable total function; Section 13.1 proves that impossible.
The case k=1 can instead be handled directly by analytic absoluteness.

The assumption about the TOP condition is material. If only the actual
extension sees phi as total, the truth lemma supplies some p in G that
forces this. The corresponding proof below p retains p as a real
parameter. It is precisely the parameter we are trying to eliminate.

### 13.4 Totalizing all naming formulas is impossible

A tempting extension of Section 13.3 is to make one total Sigma^1_k
interpreter F(e,m): return the number named by formula e when it names
one, and a default otherwise. Such an interpreter is impossible, even
within one fixed universe W.

Indeed, suppose F were total and single-valued, and agreed with every
eligible unique name. For each n enumerate the finitely many canonical
formula codes of size <=n. A number can encode the finite list of their
F-values. The fixed Sigma^1_k predicate checking this list uses only
number quantifiers and bounded number conjunctions. It therefore defines
a total Sigma^1_k function H(n), the maximum of the list, with default
0 if the list is empty. Every unique name of size <=n is represented,
so H(n)>=N_k^W(n). The Berry argument inside W names H(n)+1 with only
C+6 log_2(n+2) symbols, contradicting the definition of N_k^W(n).

Thus "make every input a valid total family member" cannot bridge the
restricted proposition to the full record comparison. Partiality and
recognition of valid names are substantive issues, not just bookkeeping.

### 13.5 Generic bits and arithmetic computations have a lower ceiling

The canonical generic real has a very simple HC name: in reduced notation,

```
tau_a = { (m,T_s) : s is a finite binary string,
                   length(s)=m+1, s(m)=1 },
```

where T_s is the clopen tree with stem s. These trees belong to U_0
in Definition 6.1. Each generic meets the finite clopen level antichain,
so tau_a evaluates to its generic real. Restoring check-numerals gives
an actual hereditarily countable name, definable without parameters by
a Delta_1 construction over H.

Let chi(a,n,m) be a fixed ARITHMETIC formula that the top condition
forces to define a total function f_a. Its eventual-bound test is
arithmetic with the two real names tau_a and check g. The bounded-forcing
base of Section 10.3 makes its top-forcing predicate Delta_1^H.
Choosing the least bound and translating back gives a Sigma^1_2 graph
in L. Hence

```
f_a(n) < N_2^L(C_chi+6 log_2(n+2))    eventually.
```

For example, this applies to the total function BB^a(n): its graph is
arithmetic relative to a, since only finitely many programs have length
<=n and halting computations and their maximal times are expressible
with number quantifiers. Thus simple generic-bit encodings, gap lengths,
and this fixed oracle Busy Beaver family do not supply a counterexample
to the level-3 growth comparison.

This is a consequence of the particular bounded-forcing definitions and
ccc bounding used here. It does not follow merely from a being a
Pi^1_2 singleton. It does not cover arbitrary level-3 quantification
over the entire power set of omega.

### 13.6 A genuinely false stronger uniform comparison

There cannot be a bound `N_k^{L[a]}(n)<=N_k^L(h(n))` holding for ALL
Jensen generics and all n past a GENERIC-INDEPENDENT cutoff, for any
fixed ground-model h and k>=3.

Fix the constant-size Sigma^1_3 formula saying that x is the least
element of the unique J-generic real. For any chosen n beyond its size
and the proposed cutoff, choose m>N_k^L(h(n)). The clopen condition with
stem 0^m 1 belongs to J and forces this formula to name m. A generic
through that condition violates the proposed comparison at that n.

This does not refute the intended growth comparison. It varies the
generic with n. An eventual comparison may have a cutoff depending on
the generic, and a same-level linear-rescaling constant may also depend
on the fixed extension. Finite-budget differences cannot be promoted
to a growth separation by interchanging those quantifiers.

### 13.7 Where this leaves the original question

The one-level theorem of PR #50 remains the established candidate in
this project. Its last level cannot be removed by selecting a single
same-level definable total bound. The restricted total-family result
shows that the extra level is not needed for every fixed collection of
names: it enters when valid, possibly partial naming descriptions are
collected into the full record function.

The unsolved target is still, for a fixed Jensen-generic extension,

```
exists C forall n  N_k^{L[a]}(n) <= N_k^L(Cn+C)
```

or an eventual form with the finite initial cases absorbed in C. A
route to that target must control the individual descriptions and the
cost of removing their deciding-condition parameters, while allowing
the ground-model record function itself to remain the bound. It cannot
replace that record function by one total Sigma^1_k-definable function.

The modified higher-definability Jensen forcings in [Kanovei and
Lyubetsky, Axioms 13 (2024), 96](https://www.mdpi.com/2075-1680/13/2/96)
have additional definable-genericity requirements; results about their
constructible definable reals are not being transferred to the specific
canonical J used here. No source located in this follow-up settles the
remaining same-level growth comparison.

## 14. Independent agent review of PR #50

2026-11-28. A separate agent independently reviewed
the one-level proof, reading the clean proof before the exploratory
notes and checking the primary construction and name-reduction sources.
The reviewed PR head was `abbfa8830e56bfabd580617211b6a0fb4bb81720`; the
clean-proof blob was `9e485dc58fdd8f1b9c10bb5a0a9b0fe3bc3e0949`.
The full report is
[Independent review of the one-level Jensen naming bound](reviews/JENSEN-ONE-LEVEL-INDEPENDENT-REVIEW.md).

**Review verdict: correct as a paper argument with Section 11 included;
no substantive gap identified in j(k)=k+1.** In particular, the reviewer
found no extra quantifier level hidden in the construction certificates
or the guarded Levy induction. This replaces the earlier status of
awaiting a separate-agent review; the earlier self-audit entries remain
as historical records. It does not amount to formal verification or
independent human refereeing, and PR #50 remains a draft.

### 14.1 Load-bearing steps checked independently

| Step | Review verdict | Essential qualification |
|---|---|---|
| Construction-stage recognition | Correct, Sigma_1 over HC^L | Witnesses are actual HC sets; the hierarchy includes every earlier candidate and full set-model satisfaction relations |
| Generic restriction and local bounded forcing | Correct | Preserve old incompatibility, prove directedness, and use local negative decisions rather than assuming every local generic lifts |
| Sufficiency of ZFC' | Correct for the stated bounded-forcing argument | Internal countability and P(omega) supply P(S_alpha) and its Boolean completion |
| HC-name reduction | Correct | Use the subset hypothesis in Goldstern's lemma, not the stronger elementhood hypothesis |
| Levy hierarchy preservation | Correct on valid parameters | Sigma_1 eligibility guards are absorbed into the leading blocks; no globally Delta_1 typed forcing graph is claimed |
| Parameter removal and final level | Correct | Translate to HC in the extension first, then use good initial segments for least-bound selection |

The review concerns the clean one-level proof and its expanded Section 11
justifications. It is not an independent audit of every exploratory
claim or of all the later same-level corollaries in Section 13.

### 14.2 Presentation omissions and their explicit completions

The reviewer identified three places to expand. These are recorded as
presentation requests, not as demonstrated failures of the theorem.

1. **Exhaustion of finite assignments in a stage certificate.** Merely
   supplying some assignment sets would not suffice for the Tarski
   check. For each supplied model level A, supply the sequence F_n of
   assignments of length n. Check F_0 consists exactly of the empty
   assignment and check both directions of F_(n+1)=F_n times A, using
   concatenation. Require every supplied member to be an assignment of
   the stated length. With n bounded by omega and the other quantifiers
   bounded by the supplied sets, these are bounded checks. Induction on
   n proves that every finite assignment occurs. This makes explicit
   what Section 11.1's finite-assignment verification must include and
   leaves the stage certificate Sigma_1.
2. **Finite tree cover to a forced numeric bound.** Suppose the finite
   family F_n of deciding conditions covers the body of the new tree U.
   For any R <= U, the finitely many closed sets [R] intersect [T],
   T in F_n, cover [R]. At least one contains a nonempty relatively open
   piece of [R]. A finite restriction of R to that piece is below T,
   since the trees are pruned. Thus F_n is predense below U. Every
   generic containing U meets a strengthening of one of these finitely
   many deciders, so its value is at most the maximum of their decided
   values. The bound follows for each n; covering selected branches
   alone would not have been an adequate argument.
3. **Uniform truth with unrestricted arithmetic depth.** At fixed k >= 1,
   effective normalization of liberal Sigma^1_k syntax gives a uniform
   Sigma^1_k truth predicate. Uniform truth for the varying arithmetic
   matrices is Delta^1_1, rather than arithmetic; use the presentation
   absorbed by the innermost set-quantifier block. Normalization may
   change formula size, but this proof keeps the original formula code
   and original node count in the fixed universal predicate. It does
   not require a size-preserving normal-form translation of every
   input description. This supports the Bad_k and R_k level count.

These expansions supply the details requested by the reviewer without
changing the clean theorem or its quantifier count. The independent
report preserves the review of the original clean-proof blob. No wrong
step was identified in that proof read together with its expanded notes.

### 14.3 Remaining status

The one-level candidate has now survived a separate-agent review. The
same-level target `N_k^{L[a]}(n) <= N_k^L(Cn+C)` remains open. Neither the
review nor the three expansions removes that last level or proves it
necessary for the naming comparison. No merge, novelty claim, or claim
of formal verification follows from this review.

## 15. Explaining the comparison and incorporating review clarifications

2026-11-28. The discussion after the independent review exposed an
ambiguity in the informal phrase "L can name something larger than
anything L[a] names at a fixed complexity level." The description-length
bound is essential. At each budget n the extension has a finite record;
the theorem supplies a different larger number h_k(n) in L, using
complexity level k+1 and a logarithmic description budget. Every natural
number is nameable by its numeral with sufficiently long syntax, so no
single number beats all unrestricted descriptions.

Added a "Reading the comparison" section to the clean proof. It explains
that L is strictly contained in L[a], that their natural numbers agree,
and that the comparison gives L a higher logical-complexity allowance.
The selected function h_k and description constant are independent of
the generic, while the eventual cutoff may vary. The same-level question
with linear rescaling remains open. This is clarification of the existing
theorem, not a new comparison result.

Also incorporated the three Section 14.2 presentation completions into
the clean proof: exhaustive finite assignments in stage certificates;
finite cover to predensity and a forced numerical bound; and uniform
truth for liberal syntax while retaining the original node count.
The independent report remains a review of its explicitly identified
earlier revision; it has not been relabelled as a review of this edit.

## 16. Audit and promotion of the fixed-total-family result

2026-11-28. A careful audit of Section 13.3, for
addition to PR #50 if sound. **Verdict: correct as a paper consequence
of the draft's forcing lemmas, with k>=2, one fixed parameter-free phi,
and totality and functionality forced by the top condition.** No extra
level or hidden real parameter was found. The clean proof now includes
the proposition and its full argument. This is the originating agent's
audit; the earlier independent agent reviewed the one-level theorem,
not this additional proposition.

### 16.1 Exact hypotheses and the two bound tests

Fix a parameter-free liberal Sigma^1_k formula phi(n,m), with only the
two indicated free number variables, and assume
`1_J forces forall n exists exactly one m phi(n,m)`. In each generic
extension let f_phi be that function. A ground candidate g is always
a total function omega -> omega. Define R_plus and R_minus exactly as
in Section 13.3.

For any generic extension and any candidate g:

- If R_plus holds with cutoff b, then for each n>=b its witness is the
  unique phi-value, so every phi-value is <=g(n). This proves R_minus.
- If R_minus holds with cutoff b, totality supplies a phi-value at each
  n>=b; the test bounds it by g(n), proving R_plus.

Both therefore say f_phi <=* g. The equivalence holds in every J-generic
extension because the hypothesis is forced by the top. No equivalence
in arbitrary other universes is needed.

The hypotheses do work here. With phi identically false, R_minus is
true and R_plus false, so dropping totality breaks the second direction.
With phi identically true, R_plus is true for any natural-valued g but
R_minus false, so dropping functionality breaks the first direction.
These arithmetic examples locate the precise failed steps in proposed
weakenings, rather than defects in the stated proposition.

### 16.2 Projective and HC level count

All extra quantifiers in R_plus and R_minus are number quantifiers.
Arithmetic access to g(n) adds no projective level. The liberal closure
rules give R_plus in Sigma^1_k and R_minus in Pi^1_k, even for non-prenex
phi. No uniform truth predicate ranging over different input formulas
or predicate recognizing successful names is introduced here.

Put r=k-1>=1. Apply the HC/projective correspondence in the extension
before applying forcing preservation. For a fixed ground g this gives
a Sigma_r HC presentation of R_plus(g) and a Pi_r presentation of
R_minus(g). Lemma 3 of the clean proof gives the corresponding Sigma_r^H
and Pi_r^H forcing presentations at 1_J. The top condition and every
check-name of an HC candidate are valid names. The canonical check-name
map is Delta_1, so substitution preserves these levels, including r=1.

The two top-forcing predicates agree because the equivalence is forced.
This is a semantic justification for using the two presentations; we do
not quantify over all generics or test equivalence as an extra conjunct
inside the formula. Include the same low-complexity function-domain
guard in both presentations and make them false on nonfunctions. Thus
B_phi is Delta_r^H on H with that typed domain.

The exact correspondence, including its parameter-free form and the
dual classes, was rechecked in [Kanovei-Lyubetsky, Mathematics 11 (2023),
Section 17, equation (1)](https://www.mdpi.com/2227-7390/11/11/2517).
This application uses the draft's forcing-preservation lemma. It does
not invoke Schlicht's Lemma 1.2.3 with the inapplicable J in HC
hypothesis; the underlying name-reduction input remains Lemma 1.2.2
with J subset of HC.

### 16.3 Existence of a top-forced bound and parameter audit

Ordinary set forcing and the maximum principle give a J-name dot f_phi
that the top forces to be the total function defined by phi. Its
particular choice plays no definitional role in B_phi.

Bounding makes the conditions forcing dot f_phi <=* check(g) for some
ground g dense. In L choose a maximal antichain of them, countable by
ccc, and choose bounds g_i for its conditions p_i. Diagonalize with
g(n)=max_{i<=n} g_i(n), repeating entries if the antichain is finite.
In a generic meeting p_i, for sufficiently large n one has n>=i and
f_phi(n)<=g_i(n)<=g(n). Hence the top forces the eventual bound, so
B_phi is nonempty in L. The cutoff can depend on which p_i is met and
on its local eventual cutoff.

The formula defining B_phi uses only the fixed syntax of phi, the
canonical Jensen forcing definitions, and the candidate variable g.
The chosen name, antichain, bounds, and generic are used to establish
existence, not inserted as real parameters. The fixed formula code can
be incorporated as finite syntax; it is not an arbitrary real parameter.

If only one extension satisfies totality and functionality, the truth
lemma supplies a condition p in its generic that forces this. Repeating
the proof below p defines the relevant bound predicate using p. The
stated argument does not remove this parameter, so the top-forced
hypothesis is retained. This is a limitation of this argument, not a
proof that every such weaker hypothesis is impossible.

### 16.4 Least selection, especially k=2

Use the good canonical L well-order and its strict initial-segment map
I(g)={u:u<_L g}. The source recalls the corresponding inclusive map;
removing g by bounded Separation gives the strict map at the same
Delta_1 level. The good-map property was rechecked in the proof of
[Kanovei-Lyubetsky, arXiv:1702.03566, Theorem 22.1, printed p.
32](https://arxiv.org/pdf/1702.03566).

Good_phi(g):=B_phi(g) and forall u in I(g) not B_phi(u) is Delta_r^H.
For its positive presentation use the positive presentation of B_phi
and the positive presentation of its complement inside the bounded
universal quantifier; collect witnesses using HC Collection. For its
negative presentation use their negative presentations. Substitution
of the Delta_1 initial-segment map preserves both. Nonemptiness and
well-ordering give exactly one selected g_phi.

This works at r=1, which is k=2; no level-0 forcing-preservation theorem
is required. An unbounded quantifier over all earlier HC objects would
not justify this count, which is why the initial-segment SET is essential.
The numerical graph
`exists g (Good_phi(g) and g(n)=m)` is Sigma_r^H, since r>=1, and hence
Sigma^1_k in L. It defines a total function there. The forced bound uses
check(g_phi), not a claim that this ground definition has the same
meaning in the extension. No absoluteness of the selected definition
is assumed.

As a consistency check, k=2 also follows directly from Shoenfield
absoluteness: the truth of phi(n,m) is unchanged, and forced totality
ensures that the same graph is total in L. The k=1 version can similarly
be handled by analytic absoluteness, independently of this HC proof.
See [Miller, Descriptive Set Theory and Forcing, Theorem
20.2](https://people.math.wisc.edu/~awmille1/res/dstfor.pdf) for the
absoluteness input. The promoted proposition retains the audited k>=2
statement of Section 13.3.

### 16.5 Strict inequality and description size

Let h_phi(n)=g_phi(n)+1. Its graph is still Sigma^1_k in L, since adding
the successor and its witness uses only number quantifiers. Inserting
bin(n) once in this fixed graph gives a unique name in L of size at
most C_phi+6 log_2(n+2). Therefore, in every generic extension, eventually

```
f_phi(n) <= g_phi(n) < h_phi(n)
         <= N_k^L(C_phi+6 log_2(n+2)).
```

The inequality is strict because we name g_phi(n)+1, not just g_phi(n).
The constant depends on the fixed formula and chosen fixed level, not
on n or the generic. Integer rounding is absorbed as in the main theorem.
No size-preserving conversion of arbitrary input formulas is needed:
phi and the compiled graph of h_phi are fixed throughout this proposition.

### 16.6 Scope and disposition

| Step | Audit verdict | Required qualification |
|---|---|---|
| R_plus / R_minus equivalence | Correct | Both totality and uniqueness are forced by 1_J |
| Projective complexity | Sigma^1_k / Pi^1_k | Liberal number-quantifier closure, one fixed phi |
| Top-forced bound predicate | Delta_(k-1)^H | Use both HC presentations and the draft's valid-name forcing lemma |
| Nonemptiness | Correct | Maximum principle, bounding, ccc, and countable diagonalization |
| Least bound and its graph | Correct, including k=2 | Good Delta_1 initial-segment map, with no unbounded leastness test |
| Parameter removal | Correct under the stated hypothesis | No chosen name, condition, or generic remains in the defining formula |
| Strict same-level naming bound | Correct | Name g_phi(n)+1 and insert n once |

The result covers a fixed family whose every input is guaranteed a
unique value. It gives no uniform control of C_phi as phi varies with
the naming budget. In particular, it does not provide a same-level
total evaluator for all descriptions, which Section 13.4 rules out.
Its positive use of totality is compatible with the Berry obstruction
for the full record function. The unrestricted same-level comparison
remains open.

The clean proof and DEVLOG were updated for PR #50. The old independent
review report is unchanged and continues to identify its original
reviewed revision. This additional proposition remains a paper result
based on the draft's forcing lemmas, without formal verification or an
additional independent review.

## 17. Partial positive families: a diagonal obstruction already in L

Review update: the independent agent's report and disposition are
recorded in Section 19. The argument below retains its original audit.

2026-11-28. Follow-up to the fixed-total-family audit. The proposed next
test was to drop totality while retaining at most one output per input.
**Result [paper]: for every fixed k>=2 there is a parameter-free
Sigma^1_k partial function in L whose defined values are not eventually
bounded by any parameter-free Sigma^1_k total function in L.** Thus the
total-bound conclusion of Section 13.3 cannot extend to all partial
Sigma^1_k families. This does not refute its naming-record conclusion
for partial families, or the unrestricted same-level comparison.

### 17.1 Classical input and the fixed partial graph

Under V=L, lightface Sigma^1_k has uniformization for k>=2: a relation
in that class has a same-class subrelation selecting exactly one output
from every nonempty section. This is the classical input in
[Moschovakis, Descriptive Set Theory, Section 5A, Exercise 5A.4,
attributed there to Addison](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf).
The lightface form matters: the selected graph introduces no real
parameter. The argument below is a standard application of that input
and diagonalization, with no claim of literature novelty.

Fix a universal Sigma^1_k truth relation U_k(e,n,m) for parameter-free
two-number-variable formulas. The code e retains the original syntax;
normalizing bound-variable names does not identify distinct formulas
obtained by adding tautological conjuncts. Invalid codes may have empty
sections. Universality here has no size-preservation requirement.

In L put R(e,m):=U_k(e,e,m). Uniformize R by a parameter-free Sigma^1_k
relation V(e,m), and define

```
P_k(e,x) := exists m (V(e,m) and x=m+1).
```

This is one fixed Sigma^1_k formula. In L it is functional on its domain
D={e:exists m U_k(e,e,m)}. P_k(e) denotes its unique value there. It is
undefined on codes of identically false formulas and defined on codes
of constant total functions. Padding provides infinitely many of each,
so the graph is genuinely partial and its domain is infinite.

Uniformization does not test whether R has a unique output, nor whether
the formula with code e is a total function. On a singleton section it
necessarily selects that one value; that is all the diagonal proof uses.
Explicitly, the defining uniformization conditions are

```
V(e,m) implies U_k(e,e,m);
exists m V(e,m) iff exists m U_k(e,e,m);
forall m,m' ((V(e,m) and V(e,m')) implies m=m').
```

They give the domain equality and singleton preservation used above.
This expands the standard meaning of uniformization, as requested in
the independent review, without adding a hypothesis.

### 17.2 Why every same-level total bound fails infinitely often

Let g:omega->omega have any fixed parameter-free Sigma^1_k graph in L.
Take infinitely many distinct syntax codes e_i for that same graph, by
successively conjoining the arithmetic tautology 0=0. Each padded formula
is still eligible Sigma^1_k and defines g on every input. Distinct codes
form an unbounded subset of omega. Hence, for every i,

```
U_k(e_i,e_i,m) iff m=g(e_i),
P_k(e_i) = g(e_i)+1.
```

Thus for every cutoff b there is a defined input e>=b with P_k(e)>g(e).
This rules out eventual domination on the defined inputs, not merely a
bound at one diagonal input. No self-referential sentence or recursion
theorem is needed: every padded code is a code for the same total graph,
which can be evaluated at that code as an ordinary numerical input.

Finite numerical constants in g's definition are included in its syntax
and do not evade the proof. A total Pi^1_k graph can be converted into
a Sigma^1_k graph by total functionality and number quantifiers, so it
cannot supply a bound either. Arbitrary real parameters are excluded.

### 17.3 HC reconstruction of the selection complexity

The uniformization step can also be reconstructed with the draft's
existing HC tools. Put H=HC^L and r=k-1>=1. Translate U_k(e,e,m) as
`exists w C(e,m,w)` over H, with C in Pi_(r-1); at r=1 its matrix is
bounded. Encode (m,w) by z and let A(e,z) include m in omega. Select
the <_L-least z satisfying A.

For r>=2 the test

```
A(e,z) and forall z' in I(z) not A(e,z')
```

combines Pi_(r-1) and Sigma_(r-1) tests and is Delta_r. For r=1 the
bounded matrix and the Delta_1 initial-segment map give a Delta_1 test.
Projection to the selected m is Sigma_r over H, hence Sigma^1_k in L.
Existence is required only for nonempty sections. There is no total
fallback or test of emptiness inside the positive selection formula.

This uses the parameter-free correspondence in [Kanovei-Lyubetsky,
Mathematics 11 (2023), Section 17, equation
(1)](https://www.mdpi.com/2227-7390/11/11/2517) and the good-initial-segment
property recalled in the proof of [Kanovei-Lyubetsky,
arXiv:1702.03566, Theorem 22.1](https://arxiv.org/pdf/1702.03566).
The real/set witnesses are actual elements of HC^L; no arbitrary coded
well-foundedness assertion is assumed bounded.

### 17.4 Transport to Jensen extensions and the exact obstruction

For k>=3, relativize the fixed graph P_k to L using the level-preserving
guard construction of the source note's Theorem 1.3, audited in Section 8.
The resulting parameter-free Sigma^1_k formula has the same numerical
graph as P_k^L in every Jensen extension. For k=2 the original graph
already has this property by Shoenfield absoluteness. Thus, in either
case, there is a fixed formula that the top forces to have at most one
value at each input, with an infinite partial domain, and for which no
same-level definable total ground-model function eventually bounds the
defined values. The infinitely many diagonal witnesses are ground-model
natural numbers and persist in every extension.

Ordinary ground-model bounds do exist. Completing P_k by 0 off its
domain gives the total graph

```
Q_k(e,x) := P_k(e,x)
           or (x=0 and not exists y P_k(e,y)).
```

It is Delta^1_(k+1), total in L, and bounds P_k pointwise on its domain.
The counterexample concerns logical definability of a total bound, not
the existence of a constructible bound or failure of omega^omega-bounding.
In this sense the extra level for a total bound can really be necessary.

### 17.5 Why this does not separate naming records

The same example actually has a short same-level naming bound on every
defined input. The fixed partial graph
`exists y (P_k(e,y) and x=y+1)` is Sigma^1_k and uniquely names P_k(e)+1
whenever e is in D. Inserting bin(e) once gives, for a fixed constant C,

```
P_k(e) < N_k^L(C+6 log_2(e+2))     for every e in D.
```

For the transported graph the values in Jensen extensions are identical.
Thus a same-level naming-record bound can hold even when no same-level
definable total bounding function exists. The diagonal obstruction
closes the proposed extension of the TOTAL-BOUND conclusion. It leaves
open the partial-family naming inequality and the full record comparison.

The result is an originating-agent paper argument with classical
uniformization input, not a new independent review. The next polarity
check is whether partial Pi^1_k graphs behave differently: their
eventual-upper-bound test is positive Sigma^1_k rather than Pi^1_k.

## 18. Partial negative families do admit same-level total bounds

Review update: Section 19 records the independent audit of these new
steps, conditional on the identified forcing-preservation dependency.

2026-11-28. The polarity check after Section 17 is positive. **Proposition
[paper]: let k>=2 and let psi(n,m) be one fixed parameter-free Pi^1_k
formula. Assume 1_J forces that for each n there is at most one m with
psi(n,m). No totality is required. Then there is a parameter-free
Sigma^1_k-definable total g in L such that the top forces, for all
sufficiently large n, every defined psi-value at n is <=g(n).** Naming
g(n)+1 gives the same-level logarithmic-budget strict naming bound on
those defined values. This is an originating-agent audit, not an
additional independent review.

### 18.1 Positive bound predicate without totality

For a ground function g:omega->omega define in the extension

```
R_psi(g) := exists b forall n>=b forall m
                              (not psi(n,m) or m<=g(n)).
```

Since psi is Pi^1_k, R_psi is Sigma^1_k in the liberal classes. It is
vacuously satisfied at inputs with no value. There is no requirement
to recognize or decide that domain separately. The test bounds every
output, so at-most-one is used for nonemptiness, not for its complexity.

With r=k-1>=1, the extension-first HC translation and the draft's forcing
lemma make

```
B_psi(g) := Func(g) and [1_J forces R_psi(check g)]
```

a parameter-free Sigma_r^H predicate. No Pi_r presentation is asserted
or needed. As in Section 16, the names are valid, the check-name map is
Delta_1, and the function-domain guard is absorbed even when r=1.

### 18.2 Nonemptiness does not charge the completion's complexity

In every generic extension complete the partial graph of psi by 0 at
inputs with no output. This is a total function in that universe by
Separation and Replacement. Its definition may be more complex than
Pi^1_k or Sigma^1_k; no low-complexity completion is assumed. The top
forces existence of this function, so the maximum principle gives a
name. Bounding plus ccc and countable diagonalization give a ground
function bounding it eventually, forced by the top. Such a function
satisfies B_psi, which is therefore nonempty.

The completed name is used only in this existence proof. The low-level
definition of B_psi uses R_psi directly and contains no completion or
chosen-name parameter. This distinction prevents the completion's
logical complexity from entering the count.

### 18.3 Selection from a positive predicate: choose the certificate pair

The two-sided selection used in Section 16 is unavailable because B_psi
is only known Sigma_r. Instead write B_psi(g) as
`exists w C(g,w)`, with C Pi_(r-1), bounded for r=1. This normal form is
over HC^L, using its Collection. The function guard can be incorporated
in that normal form. Choose the <_L-least ordered pair z=(g,w)
satisfying C, using the canonical good initial-segment map.

For r>=2, its certificate test is Pi_(r-1), and bounded exclusion of
earlier successful pairs is Sigma_(r-1), so their conjunction is
Delta_r. At r=1 the bounded matrix and the Delta_1 initial-segment map
give Delta_1. This is the same witness-pair selection already used in
Section 13.2, now in the positive direction.

Projecting the selected pair to the numerical values of its first
component gives a Sigma_r^H total function graph. The HC/projective
correspondence therefore gives a parameter-free Sigma^1_k definition
in L. Selecting the least g directly from B_psi, without its witness,
would not justify this level count; the certificate pair is essential.
All components are uniquely selected ground objects, so no real or
condition parameter remains.

As a second check, translate nonempty B_psi to a lightface Sigma^1_k
set in L. The Delta^1_k basis clause of Moschovakis 5A.4 supplies a
same-level definable member, giving the same bound without a higher
selection level.

More explicitly, use a fixed recursive pairing of numbers and let a
binary real b code the graph of g by b(pair(n,m))=1 iff g(n)=m. Restrict
the candidate-code set to valid total function graphs. Coding and
decoding are Delta_1 over HC, so this gives a nonempty lightface
Sigma^1_k set of codes in L. The basis theorem supplies a Delta^1_k code
b; substituting its parameter-free bit definition gives a Delta^1_k
numerical graph of g. No arbitrary real code is retained as a parameter.
This is the coding detail requested in the independent review.

### 18.4 Naming bound, checks, and limits

Let g_psi be that function. The top forces that eventually every defined
psi-value m at n satisfies m<=g_psi(n). The successor graph of g_psi
is Sigma^1_k in L; insert bin(n) once. For a constant C_psi independent
of the generic, eventually

```
psi(n,m) implies m < N_k^L(C_psi+6 log_2(n+2)).
```

The cutoff may depend on the generic, and there need not be any value
at a particular n. At k=2 this is compatible with exact numerical
absoluteness; the selection proof also explicitly covers r=1.

Forced at-most-one can be replaced by forced finiteness of every output
section in the nonemptiness proof, by using the maximum with default 0.
The promoted clean statement retains the simpler partial-function case.

This result also explains the role of totality in Section 13.3. For a
Sigma^1_k graph phi known total and functional, the dual formula

```
psi(n,m) := forall v (not phi(n,v) or v=m)
```

is Pi^1_k and equivalent to phi in every generic extension. If phi has
no output at an input, this dual instead holds for EVERY m. Thus one
cannot apply the partial Pi^1_k result to a partial Sigma^1_k graph by
this trick: its forced partial-function hypothesis fails. With totality
present, it gives an alternative proof of the earlier proposition.

### 18.5 What has and has not been settled

The boundary is not a claim that all partial families fail. Fixed
partial negative families have the positive bound result above; fixed
partial positive families have the counterexample of Section 17 to
same-level definable total bounds. Neither supplies a same-level total
evaluator for all naming descriptions. The successor naming argument
for Section 17's own counterexample shows explicitly that a naming-record
bound can survive failure of such a total bound.

The full same-level comparison remains open. These refinements concern
fixed families and the method of producing low-complexity total ground
bounds. Their constants are not controlled uniformly over arbitrary
descriptions of bounded node size. The main one-level theorem is
unchanged, and the prior independent report is not being relabelled as
a review of either new refinement.

## 19. Independent review of Sections 17-18

2026-11-28. A separate agent independently audited
the partial-family counterexample and positive bound theorem, reading
the clean statements before the explanatory notes and checking the
primary sources. The reviewed PR #50 head was
`465c154e4ef1d51862fc40d49b091c35ad08ee57`. Its clean-proof blob was
`9c88b9e0684332b90d4c0a276a17feea1041fe9c`; its research-notes blob was
`eb40e062467f8b7491c96082f6629c5cdfcb2db3`.

The report is [Independent review of the partial-family
refinements](reviews/JENSEN-PARTIAL-FAMILIES-INDEPENDENT-REVIEW.md).
It verifies that both local files matched the published revision and
records exact line references to that revision.

**Verdict: correct as paper arguments; no substantive gap or wrong step
identified in the new arguments of Sections 17-18.** For the partial-Pi
result, this is conditional on the draft's forcing-preservation Lemma 3
and its ccc/bounding input. The reviewer checked the new uses of these
dependencies; it did not freshly reconstruct all earlier forcing lemmas.
The earlier review in Section 14 separately concerns the one-level proof.
Neither report is formal verification or human refereeing.

### 19.1 Steps checked and qualifications

| Step | Independent verdict | Qualification retained |
|---|---|---|
| Universal truth for liberal syntax | Correct | Original syntax codes remain inputs; normalization need not preserve size or distinctness |
| Uniformization of U_k(e,e,m) in L | Correct | Moschovakis 5A.4 gives the lightface theorem for k>=2; no arbitrary real parameter is introduced |
| Padding and diagonalization | Correct | Infinitely many distinct original codes give violations beyond every cutoff |
| Completion and transport | Correct | Zero completion is Delta^1_(k+1); at k>=3 use the L-relativized formula in extensions |
| Partial-Pi eventual-bound predicate | Correct | Translate in extension HC first, then use the stated forcing lemma and valid check-names |
| Certificate-pair selection | Correct, including r=1 | Use HC Collection and the good initial-segment SET map, not only the ordering relation |
| Alternate basis selection | Correct | Recursively code valid total function graphs by reals |
| Parameters and strict naming bound | Correct | Selected witnesses and completed names are not free real parameters; insert the input numeral once |
| Full same-level record comparison | Still open | Failure of a same-level definable total bound does not decide it |

In particular, the reviewer confirmed that the positive bound predicate
in Section 18 need not have a negative presentation. Selecting the least
certificate pair avoids assuming that the least candidate alone has
the required low complexity. At r=1, both checks are bounded once the
initial-segment set is supplied, and the Delta_1 map preserves the two
level-1 presentations. The resulting total numerical graph is at the
claimed Sigma^1_k level.

### 19.2 Optional clarifications supplied

The report requested two optional expansions. They were not identified
as failed mathematical steps or new hypotheses:

1. Section 17.1 now explicitly lists the uniformizer's subrelation,
   domain-equality, and functionality conditions. These explain why
   false formula sections stay empty and singleton sections retain
   their value. The clean proof states the same conditions in prose.
2. Section 18.3 now specifies a recursive binary code for candidate
   function graphs in the alternate basis argument. A Delta^1_k basis
   member is a definable code for a valid total function, whose bit
   definition supplies the claimed low-complexity numerical graph.

The mathematical statements and their quantifier counts are unchanged.
The standalone report remains a review of its identified original
revision; it is not relabelled as an audit of the later prose edits.
The direct fixed-total-family audit in Section 16 was not the requested
scope of this second review, although Section 18's duality application
was checked.

PR #50 remains a draft. The main one-level comparison and the two
partial-family refinements have now had separate-agent review with the
stated scopes. The unrestricted same-level naming-record comparison
remains open, and no novelty or publication-priority claim follows.

## 20. Starting the partial-Sigma naming comparison

2026-11-28. The direct naming problem was started after
the independent review. The target is a fixed parameter-free Sigma^1_3
formula phi(n,m), forced to have at most one output at each n. For each
fixed Jensen extension, seek C_phi,a such that eventually

```
phi(n,m) implies m < N_3^L(C_phi,a+6 log_2(n+2)).
```

No total Sigma^1_3-definable ground bound is requested. Section 17 shows
that such a total bound can fail while this naming inequality holds.
The discussion below is originating-agent research. A separate-agent
review is recorded in Section 21; its coding-convention correction is
incorporated below. The full target is not claimed proved.

### 20.1 A sufficient domain condition

**Corollary [paper, using Section 16].** Suppose phi(n,m) is Sigma^1_3,
the top forces functionality, and there is a fixed parameter-free
Pi^1_3 formula d(n) such that

```
1_J forces forall n (d(n) iff exists m phi(n,m)).
```

Then the fixed-family naming inequality holds, with a constant
independent of the generic. In fact it has a Sigma^1_3-definable total
ground bound as well.

**Proof.** The zero-completion graph

```
Phi(n,m) := phi(n,m) or (m=0 and not d(n))
```

is Sigma^1_3, since not d is Sigma^1_3. The two forced hypotheses make
it total and functional in every generic extension. Apply Section 16
to this one fixed formula. Every defined phi-value is its Phi-value,
so both conclusions follow. QED.

The same argument works at every k>=2 with a Pi^1_k domain definition.
The domain already has its Sigma^1_k definition exists m phi(n,m), so
the additional assumption is precisely a same-level definition of its
complement, forced correct by the top. Lower-level domain predicates
are included by the liberal class inclusions.

This is a sufficient condition, not a necessary one for a naming-record
bound: the Section 17 example has the naming bound without a same-level
definable total bound. If the domain equivalence is true only in one
extension, the proof below a condition forcing it retains that condition
as a parameter. No removal of that parameter has been obtained here.

**A concrete witness-localization version.** Write the HC presentation
of phi as exists u C(a,n,m,u), with C Pi_1 over extension HC; a can be
unused in C. Suppose there is a uniformly Delta_1 HC map A(a,n,m) to
HC sets, on the intended generic-real domain, such that in every Jensen
extension

```
phi(n,m) iff exists u in A(a,n,m) C(a,n,m,u).
```

The bounded-existential test on the right is Pi_1 over HC with parameter
a, using HC Collection and the Delta_1 map. Since Gen(a) is Pi_1 and
has exactly one real solution, the formula

```
forall a (not Gen(a) or
          exists u in A(a,n,m) C(a,n,m,u))
```

has a Pi_2 HC presentation and is equivalent to phi. It therefore gives
a Pi^1_3 graph; its number-quantified domain is Pi^1_3 as well. The
partial-Pi theorem, or the domain criterion above, supplies the bound.

This identifies a construction-specific sufficient lemma: uniformly
capture the needed HC witnesses in such low-definition countable sets.
The existence of some capture stage for each witness does not supply
the required Delta_1 map from a,n,m. The stage-certificate lemma in the
draft recognizes proposed stages; it does not establish this uniform
capture assertion for arbitrary Sigma_2 HC witnesses. No general
localization theorem of this kind is claimed here.

### 20.2 The audited example has a complete positive domain

Let D_k be the domain of Section 17's ground-model P_k. It is lightface
Sigma^1_k-complete for subsets of omega in L under computable many-one
reductions. To see this, fix any Sigma^1_k formula A(t). Compute a code
e_t for the two-number-variable formula

```
theta_t(u,m) := A(bin(t)) and m=0,
```

which ignores u. Then U_k(e_t,e_t,m) has an output exactly when A(t)
holds, so t is in A iff e_t is in D_k. The coding and numeral substitution
are effective and the conjunction preserves the liberal class.

In particular D_k cannot also be Pi^1_k in L: if it were, the zero
completion of P_k would itself be Sigma^1_k and total, contradicting
the diagonal result of Section 17. There also cannot be a fixed Pi^1_k
formula that the top forces to define the domain of the transported
counterexample in every Jensen extension. The preceding corollary
would give the same forbidden total ground bound.

This does not show that the naming inequality fails for hard domains.
The same example shows why domain complexity alone cannot decide it.
It rules out the automatic use of a low-level negative domain definition
to solve the general case.

### 20.3 Why adding a positive fallback is insufficient

One might try to avoid testing undefined inputs by adding the always
available output 0. For the ground counterexample this gives

```
R(e,m) := (m=0) or P_k(e,m).
```

This is Sigma^1_k and has a nonempty section of size at most two at
every input. Any same-level definable total bound for all its outputs
would bound P_k, which is impossible. Thus a positive fallback supplies
a total RELATION, not the total functional graph needed by Section 16.
The result for partial Pi^1_k finite sections in Section 18 has the
opposite polarity and does not apply to this relation.

### 20.4 One fixed partial selector contains every naming formula

**Coding convention for Sections 20.4 onward.** Fix the code BEFORE
defining U_3 and S. Normalize bound-variable names, keep the original
syntax, and use a self-delimiting size header followed by one fixed
slot per node. A slot has finitely many label/arity bits and an index
field of width ceil(log_2(s+2)), where s is the formula's actual node
size. Every slot retains that field, with zero padding when unused.
Retain a leading 1 in the binary numerical code. Decoding checks the
shape, labels, indices, padding, and canonical normalization. This is
computably decodable and injective on canonical original syntax, and
for fixed positive constants c,A gives

```
c s log_2(s+2)-A <= log_2(code+2) <= A s log_2(s+2)+A.
```

Use this SAME code in U_3, S, the logarithmic-index hypothesis, and the
quotation arguments. An arbitrary Goedel numbering does not give these
costs. This makes explicit the coding choice identified in the Section
21 review. Earlier qualitative results about P_k require only their
own fixed effective syntax coding, without a size bound.

**Lemma [paper].** There is one fixed parameter-free Sigma^1_3 formula
S(e,m) such that in every single-real Jensen extension W=L[a]:

- S is partial and functional in its numerical input e;
- its domain is exactly the codes e of Sigma^1_3 naming candidates with
  at least one true numerical instance in W;
- if the formula with code e uniquely names m in W, then S(e,m).

This is a selector of nonempty truth sections, not a predicate testing
unique naming. On a section with several values it chooses just one.

**Construction.** Fix universal Sigma^1_3 truth U_3(e,m) for the original
one-free-number-variable syntax. In H_W=HC^W it has a Sigma_2
presentation `exists w C(e,m,w)` with C Pi_1. The singleton predicate
Gen(a), saying a is J-generic over L, has a Pi_1 presentation over H_W.
It has exactly one real solution there. The genericity and uniqueness
inputs are the specific single-real Jensen properties, not properties
of its product extensions; see [Kanovei-Lyubetsky, arXiv:1408.3901v2,
Corollary 7.2](https://arxiv.org/pdf/1408.3901v2) and the original-J
discussion in [arXiv:1702.03566, Section
2](https://arxiv.org/pdf/1702.03566).

In W=L[a], the relative canonical order <_(L[a]) has a good Delta_1
initial-segment map over H_W with parameter a. This is the relative
version of the canonical-order construction used in Sections 17-18.
Indeed HC^W=L_{omega_1^W}[a]: condensation with a real predicate puts
each HC object in a countable relative constructible level. A relative
hierarchy/satisfaction transcript computes a given object's canonical
predecessor set in H_W and gives a Sigma_1 graph for the map. It is a
total single-valued map there, so existence of a different output gives
a Sigma_1 definition of its complement. Hence it is Delta_1 on this
intended domain. The transcript uses actual HC sets, as in Section 11.

For fixed a, select the <_(L[a])-least pair z=(m,w) satisfying C(e,m,w).
Its predicate Sel(a,e,z) is Delta_2 over H_W on the intended a: the
certificate is Pi_1 and bounded exclusion of earlier certificates is
Sigma_1. Nonempty sections have exactly one such pair. Now put

```
S(e,m) := exists a,z (Gen(a) and Sel(a,e,z)
                    and the first component of z is m).
```

Use the Sigma_2 presentation of Sel. The Pi_1 conjunct Gen is absorbed
in that class, and the leading existential HC quantifiers preserve
Sigma_2. Thus S is Sigma_2 over H_W, equivalently Sigma^1_3 in W, with
no free real parameter. The unique generic a and the least pair prove
functionality. Existence and preservation of singleton sections prove
the other assertions. The same fixed construction works in every
single-real J-generic extension, so the top forces these properties.
No forcing relation or constructible total bound is selected here. QED.

This is a relativized classical uniformization construction, not a
claim that an arbitrary Sigma^1_3 relation in an arbitrary universe has
such a selector. The method is the good-order construction in
[Moschovakis, Descriptive Set Theory, Section 5A, especially
5A.4](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf), with
the real parameter eliminated using the Pi^1_2 singleton. The explicit
HC argument above records the extra level check needed for that
elimination. Its separate-agent review is recorded in Section 21.

### 20.5 What the proposed logarithmic bound for this selector would imply

Suppose, for one fixed W=L[a], the Section 20 target were established
for S: there are C_a,b_a with

```
e>=b_a and S(e,m) implies m<N_3^L(C_a+6 log_2(e+2)).
```

Then for some D_a,

```
N_3^W(n) <= N_3^L(D_a n log_2(n+2)+D_a).
```

**Coding audit.** Normalize bound-variable names and encode the original
syntax tree in prefix form. There are finitely many nonvariable node
labels in the specified language. At size <=n there are at most n bound
variables, so an occurrence's normalized binding index costs at most
O(log(n+2)) bits; the tree shape and other labels cost O(n) bits.
The fixed encoding from Section 20.4 gives
`log_2(e+2)<=A n log_2(n+2)+A`. Universality still evaluates the original
syntax at that code and does not depend on its prenex size.

If a size-n formula uniquely names m in W and e>=b_a, S(e,m) and the
proposed bound give the displayed estimate. Codes below b_a represent
only finitely many formulas; their successful values in this fixed W
have a finite maximum. Increase D_a to accommodate a ground numeral
above that maximum. This also explains why a generic-dependent cutoff
does not obstruct the reduction.

This is a CONDITIONAL reduction, not a proved naming upper bound.
It shows that even the fixed-family problem for a suitable S captures
a version of the full record comparison. Ordinary binary coding gives
n log n here; it must not be reported as the desired linear rescaling.

### 20.6 A stronger partial-ground-function target would give linear cost

One possible route would produce a parameter-free Sigma^1_3 partial
function H in L, allowed to depend on the fixed extension through its
choice of finite defining formula, such that eventually in e

```
S^W(e,m) implies H(e) is defined and H(e)>=m.
```

Unlike a total ground bound, this is not excluded by Section 17. If
such an H were found for the selector S, it would imply the full linear
same-level comparison. The following quotation check supplies the cost.

Let e be the syntax code of a size-n formula from Section 20.5, so its
bit length is O(n log(n+2)). In the paper's unit-node variable convention,
e has an ARITHMETIC unique description Q_e(u) of size O(n). Set b=n+2
and existentially bind x_0,...,x_b with

```
x_0=0 and x_i=x_(i-1)+1  (1<=i<=b).
```

There are O(n) nodes of constraints. Write e in base b; it has O(n)
digits because of the bit-length bound. Each digit d<b is represented
by the variable x_d. The base is x_b. A Horner term for these digits
has O(n) nodes, since the previous term occurs only once at each step.
Equating u to that term gives Q_e. Variables are renamed freshly and
canonically; each occurrence has unit node cost under the paper's
convention. This does NOT assert the same cost for the Lean variant
that charges variable indices, noted in SECOND-ORDER-RUNGS Section 2.
With one node per labeled binder and binary conjunctions, the chain,
quantifiers, and Horner term cost at most 7b+4d+O(1) nodes, where d is
the digit count. Counting a binding variable separately changes only
the linear coefficient. No variable-index bit cost is included.

For large e, the fixed ground Sigma^1_3 partial successor graph of H,
conjoined with Q_e and an existential number u, uniquely names a number
above m using O(n)+C_H nodes. The finitely many exceptional codes can
again be covered by increasing a constant. Hence this stronger partial
domination hypothesis would give
`N_3^W(n)<=N_3^L(C_a n+C_a)`.

This is only a sufficient condition. The full naming comparison might
hold without any single partial H selecting bounds uniformly. Nor does
the mere existence of unspecified short ground names in Section 20.5
give this H. That extra uniformity must not be assumed for free.

### 20.7 Where the direct forcing attempt currently fails

For a successful value in W, some p in its generic forces the relevant
positive formula. At HC level 2, that positive forcing predicate is
Sigma_2 on valid parameters. Selecting a least certificate can choose
a possible value from some condition. It does not select the value in
the ACTUAL generic. Selecting a condition for a specified actual m also
uses m as a parameter, whose description cost is exactly what is being
bounded. The first-1 example in Section 13.6 invalidates the proposed
pointwise replacement, although it does not refute any eventual bound.

If p forces a totality or domain-complement premise, the earlier
arguments below p produce a ground bound with p as a real parameter.
Allowing a finite constant C_phi,a does not permit an arbitrary infinite
condition real to be inserted as a parameter into the ground formulas.
Its parameter-free description and its size still have to be supplied.

More globally, for a partial positive graph the direct eventual-upper-
bound test is Pi^1_3, rather than the positive Sigma^1_3 test used in
Section 18. Combining successful output truth with the availability of
a short ground upper name gives a mixed-polarity test. The straightforward
count only places that test at the next level. This diagnoses the loss
in that attempted argument; it does not prove that every other
formulation requires the extra level.

### 20.8 Current disposition

The general fixed-partial-Sigma naming inequality has NOT been proved
or refuted. The concrete progress is a sufficient negative-domain
criterion, identification of the audited example's complete positive
domain, and a reduction concentrating the naming problem in one fixed
partial selector. The criterion has an explicit form using uniform
countable sets of HC witnesses; arbitrary stage capture does not
establish it. The coding audit separates the logarithmic-index target's
conditional n log n consequence from a stronger sufficient
condition for the desired linear comparison.

The universal-selector construction, relative good-map argument, and
quotation calculation are paper arguments with the separate-agent
review in Section 21. They remain exploratory conditional reductions
rather than a new clean comparison theorem. The existing theorems and
earlier independent reports are
unchanged. No statement in this section claims a new full same-level
comparison.

## 21. Independent review of Section 20

2026-11-28. A separate agent independently checked
Section 20, especially the universal partial selector and the n log n
versus linear coding reductions. The reviewed PR #50 head was
`74a1fd57a58f03ede124c6639045646cc1e2f3a3`, with research-notes blob
`0c12c98046e99683288202b6ad1f6ccdf6f95747`. The report verifies that the
local file matched that published revision and identifies its exact
line references.

The report is [Independent review of the direct partial-Sigma naming
route](reviews/JENSEN-SECTION20-INDEPENDENT-REVIEW.md).

**Verdict: the selector and both conditional coding reductions are
correct as paper arguments, with one minor coding-choice presentation
gap to close. No substantive failed mathematical step was identified.**
The new uses of prior fixed-family theorems were checked; those earlier
forcing lemmas were not all reconstructed afresh. No unconditional
same-level comparison follows, and this is agent review rather than
formal verification or human refereeing.

### 21.1 Exact coding qualification and remedy

The reviewed text introduced U_3/S before making explicit the efficient
coding later used in Section 20.5. The inference from node size n to
log(code)=O(n log n) is not valid for an arbitrary Goedel numbering.
Changing the coding after S is fixed would change the very family to
which the logarithmic-index hypothesis applies. That is the precise
qualification in the reviewed argument.

The remedy is now supplied before U_3/S in Section 20.4: canonical
original syntax, self-delimiting size header, finite label/arity fields,
fixed-width index fields at every node, zero padding, and a leading 1.
The same code is used throughout. The reviewer confirmed this convention
gives the required upper bound and, with all slots retained, a matching
Theta(s log(s+2)) bit bound. The lower bound is not needed for Section
20.5; Section 22's new reverse reduction uses it explicitly.

The convention is available when constructing the universal relation,
so this closes a presentation gap rather than adding a set-theoretic
assumption. The statements remain conditional on their missing naming
or partial-function hypotheses. The report continues to identify its
original reviewed revision, not this later clarification.

### 21.2 Findings retained

| Step | Independent verdict | Scope retained |
|---|---|---|
| Domain criterion and HC localization | Correct | Uniform map and forced domain correctness are hypotheses, not consequences of stage capture |
| Complete domain / positive fallback | Correct | The fallback gives a relation, not a total functional graph |
| Relative good initial-segment map | Correct on the intended a | Uses W=L[a] and HC^W=L_{omega_1^W}[a], not totality for arbitrary candidate reals |
| Eliminating the generic-real parameter | Preserves Sigma^1_3 | Gen is Pi_1 HC and the positive selection formula is Sigma_2 HC |
| Raw syntax coding | O(n log n) with the consistent convention | The original syntax is coded; prenex expansion is not counted as free |
| Arithmetic quotation | O(n) in the paper metric | Binder/chain/digit costs are linear; Lean's weighted-index metric differs |
| Finite exceptional codes | Correctly absorbed | Each fixed extension has only finitely many exceptional selector values |
| Linear-comparison implication | Correct conditional reduction | Requires the stronger partial H, which is not constructed |
| Full same-level comparison | Still open | No missing hypothesis was proved by the review |

The report supplies a detailed relative-good-map reconstruction and an
explicit quantifier count eliminating Gen. It also gives the schematic
node estimate 7b+4d+O(1) for quotation under the usual binder convention;
that estimate is now noted in Section 20.6. No failed selector step or
substantive quotation gap was identified.

This review is confined to Section 20 at the recorded revision. The
additional reformulation and literature discussion in Section 22 were
developed separately by the originating agent and have not had this
independent review.

## 22. A selector comparison equivalent to linear rescaling

Review update: Section 24 records the subsequent independent-agent audit
of both equivalence directions and the forcing-density criteria.

2026-11-28. Additional originating-agent work prompted by the question
of what else can be done. This section is outside the Section 21 review.
It replaces the sufficient same-input partial H of Section 20.6 by a
condition allowing a different ground index. **Result [paper]: with the
fixed coding below, the full linear same-level record comparison is
equivalent to polynomial input expansion between two partial selectors.**
This reformulates the open comparison; it does not prove either side.

### 22.1 Fix both selectors and the same code

Use exactly the original-syntax coding fixed before S in Section 20.4,
with both bounds log(code+2)=Theta(s log(s+2)) for actual node size s.
Retaining an index field even at nonvariable nodes supplies the lower
bound as well as the upper one. This extra lower bound is convenient
for the reverse implication; an arbitrary efficient upper bound alone
would not justify it.

Let S^W be the Section 20.4 selector in the fixed Jensen extension
W=L[a]. Define a separate ground selector T in L by lightface Sigma^1_3
uniformization of U_3(e,m) in L, using the same syntax code. Thus T has
a parameter-free Sigma^1_3 partial functional graph in L, is defined
on every nonempty ground truth section, and preserves every singleton
section. Its values are selected without adding 1.

T is NOT the Section 20.4 formula S evaluated in L. That formula includes
Gen and has no generic-real witness in L. The ground selector is instead
the ordinary canonical-order uniformization used in Section 17, applied
to the one-free-output truth relation. Its existence uses the same
classical lightface uniformization input as that section.

### 22.2 Equivalence statement

For this fixed W, compare:

```
(A) exists C>=1 forall n
      N_3^W(n) <= N_3^L(Cn+C).

(B) exists integers d>=1,b forall e>=b forall m
      [S^W(e,m) implies
       exists j<=(e+2)^d (T^L(j) is defined and T^L(j)>m)].
```

**Proposition [paper].** (A) and (B) are equivalent. Constants may
depend on W. An eventual version of (A) is equivalent after increasing
C to absorb its finitely many initial budgets. The strict inequality
in (B) is intentional and is obtained using a successor name.

Unlike Section 20.6, (B) does not require a fixed ground function at the
same input e, or a low-complexity method selecting j. It merely requires
one successful ground selector output somewhere in a polynomially
bounded set of indices. Its existential witness can vary with e and W.

### 22.3 From a linear record bound to polynomial input expansion

Assume (A), and let S^W(e,m) hold for an eligible code e of actual
syntax size s. The arithmetic quotation Q_e from Section 20.6 has O(s)
nodes. Insert it in the fixed Sigma^1_3 successor frame for S. This is
a unique name for m+1 in W of size <=K s+K for a fixed integer K.
This step is necessary even if the original formula with code e had
several true values: S itself is functional.

Apply (A) at that budget. There is a ground Sigma^1_3 unique name for
some q>=m+1 of size <=C' s+C', for a fixed C' depending on C and K.
For sufficiently large s the ground record is positive, so its maximum
is witnessed by an actual successful formula. Let j be its code. Then
T^L(j)=q, and the fixed code gives

```
log_2(j+2) <= A(C's+C') log_2(C's+C'+2)+A
           <= D s log_2(s+2)
```

eventually, for fixed D. Meanwhile
`log_2(e+2)>=c s log_2(s+2)-A`. Choose a fixed sufficiently large
integer d; then j<=(e+2)^d for all sufficiently large eligible codes.
There are only finitely many codes of bounded size, so a numerical
cutoff b absorbs the exceptions. This proves (B).

### 22.4 From polynomial input expansion to a linear record bound

Assume (B). If a size-at-most-n formula uniquely names m in W, its code
e satisfies log_2(e+2)<=A n log_2(n+2)+A and S^W(e,m). For e>=b choose
the promised j. Its bit length is O(d n log(n+2)).

Apply the same arithmetic quotation construction DIRECTLY TO j, with
base n+2. There are O(d n) base digits, O(n) bound variables and chain
constraints, and a Horner term of O(d n) nodes. Hence j has an
arithmetic unique description of size O(d n)+O(1), regardless of which
j was selected or the size of its decoded formula.

Conjoin that quotation with the fixed defining FORMULA of T and bind
the input number once. Since T(j) is defined and unique in L, this is
a Sigma^1_3 unique ground name for T(j)>m, costing <=K_d n+K_T nodes.
There is no free real parameter for T: its fixed formula is expanded.
No algorithm choosing j was assumed or constructed.

The finitely many codes e<b have only finitely many S^W-values. A
ground numeral above their maximum (default 0) can be covered by
increasing a constant. Thus every size-n unique W-name is bounded by the ground
record with a linear budget Cn+C, proving (A).

Both directions use only the reviewed selector and quotation facts,
the consistently fixed coding, and the definitions of the records.
Neither direction assumes a total definable bound or removes an
arbitrary condition parameter by treating it as finite syntax.

### 22.5 A concrete forcing test

For each integer d>=1 define the total ground-model function

```
M_d(e) := max({T^L(j): j<=(e+2)^d and T^L(j) is defined} union {0}).
```

These maxima exist in L. No Sigma^1_3 total graph for M_d is claimed.
The definable-total-bound obstruction therefore does not apply to this
test. Only the individual partial outputs of T are used as short names.
For natural m, existence of a T-value above m in (B) is equivalent to
`m<M_d(e)`.

Put

```
Q := {p in J: exists d>=1,b
        p forces forall e>=b forall m
                    (S(e,m) implies m<check(M_d)(e))}.
```

Then Q is dense in J iff every J-generic extension satisfies (A).
Ordinary forcing proves this: density makes each generic meet a
condition forcing witnesses d,b, while if the top forces existence
of such numerical witnesses, conditions deciding them are dense.
The equivalence of (A) and (B) supplies the interpretation as records.
No homogeneity or generic-independent exponent d is assumed.

The important change of proof obligation is that p need NOT have a
short parameter-free name. It is used to prove coverage by the fixed
ground selector, and is never inserted into a ground naming formula.
One would have to establish density by the construction or another
forcing argument; ccc plus bounding alone does not establish it.

For a counterexample, define the ground sets

```
D_(d,b) := {p in J: exists e>=b,m
              [m>=M_d(e) and p forces S(e,m)]}.
```

If there is a condition p such that every D_(d,b) is dense below p,
then p forces failure of (B) for every d,b. Conversely any generic
extension failing (B) yields such a p by the truth lemma and subsequent
decision of the numerical witnesses. These are ordinary forcing
criteria, not assertions about a low-complexity definition of Q or D.

Thus an actual separation must keep ONE fixed generic and defeat every
polynomial exponent at arbitrarily large inputs. Varying the generic
to force one enormous first-1 value, or one bad finite input, does not
meet this requirement.

### 22.6 Related literature and next use

The distinction between domination of total functions and domination
of partial functions allowing a different bounded input is studied in
[Chong, Hoi, Stephan and Turetsky, Partial functions and domination,
especially Definition 6.1 and Theorem
6.4](https://lmcs.episciences.org/1592/pdf). Their ordinary-computability
results show that such partial-function requirements can be much
stronger than total domination. This is useful guidance for testing a
putative inference from bounding to partial bounds.

Their theorem is NOT being applied to Jensen forcing: the function
classes here are projective in two universes, and the permitted input
expansion is polynomial rather than the paper's linear bound. A higher-
recursion analogue or a new forcing proof is required. The existing
fixed-total-family theorem also has a top-forced totality hypothesis;
it is not a blanket assertion about every function total in just one
generic extension.

The concrete next target is now the density of Q, or a condition making
all the failure sets D_(d,b) dense. This avoids the unnecessary demand
for a same-input partial H while retaining exactly the desired linear
record comparison. The reformulation and its two-direction proof are
paper arguments; Section 24 records their subsequent separate-agent review.
The full comparison remains open.

## 23. Density attempt through finite positive upper traces

2026-11-28. The density test of Section 22 was tried.
**Outcome so far: Q's density is not proved or refuted.** The attempt
gives an equivalent finite-trace criterion and rules out two stronger
requirements that would obstruct a proof. Section 24 records their
subsequent separate-agent review and two supplied clarifications.

### 23.1 An equivalent finite-trace criterion

For a fixed W=L[a], it is enough to find one parameter-free Sigma^1_3
relation R(e,q) in L and integers r>=1,b such that

```
(i)   R_e={q:R(e,q)} is finite, with |R_e|<=(e+2)^r;
(ii)  e>=b and S^W(e,m) implies exists q in R_e with q>=m.
```

The relation is interpreted in L. It need not be functional, have a
total domain, or have a same-level definable maximum. Nor is a low-level
function coding the entire finite fiber required. Constants and the
choice of the finite defining formula may depend on the fixed W.

**Proposition [paper].** This criterion is equivalent to Section 22's
linear record comparison, using its fixed syntax coding.

**Sufficiency.** In L, for each e and k>=1 form the positive relation
asserting that a number-coded tuple has k distinct members of R_e.
It is Sigma^1_3: all tuple checks and quantifiers over its positions are
over numbers. Uniformize it in L at Sigma^1_3, as in Section 17, and
take the maximum of the selected tuple. This yields a fixed partial
Sigma^1_3 function H_R(e,k), defined exactly when |R_e|>=k.

If S^W(e,m), choose k=|R_e|. The upper-cover assumption ensures k>=1.
Any k distinct members exhaust that finite fiber, so H_R(e,k)=max R_e
and is >=m. We do NOT test k=|R_e| inside the formula; it is an
existential choice in the mathematical proof. Thus no negative domain
test or total maximum function has been inserted.

If e codes a size-at-most-n naming formula, then log(e+2)=O(n log(n+2))
and k<=(e+2)^r. Use Cantor pairing
`<e,k>=((e+k)(e+k+1))/2+k`, with its arithmetic decoding relation.
Its value is at most (e+k+1)^2, so its bit length is
O(r log(e+2))=O(r n log(n+2)). An arbitrary recursive pairing would not
justify this estimate. Quote this pair arithmetically in O(r n) nodes
by Section 20.6, then use the fixed ground successor graph of H_R. This names a number
above m in L with a linear budget. The finite exceptional codes are
handled as in Section 22. This proves the record comparison.

**Necessity.** If that comparison holds, Section 22 gives d,b for the
fixed ground selector T. Put

```
R_d(e,q) := exists j<=(e+2)^d T^L(j,q).
```

This is a parameter-free Sigma^1_3 relation in L. Its fiber has at most
(e+2)^d+1 members, hence at most (e+2)^(d+1). The selector comparison
gives a member strictly above each defined S^W-value for large e.
Thus (i)-(ii) hold. QED.

This formulation leaves room for partiality and finite alternative
values. It avoids demanding a total bound or a single ground function
at the same input. The earlier counterexample P_3 itself has such a
one-valued partial trace, so its no-total-bound theorem does not rule
out this criterion.

### 23.2 What verified bounding actually supplies below a condition

Complete S by 0 off its domain in each extension and take a name dot f
for that total function. Given p in J, bounding supplies q<=p and a
ground h with q forcing dot f<=*h. Strengthen to decide a cutoff and
the finitely many earlier values, and enlarge h there. Then q forces
dot f(e)<=h(e) for ALL e.

In L define the possible-value relation

```
R_q(e,m) := exists t<=q (t in J and t forces S(e,m)).
```

On a valid q this is Sigma_2 over HC^L with q as a parameter, by the
draft's forcing lemma and the Sigma_1 condition guard; equivalently it
is Sigma^1_3(q) on the numerical arguments. Every fiber is contained
in {0,...,h(e)}, and hence finite. If a generic contains q and S(e,m)
holds, the truth lemma and directedness give a stronger condition below
q forcing that value. Thus R_q captures every such value.

Two missing properties prevent applying Section 23.1:

- q is an arbitrary ground real parameter; no parameter-free Sigma^1_3
  definition of R_q has been obtained.
- The cardinal bound h(e)+1 is an arbitrary ground function, with no
  polynomial bound in e established by this argument.

Ordinary bounding has therefore supplied a finite conditional trace,
but not the required low-definition trace of controlled width. A
Sacks-style small slalom, even if established for the exact presentation,
would address width but would not by itself remove the real parameter
or provide positive Sigma^1_3 membership. This attempt does not assume
such a stronger property from the verified bounding result.

### 23.3 Universal S has no same-level definable total bound

**Lemma [paper].** In any fixed single-real Jensen extension, no
parameter-free Sigma^1_3-definable total g in L eventually bounds S on
its defined inputs. The same holds for total Pi^1_3 graphs by duality.

**Proof.** Take the audited ground counterexample P_3 from Section 17
and its same-level relativization to L, whose graph is fixed in every
Jensen extension. For each n, effectively code the one-free-output
formula saying that x is P_3^L(n), with n inserted as its binary numeral.
Let the code be h(n). Keep that numeral in the original syntax (or add
the tautology bin(n)=bin(n)), so h is computable and injective.
Consequently h(n) eventually exceeds any fixed numerical cutoff.

Whenever P_3(n) is defined, the coded formula has exactly that one
value in W, so S^W(h(n),P_3(n)). If g eventually bounded S, then
P_3(n)<=g(h(n)) on all sufficiently large defined inputs. But g composed
with the total computable h is a parameter-free Sigma^1_3 total
function in L, contradicting Section 17. QED.

**Corollary [paper].** No parameter-free Pi^1_3 finite-fiber relation
in L can eventually upper-cover S's outputs in even one fixed W.
In particular no Delta^1_3 finite trace can do so, regardless of width.

For a finite-fiber Pi^1_3 relation R, the upper-bound relation
`U(e,t):=forall q (not R(e,q) or q<=t)` is Sigma^1_3. Every section is
nonempty because R_e is finite. Uniformization in L supplies a total
Sigma^1_3 function selecting such a bound. If R upper-covered S, that
function would bound S, contrary to the lemma.

This shows why the desired trace needs one-sided positive information.
If a total low-level function listed the WHOLE finite trace at every
input, its maximum would also be a low-level total function, which is
impossible here. Section 23.1 only asks for a positive membership
relation and uses the unknown finite cardinality existentially in
individual ground names.

### 23.4 Definable conditions cannot be made dense

Another attempted repair is to insist that the q from Section 23.2
have a short projective definition. This cannot hold densely, even if
one allows every parameter-free projective definition with finite
numerical parameters and puts no bound on its length or level.

In L those definitions produce only countably many reals. This
countability holds inside L: second-order arithmetic of L is a SET
structure there, with its full satisfaction relation, so the definable
reals can be collected from the countably many formula codes. The
subset consisting of J-conditions is still countable.

If this set were dense below some p, that cone would have a countable
dense subset. It is atomless, since every perfect-tree condition has
two incompatible finite restrictions. A countable atomless forcing is
equivalent to Cohen forcing; see [Karagila, Forcing lecture notes,
Section 3.1, Definition 3.1 and the following paragraph](https://karagila.org/files/Forcing-2023.pdf).
Cohen forcing, viewed as finite initial segments in omega^omega, adds
an unbounded function: beyond any specified input and finite condition,
extend with a value above a given ground function. The corresponding
sets are dense for every ground function and cutoff. This contradicts
omega^omega-bounding, which is inherited by the cone.

Thus low-definable conditions may be predense (as early canonical
stages are), but they cannot be dense in any cone of J. A positive
proof must allow arbitrary conditions as proof objects and seek short
definitions of the individual upper values or the trace relation.

### 23.5 Why a simple selection or union still loses the needed level

For a valid q, the assertion that R_q has at most (e+2)^r outputs for
every e has a Pi_2 HC presentation: existence of too many distinct
possible values is Sigma_2 HC, collecting their finite positive forcing
certificates. Negate that test and quantify over e in omega.

Selecting a least condition satisfying this Pi_2 assertion gives the
usual Delta_3 HC leastness test, rather than the Delta_2 needed to
obtain a Sigma^1_3 numerical trace by projection. The direct construction
therefore lands at the next projective level; this count is not a proof
that every alternative definition must do so. Existence or density of
such small-width conditions is itself unproved here.

Taking the union over all conditions meeting the width requirement
does not repair this: the existential quantifier over conditions has
the same mixed-polarity cost, and a union of individually finite fibers
may have infinitely many possible values. The fixed first-1 formula
illustrates why values across all generics need not be bounded at one
input. It does not establish that the union restricted to conditions
satisfying this particular all-input width requirement has an infinite
fiber; even existence or density of those conditions is unproved here.
This is a warning about an unsupported union inference, not a constructed
counterexample for that restricted family. Finite traces below conditions
must not be mistaken for one finite trace uniform over all conditions.

### 23.6 Current result of the density attempt

The finite positive upper-trace criterion is equivalent to the desired
record comparison, but no such trace covering universal S has been
constructed. Bounding gives finite traces with condition parameters
and uncontrolled width. Requiring a negative or two-sided low-level
trace, or a dense collection of definable conditions, has now been
ruled out. A successful construction must preserve positive Sigma^1_3
membership and allow arbitrary conditions without inserting them as
parameters into the ground names.

The remaining concrete task is: below each p, find q and a parameter-
free Sigma^1_3 finite relation R of polynomial width that q forces to
upper-cover S eventually; or find a cone where the Section 22 failure
sets are dense for every exponent and cutoff. Neither alternative is
established by this attempt. The new lemmas are paper arguments using
the identified earlier dependencies; Section 24 records their subsequent
separate-agent review. The clean theorem and prior reports are unchanged.

## 24. Independent review of Sections 22-23

2026-11-28. A separate agent audited Section 23;
the follow-up question about Section 22 expanded the same fresh review
to both sections. The reviewed PR #50 head was
`f20a14f64dca941bc21b120a44fade7e8b73fd7b`, with research-notes blob
`8fbe873148b5f6b1065b978f3dd27ec60aac1907`. The report preserves the
line numbers of that revision, before the clarifications below:

[Independent review of the selector and finite-trace reductions](reviews/JENSEN-SECTIONS22-23-INDEPENDENT-REVIEW.md).

**Verdict: Section 22 is correct as a paper reduction, and Section 23's
finite-positive-trace equivalence and both impossibility arguments are
correct under the identified earlier inputs. No substantive failed step
or wrong conclusion was found.** Two small presentation issues were
identified and supplied here. This is agent review, not formal
verification or independent human refereeing.

### 24.1 Steps checked and dependency limits

The review checks both directions of the linear-record/polynomial-selector
equivalence, including the two-sided original-syntax code, successor
names, quotation of arbitrary numerical indices, and finite exceptions.
It also checks the ordinary forcing-density and counterexample-cone
criteria; none assumes homogeneity or a generic-independent exponent.

For the finite-trace criterion, the tuple relation uses one fixed formula
`forall i<k R(e,entry(t,i))`. Liberal Sigma^1_3 closure under number
quantifiers preserves its class when k varies. Uniformization is applied
once to that relation, and the arithmetic maximum map preserves the
selected graph's level. Choosing the actual finite cardinality externally
does not insert a negative exact-cardinality test into a naming formula.
The large selected tuple itself is never quoted in that formula.

The no-total-bound argument correctly transports P_3 and uses a computable
injective syntax map; monotonicity of that map is unnecessary. A Pi^1_3
finite upper relation would supply a total Sigma^1_3 bound through
uniformization in L, giving the stated contradiction. The no-dense-
definable-conditions argument uses countability INSIDE L: satisfaction is
for the set structure of second-order arithmetic, not the proper class
L. A countable dense atomless cone would be Cohen-equivalent and violate
the established bounding property.

The review also checks the conditional possible-value relation and the
Pi_2 HC width-test/Delta_3 leastness upper counts. It does not reprove all
earlier construction lemmas. The selector, HC forcing-preservation lemma,
bounding, level-preserving relativization, and classical lightface
uniformization in L remain explicit dependencies. The Section 23.5 count
is for that attempted construction, not a lower bound for every possible
definition.

### 24.2 Clarifications supplied and remaining status

1. **Minor coding gap, repaired.** Section 23.1 originally referred to a
   fixed numerical pairing without specifying its growth. It now uses
   Cantor pairing and bounds its value by (e+k+1)^2. Arbitrary recursive
   pairings need not preserve the asserted bit cost; this explicit choice
   supplies the missing convention without a new mathematical hypothesis.
2. **Union scope, clarified.** Section 23.5's first-1 example concerns all
   generics/conditions. It is not a demonstrated counterexample for the
   subfamily satisfying the particular all-input width restriction. The
   text now explicitly leaves that restricted union's behavior unproved.
   The general warning that finite fibers need not survive union remains
   valid.

No theorem needs withdrawal. The clean proof and earlier reports remain
unchanged. Density of Q, a counterexample cone, and the full same-level
naming comparison remain open; this review establishes none of them.

## 25. Plan for the same-level comparison

2026-11-28. A plan and an attempt to prove density
from the finite-trace criterion and the actual Jensen construction.
Sections 25-26 are new originating-agent work, outside the Section 24
review. They do not claim density or a separation.

### 25.1 What the question means

At a fixed projective level k, the same-level upper comparison is

```
for each J-generic a over L, exists C>=1, forall n,
    N_k^{L[a]}(n) <= N_k^L(Cn+C).
```

The constant may depend on the fixed extension and on k. An eventual
version is equivalent after absorbing finitely many initial budgets.
The comparison concerns the efficiency of parameter-free descriptions,
not containment of the universes: L is a proper submodel of L[a], with
the same natural numbers. A larger collection of sets can change which
descriptions are true without simply increasing every naming record.

The clean theorem currently gives L one EXTRA projective level and a
logarithmic input budget. It does not answer this question at equal
levels. Levels 1 and 2 have the previously recorded absoluteness
comparisons. The first unresolved case pursued here is k=3; Q, S, T,
and the finite-trace criterion of Sections 22-23 all refer to that case.
A proof at level 3 would not by itself settle every higher level.

For k>=3, the previously audited L-guard translation already gives the
reverse direction, `N_k^L(n)<=N_k^{L[a]}(A_k n+A_k)`. The open upper
comparison would therefore put the two naming records at the same
growth scale under linear changes of description budget. It does not
ask for equal records at exactly the same budget.

### 25.2 Work plan and decision points

| Step | Concrete proof obligation | Current status |
| --- | --- | --- |
| Fix the target | Preserve the quantifiers above and Section 22's exact Q test. | Done; reviewed in Section 24. |
| Fix positive finite candidates | Obtain a canonical parameter-free Sigma^1_3 family with polynomially many outputs, without testing finiteness or choosing a least good condition. | Paper construction in Section 26.1. |
| Audit the Jensen input | Extract the quantitative content of finite cover and distinguish construction-model certificates from global HC truth. | Attempt and failed shortcut recorded in Section 26.3. |
| Prove coverage below every condition | For every p find q<=p and fixed r,b such that q forces the canonical candidates to upper-cover S eventually. | OPEN; exact statement in Section 26.2. |
| Test counterexample proposals | Require one cone defeating all exponents and cutoffs; reject examples already covered by fixed total postprocessing. | Restricted positive lemma in Section 26.4; no counterexample cone. |
| Check a successful argument | Audit coverage, parameters, complexity, size, and use of the exact single-real forcing; obtain a separate review before promoting a theorem. | Pending an actual coverage or separation proof. |
| Extend the scope | Only after k=3, check which ingredients generalize to k>3. | Deferred. |

The next mathematical milestone is coverage, not another change of
notation for the comparison. The candidate construction below makes
that obligation more explicit; it does not discharge it. If construction
control fails, the alternative is Section 22's one-cone failure test,
not a collection of isolated violations in different generics.

## 26. Canonical finite candidates and the construction attempt

2026-11-28. **Outcome: density is still open.** The attempt produces
a canonical positive finite candidate family, a uniform condition-level
reformulation, and a restricted postprocessing result. It identifies
the missing step in a direct stage-certificate argument. These are
paper deductions using the stated earlier dependencies, without a new
independent review or a literature novelty claim.

### 26.1 A canonical family whose width is automatic

Work entirely in L. Use the same one-free-number-variable universal
truth predicate U_3 and the same syntax code as Sections 20-24. Let pi
be Cantor pairing and put

```
A(i,e,u) := U_3(i,pi(e,u)).
```

Every parameter-free Sigma^1_3 relation R(e,u) occurs as A(i,e,u) for
some fixed i: code the one-variable formula that decodes its argument
as a pair and asserts R. Invalid codes may have empty sections.

Form one fixed positive relation

```
E(i,e,k,t) iff k>=1, t codes a tuple of length k,
    its entries are distinct, and forall j<k A(i,e,entry(t,j)).
```

All tuple tests and position quantifiers are over numbers, so E is
Sigma^1_3 in the liberal convention. Uniformize E in L ONCE, with input
the Cantor-coded triple (i,e,k), at the same lightface level. Let
V(i,e,k,z) say that z is the arithmetic maximum of the selected tuple.
Then V is a fixed parameter-free Sigma^1_3 partial functional graph.
For k>=1 it is defined precisely when A(i,e,.) has at least k distinct outputs.
There is no exact-cardinality or emptiness test in its definition.

For each fixed integer r>=1 define

```
C_r(e,z) := exists i<=e exists k
    (1<=k<=(e+2)^r and V(i,e,k,z)).
```

**Lemma [paper].** C_r is a parameter-free Sigma^1_3 relation in L,
with at most (e+1)(e+2)^r <= (e+2)^(r+1) outputs at input e, regardless
of whether the underlying A-sections are finite or infinite.

Indeed there are only that many pairs (i,k), and V has at most one
output for each. No predicate declaring a relation finite or good is
needed. Even an infinite A-section contributes only one output at each
of the finitely many allowed k's.

**Universality for finite upper relations [paper].** Suppose R(e,u) is
any fixed parameter-free Sigma^1_3 relation in L, with finite fibers of
size <=(e+2)^s, s>=1. Fix its index i_R above. For every e>=i_R with
R_e nonempty, choose k=|R_e|. The selected k-tuple exhausts R_e, so

```
C_s(e,max R_e).
```

Consequently any eventual upper cover of S by such an R implies an
eventual upper cover by C_s. Conversely each C_r is already an allowed
finite upper relation, with exponent r+1. Thus the existence condition
in Section 23.1 can be tested using this ONE fixed candidate hierarchy.
The choice of an arbitrary defining formula has been replaced by a
numerical exponent. Coverage remains unproved.

There is a useful consistency check: each C_r contains P_3(e) on all
sufficiently large defined ground inputs. Use the fixed index for
R=P_3 and k=1. Hence C_r cannot have a Pi^1_3 presentation in L: such
a finite-fiber negative relation would admit a total Sigma^1_3 upper
bound by the Section 23.3 uniformization argument, contradicting the
diagonal property of P_3. The candidate family therefore does not
silently supply the forbidden negative or two-sided low-level trace.

### 26.2 The exact remaining condition-level lemma

The concrete target is now

```
(Capture-to-cover)
forall p in J exists q<=p exists integers r>=1,b
    q forces forall e>=b forall m
        [S(e,m) implies exists z (check(C_r)(e,z) and m<=z)].
```

Only the relation interpreted in L is used; its check-name is explicit.
The condition q may be arbitrary. It is not inserted as a parameter
into C_r or a ground naming formula.

This is equivalent to density of Q. In fact the set of conditions q
admitting the displayed r,b is Q itself, allowing different numerical
witnesses and enlarged cutoffs. Here is the uniformity check that is
needed in addition to the pointwise Section 23 statement.

If q forces the C_r cover, apply Section 23.1's fixed tuple selector
to C_r. For each large eligible syntax code e, let k=|(C_r)_e| in L.
When q permits an S-value, this k is nonzero, polynomially bounded in
e, and the selected maximum plus 1 exceeds EVERY S-value possible
below q. The ground successor name quotes (e,k), not the tuple or q.
If e has syntax size s, its length is O_r(s), uniformly in e and the
generic. The two-sided syntax coding bounds its code j by (e+2)^d
for one fixed d and all sufficiently large eligible e. The ground
selector T preserves that name's value. Thus q forces Section 22(B)
with one d and cutoff, so q is in Q. Finitely many small codes are
excluded by that cutoff; no generic-dependent bound for them is used.

Conversely q in Q supplies d,b. The fixed ground relation
`R_d(e,z):=exists j<=(e+2)^d T(j,z)` has width at most (e+2)^(d+1)
and q forces it to upper-cover S eventually. Section 26.1 replaces it
by C_(d+1) after enlarging the cutoff past its fixed formula index.
Hence q admits the displayed capture-to-cover witnesses. QED.

This removes a potential LOW-LEVEL SELECTION problem: one does not
have to define the least finite relation or the least good condition.
It does not remove the substantive coverage problem. The hierarchy
may select small tuples while an actual S-value is much larger.

### 26.3 What the actual construction gives, and a failed shortcut

The source is the single-real forcing of [Kanovei-Lyubetsky,
arXiv:1408.3901v2, Definition 6.1, Lemmas 4.4 and
6.4](https://arxiv.org/pdf/1408.3901v2). Lemma 4.4 covers a new tree by
conditions assigned to a finite splitting front. If its height is h,
the displayed proof gives at most 2^(h-1) covering conditions. Lemma
6.4 supplies sufficiently late stages capturing countable families.
Neither statement bounds the needed h(e) in terms of the numerical
input e. These are the precise construction facts used here.

**Attempt.** Complete S by 0, capture its deciding antichains and their
labels at a stage, and use the new trees to obtain finite sets F_e of
possible values below a suitable q. This recovers Section 23.2. To
reach capture-to-cover one would need a fixed r such that a canonical
selected tuple in Section 26.1 reaches at least every value in F_e,
using i<=e and k<=(e+2)^r, for all large e. No such rank or coverage
estimate has been derived from the front construction.

Even a polynomial bound on |F_e| would not by itself prove this:
V(i,e,k,.) selects from a specified ground positive relation. An
arbitrary F_e supplied with the stage or condition as a real parameter
is not automatically one of those parameter-free relations. Selecting
k values from the global possible-value relation can choose values
below max F_e. A cardinal bound alone does not ensure coverage.

**Another attempted shortcut fails earlier, at global truth.** A
Sigma_1 certificate for the ACTUAL construction stage verifies the
stage's identity and its bounded checks. It does not make that model
Sigma_2-elementary in HC^L. The bounded local-forcing lemma in the
clean proof must not be extended to forcing S merely because S has
a Sigma_2-HC definition. In normal form its witness has a Pi_1-HC
condition; local truth in a smaller model need not verify that global
universal assertion.

For a concrete warning, let M be a countable construction model in L.
As a transitive set it is contained in HC^L, but M itself satisfies
the Sigma_2 formula

```
exists w (w is an ordinal, omega<=w, and no f maps omega onto w).
```

Its internal omega_1 is a witness. HC^L satisfies the negation because
each of its infinite ordinals is countable in L, with a surjection
from omega in HC^L.
Thus replacing HC^L by M as the domain of the unbounded quantifiers
is demonstrably invalid. If instead one proposes an internally
computed HC^M, that is a different structure and requires its own
correctness argument; the bounded local-forcing lemma supplies none.

Reflection in Lemma 6.4 can capture fragments of a global truth/forcing
predicate as EXTRA data. A certificate that M is the canonical stage
does not also certify agreement of such a fragment with global HC
truth. The positive global forcing predicate remains the Sigma_2-HC
one used in Section 23.2, not a bounded local truth test.

This diagnoses a failed extension of the local method, not a gap in
the clean proof: that proof uses its construction models for bounded
forcing and then the separate guarded HC recursion for higher levels.
It does not assert the false elementarity just discussed. The argument
here does not prove that capture-to-cover is impossible.

### 26.4 A restricted positive result: ground partial data and total postprocessing

A natural separation attempt is to take a large ground partial value
and apply a generic-dependent total operation to make it larger. The
following lemma shows why that route, by itself, does not separate the
same-level naming records.

**Lemma [paper].** Let P(e,y) be a fixed parameter-free Sigma^1_3
ground partial FUNCTION in L, and let P^L be its level-preserving
relativization in Jensen extensions. Let F(e,y,m) be one fixed
parameter-free Sigma^1_3 formula such that the top condition forces
it to define exactly one m for EVERY pair (e,y). Put

```
phi(e,m) := exists y (P^L(e,y) and F(e,y,m)).
```

There is a parameter-free Sigma^1_3 partial function H in L, with
the same domain as P, such that in every Jensen extension, eventually
in e, every defined phi(e,m) satisfies m<=H(e). Consequently these
outputs have same-level ground successor names of size
`C_(P,F)+6 log_2(e+2)` eventually. No total bound for P is assumed.

**Proof.** Apply the audited fixed-total-family theorem to F after
Cantor coding its two inputs as z=pi(e,y). It supplies a parameter-free
Sigma^1_3 total ground function g and forces

```
exists b forall z>=b, F's value at z <= check(g)(z).
```

Define in L `H(e)=g(pi(e,P(e)))` on P's domain. Its graph is Sigma^1_3
by existential number quantification of the two fixed positive graphs,
and it is partial functional. Since pi(e,y)>=e, for each generic the
eventual bound applies to ALL y once e>=b. This proves the asserted
domination on the partial domain. The fixed successor graph of H and
one insertion of bin(e) give the naming claim. QED.

More generally, suppose P is a ground Sigma^1_3 finite-fiber relation
with |P_e|<=(e+2)^s. Then

```
R(e,t) := exists y (P(e,y) and g(pi(e,y))=t)
```

is a parameter-free Sigma^1_3 finite relation of the same polynomial
width and upper-covers all outputs of phi eventually in every generic.
If the universal S could be covered by such a factorization, the
finite-trace criterion would apply. No such factorization of S has
been established. The intermediate y here is a NATURAL NUMBER, not
a code concealing an arbitrary infinite stage, condition, or real.

For example, taking the next position of a 1 in a above P_3(e) does
not escape the lemma. The fixed operation is total in every Jensen
extension (its new binary real has infinitely many 1s), and its graph
is Sigma^1_3 by the unique-generic predicate and arithmetic. Similar
fixed total postprocessing of partial ground values cannot supply a
counterexample without additional partiality from extension truth.

### 26.5 Disposition and the next proof obligation

The canonical C_r hierarchy gives polynomial width and positive
parameter-free membership before any appeal to forcing. What is
missing is a Jensen-specific proof of capture-to-cover: below EVERY
p, find q,r,b covering ALL large defined S-inputs at once. Construction
stages and genericity alone have not supplied that estimate. The
failed local-truth substitution must not be used to fill it.

The work plan is to test control of the canonical candidate outputs
against the captured antichain labels, using the actual splitting
construction. A positive proof must bridge this coverage gap; a
negative proof must construct one cone satisfying all the Section 22
failure-density tests. The postprocessing lemma narrows easy proposed
counterexamples but proves neither alternative. Q's density and the
same-level comparison remain open. The clean proof and completed
independent reports are unchanged.
