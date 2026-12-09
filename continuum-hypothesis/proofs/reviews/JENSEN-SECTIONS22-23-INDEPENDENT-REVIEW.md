# Independent review of the selector and finite-trace reductions

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

2026-11-28. Separate-agent audit, initially for
Section 23 and then explicitly expanded to all of Section 22. I checked
the arguments independently rather than treating the earlier agents'
verdicts or the originating agent's audits as evidence. No further agent
was used.

Reviewed PR #50 at `f20a14f64dca941bc21b120a44fade7e8b73fd7b`.
The research-notes blob was
`8fbe873148b5f6b1065b978f3dd27ec60aac1907`; the local notes matched the
published UTF-8 content at that revision. All line references below
refer to that revision, before subsequent clarification or disposition.
Section 22 occupies lines 2479-2665 and Section 23 lines 2667-2871.

**Verdict for Section 22: correct as a paper reduction under the stated
selector and coding conventions.** Both directions of the equivalence
and both ordinary forcing criteria hold. They do not establish density
or the comparison itself.

**Verdict for Section 23: the finite-positive-trace equivalence and both
impossibility arguments are correct as paper arguments, conditional on
the earlier identified inputs.** I found no substantive failed step or
wrong conclusion. There are two small presentation qualifications:
choose an efficient numerical pairing explicitly, and distinguish the
general warning about unions from an actual counterexample to the
particular restricted union. Neither requires a new mathematical
hypothesis; exact details appear below.

This is an agent review, not formal verification or human refereeing.
It does not reprove every earlier construction or forcing lemma. In
particular, the selector's existence, HC forcing preservation, bounding,
and level-preserving relativization to L remain stated dependencies.

## 1. Inputs and scope

I read the definitions and proofs in Sections 17, 20, 22 and 23 and the
relevant parts of the clean proof. The new uses require:

- S is a fixed parameter-free Sigma^1_3 formula, partial functional in
  every single-real Jensen extension, with a value on every nonempty
  eligible truth section, preserving singleton sections (Section 20.4).
- The separate ground selector T uniformizes ground universal truth
  in L. It is not S interpreted in L. The latter has no generic-real
  witness there (Section 22.1).
- Canonical original syntax has unit-node variable cost and the fixed
  two-sided bound `log(code+2)=Theta(s log(s+2))`. The quotation method
  applies to arbitrary integers of the resulting bit length, not only
  to valid syntax codes (Sections 20.4 and 20.6).
- In L, parameter-free Sigma^1_3 relations have parameter-free
  Sigma^1_3 uniformizations. The classical lightface assertion is
  [Moschovakis, Descriptive Set Theory, Exercise 5A.4, printed p. 210,
  PDF p. 224](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf),
  attributed there to Addison. I checked the stated lightface result,
  including its hypothesis and same-level conclusion.
- The ground partial function P_3 has the Section 17 diagonal property
  and has a level-3 formula expressing its ground graph in Jensen
  extensions. These are sufficient for Section 23.3; no inference about
  arbitrary extension partial functions is needed.
- For Section 23.2 and the HC count in Section 23.5, the clean proof's
  forcing-preservation Lemma 3 and its valid-condition qualifications
  are used, together with omega^omega-bounding. Section 23.4 also uses
  closure of J under finite tree restrictions.

All projective ground predicates and all total ground functions in the
new statements are interpreted in L. Choosing one finite defining
formula depending on a fixed extension does not introduce a real
parameter into that formula.

## 2. Section 22: linear records versus polynomial selector expansion

### 2.1 Coding and the direction from records: correct

Lines 2489-2509 and 2534-2558. The deliberately retained index field at
every node is important. It makes the number of bits bounded below as
well as above by a constant multiple of `s log(s+2)`, including formulas
with few variable occurrences. The size header and leading 1 preserve
these estimates. Canonical variable normalization leaves finitely many
syntax trees of bounded size and does not erase tautological padding.

To pass from (A) to (B), quote the source code e with O(s) nodes and
apply the fixed successor frame for S. This really is a unique name for
`S(e)+1`, even when the original formula with code e has several values.
The record bound gives a successful unique ground name with size O(s).
T preserves its single value. Its code j has O(s log s) bits, whereas e
has at least a positive constant times s log s bits. A sufficiently
large fixed exponent therefore gives `j <= (e+2)^d`. Finitely many
small eligible codes are absorbed in b.

There is no requirement that S preserve an arbitrary chosen member of
a multivalued section. The proof uses the selected S-value itself. Nor
is a size-preserving prenex conversion required: the original code is
quoted and a fixed universal formula is expanded.

### 2.2 Direction from polynomial expansion: correct

Lines 2560-2586. The promised j has O(d n log(n+2)) bits. In the
unit-node convention, base `n+2` supplies O(d n) digits. Bind O(n)
variables naming consecutive digits and the base, then form a Horner
term. Each earlier prefix occurs once, so the node count is linear.
This quotation works even if the syntax tree decoded from j is very
large; it does not expand that decoded tree.

Conjoining the quotation with the fixed ground graph T yields a unique
ground name. Leading number quantifiers and arithmetic conjuncts do
not raise the liberal Sigma^1_3 level. For e below the fixed cutoff,
partial functionality gives only finitely many exceptional values in
this fixed W; a finite numerical constant covers them. No algorithm
selecting j and no low-complexity total bound is being assumed.

### 2.3 Density and counterexample criteria: correct

Lines 2588-2639. Each M_d is an ordinary total set function in L, since
only finitely many indices j are inspected at any e. No projective
graph bound for M_d is needed. For natural m, `(B)` is exactly eventual
strict domination by one M_d on the defined S-inputs. The default 0
does not create a false witness when `m < M_d(e)`.

Thus Q is dense exactly when the top condition forces existence of
numerical witnesses d,b. In one direction every generic meets the
ground dense set. In the other, below any condition one can strengthen
to decide witnesses for the existential number quantifiers. This is
ordinary set-forcing semantics over L; no homogeneity or uniform
generic-independent d is used.

For the converse test, if every D_(d,b) is dense below p, every generic
containing p meets each one and violates the proposed bound for every
d,b. Conversely, if a generic extension violates (B), the truth lemma
gives p in that generic forcing its negation. Below every q <= p and
for fixed d,b, strengthen to decide natural witnesses e,m to the
failure. Since M_d is a check-name, the numerical inequality is a
ground fact; the stronger condition belongs to D_(d,b). Hence these
sets really are dense below p. A separate generic for each violation
would not prove this cone criterion, as the text correctly explains.

The comparison with partial-domination literature is explicitly
guidance rather than an invocation of an ordinary-computability
theorem for these projective classes. It supplies no missing density
claim.

## 3. Section 23.1: finite-positive-trace equivalence

Lines 2677-2729. **Correct, with a small efficient-pairing clarification.**

For the sufficiency direction, use the one fixed relation

```
E(e,k,t) iff k>=1, t codes a tuple of length k,
               its entries are distinct, and
               forall i<k R(e,entry(t,i)).
```

This is Sigma^1_3 under the liberal closure convention. Uniformization
is applied once, with input (e,k), rather than separately for each k;
it therefore produces one fixed formula for the selected tuple. The
maximum map is arithmetic, so H_R has a partial functional Sigma^1_3
graph in L and is defined exactly when `|R_e| >= k`.

For a successful S-input, the upper-cover assumption makes R_e nonempty.
Choose the actual number `k=|R_e|` externally. Then every tuple of k
distinct members exhausts R_e, so its maximum is at least the relevant
m. This does not add a test of exact cardinality, domain complement,
or total maximality to H_R. It is legitimate to use a different finite
constant k in each individual naming formula: naming records quantify
over all such formulas and require no algorithm constructing them.

The pair of e and k has the asserted bit bound if an ordinary efficient
pairing is chosen. To make lines 2707-2708 precise, one may specify
Cantor pairing

```
<e,k> = ((e+k)(e+k+1))/2 + k.
```

Since `k <= (e+2)^r`, this is bounded by a fixed polynomial in e and
has O(r log(e+2)) bits. Arbitrary recursive pairings need not have this
property. The text's unspecified pairing is an available implementation
choice, not an obstruction to the proof; quoting e and k separately
would also suffice. I recommend specifying it rather than leaving the
coding convention implicit. The potentially enormous tuple code t is
quantified inside the fixed graph; it is never quoted in the short
ground name.

For necessity, R_d is Sigma^1_3 by existential number quantification of
T. Functionality of T bounds the number of distinct output values by
the number of inspected indices, at most `(e+2)^d+1`, which is at most
`(e+2)^(d+1)`. Section 22 supplies a value strictly above S(e), so the
weaker upper-cover requirement follows. The quantifiers and exception
handling agree in the two formulations.

The observation about P_3's own one-valued trace concerns P_3's own
outputs, not a claim that this trace covers universal S. That is the
consistent reading of lines 2727-2729.

## 4. Section 23.2: the conditional trace supplied by bounding

Lines 2733-2764. **Correct conditional on the earlier forcing and
bounding inputs.** Completing S by 0 is an ordinary set-theoretic
existence argument and does not charge its definition to R_q. A
stronger condition can decide an eventual cutoff and the finitely
many preceding function values. Enlarging the ground bound there
gives a pointwise forced bound.

The positive forcing relation for the fixed Sigma_2-HC presentation
of S is Sigma_2 on valid parameters. The extra existential condition
and its Sigma_1 validity guard remain Sigma_2. Thus R_q has the claimed
relative Sigma^1_3(q) presentation. Any value forced below q must lie
below h(e). If q belongs to the actual generic and S(e,m) holds, the
truth lemma gives a forcing condition in that generic; directedness
gives a common stronger condition below q, proving membership in R_q.

The real parameter and uncontrolled fiber width really are missing
from Section 23.1's hypothesis. The text correctly does not identify
bounding with the Sacks property or assume a definable small slalom.

## 5. Section 23.3: no total bound and no negative finite trace

Lines 2768-2801. **Correct.** The injective computable map h retains the
original binary numeral in the code of the transported P_3 graph.
Canonical renaming does not identify distinct numerals. Consequently
the inverse image of every finite set of code numbers is finite, so
h(n) eventually exceeds any fixed numerical cutoff; monotonicity is
not required.

On every defined P_3 input, the coded formula has a singleton truth
section in W. The selector therefore has exactly that ground value
at h(n). A total ground Sigma^1_3 bound g for S would make `g composed
with h` a total ground Sigma^1_3 function eventually bounding P_3 on its
domain. Recursive composition and number quantification preserve the
class. This contradicts Section 17's padded diagonal property. A total
functional Pi^1_3 graph has a Sigma^1_3 presentation by negating all
other outputs, so the dual assertion also follows.

For a ground Pi^1_3 relation R with finite fibers, the relation
`forall q (not R(e,q) or q<=t)` is Sigma^1_3 and has a nonempty section
at every e, including empty fibers. Same-level uniformization in L
selects a total ground bound. An eventual upper cover of S would then
contradict the preceding lemma. This proves the claimed Pi^1_3 and
Delta^1_3 impossibilities without any width assumption. Likewise a
total Sigma^1_3 function listing entire finite fibers would give a
total Sigma^1_3 maximum map, with default 0 for an empty list.

These arguments do not rule out a positive Sigma^1_3 membership
relation: taking a maximum of such finite fibers can raise complexity.
The distinction is exactly what Section 23.1 exploits.

## 6. Section 23.4: no dense set of projectively definable conditions

Lines 2805-2830. **Correct conditional on bounding and atomlessness.**
The countability assertion is internal to L, which is essential. The
two-sorted structure with domains omega and P(omega)^L is a set in L,
and its full satisfaction relation exists in L. Satisfaction here is
for that set structure, not truth for the proper class L. Unique real
definitions, with finite numerical parameters, are indexed by a
countable set of formula/parameter codes in L. Replacement therefore
collects a countable set of resulting reals there. Allowing all finite
projective levels does not alter this countability.

Intersecting with J leaves a countable ground set of conditions. If it
were dense in a cone, its intersection with that cone would be a
countable dense suborder. Finite incompatible restrictions of each
perfect tree show the cone is atomless; density then makes the suborder
atomless as well. Its separative completion is forcing-equivalent to
Cohen forcing. The cited primary notes state this countable-atomless
characterization: [Karagila, Forcing lecture notes, Section 3.1,
Definition 3.1 and its following paragraph](https://karagila.org/files/Forcing-2023.pdf).

In the omega^{<omega} presentation of Cohen forcing, for each ground
g and cutoff b, conditions with some n>=b assigned a value above g(n)
are dense. The generic function is therefore not eventually dominated
by any ground g. This contradicts bounding of the cone, which is
inherited from J and invariant under forcing equivalence. There is no
need to suppose the arbitrary cone condition itself is definable.

The conclusion concerns projective definitions in the indicated
ground structure with finite numerical parameters. It is not a
countability assertion about definitions over the proper class L
using arbitrary ordinal parameters, nor about merely externally
countable sets of ground reals.

## 7. Section 23.5: level count and union warning

Lines 2834-2852. **Correct as an upper complexity count and a warning;
it is not an optimality theorem or a constructed restricted-union
counterexample.**

For fixed exponent r, too many distinct possible values at one e can
be expressed by a finite tuple of distinct numbers and their positive
Sigma_2-HC forcing certificates. Finite tuple checks and quantification
over omega preserve that class; HC Collection supplies simultaneous
finite certificates when a normal form requires them. Thus the width
test has a Pi_2-HC presentation on valid q. Absorbing the Sigma_1
condition-domain guard still gives a Pi_2 test.

For leastness, combine that Pi_2 candidate test with the Sigma_2 test
that no candidate occurs in the canonical predecessor set I(q). The
good Delta_1 set map I preserves these levels. The resulting predicate
has a Delta_3 presentation, and projecting a selected q into its
Sigma_2 possible-value relation gives a Sigma_3-HC, hence Sigma^1_4,
upper bound. This particular construction supplies no Sigma_2-HC
presentation. The text properly disclaims a lower-bound theorem for
all alternative definitions; `lands at the next level` should retain
that methodological reading.

A union over all small-width q combines a Pi_2 width condition with a
Sigma_2 possible-value condition and likewise has the stated mixed-
polarity problem. Also, separate finite-fiber bounds do not imply any
finite bound on their union. The first-1 example shows unbounded
possible values when ranging over all suitable generics/conditions.
It does NOT, by itself, prove that the union restricted to conditions
satisfying this particular all-input width requirement has an infinite
fiber. Existence or density of those conditions has not been proved.
I recommend an explicit sentence keeping this distinction visible.
Read as a general warning, the present passage has no false inference;
read as a demonstrated counterexample for that exact restricted union,
it would have an unsupported step at lines 2848-2850.

## 8. Disposition recommended

Record the two sections as independently checked paper reductions,
conditional on the identified earlier inputs. Specify Cantor pairing
or quote the two inputs separately, and clarify that the restricted
union's actual fiber behavior remains unproved. No theorem needs to
be withdrawn, and no new density claim follows from this audit. The
same-level naming comparison, density of Q, and existence of a
counterexample cone remain open. Keep the clean proof and earlier
review reports unchanged.
