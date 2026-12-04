# A one level upper bound for Jensen naming

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

2026-11-28. **Status: paper proof with a separate-agent review recorded
in the research notes, Section 14.** This is
the proposed stable result extracted from Sections 10-11 of
`JENSEN-NAMING-RESEARCH-NOTES.md`. It addresses the local open comparison
in PR #46, not a claimed new result in the literature.
The fixed-family results and partial-family boundary below have further
paper audits in the research notes, Sections 16-18. A second separate
agent reviewed the partial-family refinements, as recorded in Section 19;
the first review covered the earlier one-level proof.

## Statement

Let J be the canonical single-real Jensen forcing over L, with the
parameter-free construction of Definition 6.1 of [Kanovei and Lyubetsky,
arXiv:1408.3901v2](https://arxiv.org/pdf/1408.3901v2). This refers to its
single forcing, not the finite-support product used later in that paper.

Use the liberal projective classes and node-count size from
`SECOND-ORDER-RUNGS.md` Section 1. Normalize bound-variable names when
enumerating formulas. Let N_k^W(n) be the largest natural number uniquely
named by an eligible Sigma^1_k formula of size at most n, interpreted in
(omega, P(omega)^W), with default 0. Numerals bin(n) have size at most
6 log_2(n+2).

**Theorem [paper].** For each fixed k >= 1 there is a constant C_k such
that, for every J-generic G over L and its generic real a,

```
N_k^{L[a]}(n) < N_{k+1}^L(C_k + 6 log_2(n+2))    eventually in n.
```

C_k is independent of G. The eventual cutoff may depend on G. Integer
rounding of the symbol budget is absorbed in C_k.

In particular, N_3^{L[a]} is eventually bounded by N_4^L, even when the
latter receives only a logarithmic symbol budget. This rules out a
0#-style jump above every finite naming level of L. It does not establish
a same-level upper comparison with linear rescaling.

## Reading the comparison

L is strictly contained in L[a]; both universes have the same natural
numbers. Their collections of sets of natural numbers differ, so a
formula quantifying over those sets can have different truth values.
The theorem compares the efficiency of descriptions in these universes,
with different logical-complexity allowances.

Fix a complexity level k and a description budget n. First take the
largest number uniquely named in L[a] by a level-k formula using at most
n nodes. The theorem supplies a larger number named in L by a level-(k+1)
formula using at most C_k + 6 log_2(n+2) nodes, once n is sufficiently
large. Thus one extra level of logical complexity in L eventually
outweighs the larger description-length budget in L[a].

More precisely, the proof selects one fixed function h_k in L whose
graph has a level-(k+1) definition. For every generic extension, h_k(n)
eventually exceeds its level-k record at budget n. To describe h_k(n),
use that fixed definition together with the short binary numeral for n.
The function and description constant are independent of the generic;
the point beyond which the comparison holds can depend on it.

The larger number changes with n. There is no single natural number
larger than every number L[a] can name with unrestricted description
length: every natural number has a numeral. The theorem also leaves
open the comparison at equal logical complexity with linear rescaling
of the description budget.

## Construction properties used

Put H = HC^L. At an active construction stage alpha > 0, write
S_alpha = union_{beta<alpha} U_beta and M_alpha = L_{kappa_alpha} for its
canonical transitive construction model. Use alpha consistently for the
active-stage index in Definition 6.1. S_alpha belongs to M_alpha and is
countable there; M_alpha satisfies the stated ZFC' theory, including
existence of its power set of omega.

The stage sequence is Delta_1-definable over H (Proposition 6.2). Every
predense subset of S_alpha belonging to M_alpha remains predense in J
(the single-factor case of Lemma 6.3). These facts also give a Sigma_1^H
certificate for the actual tuple (alpha,S_alpha,M_alpha): supply the
stage prefix and a countable constructible hierarchy with satisfaction
relations, checking the least-model rule against every earlier level.
The complete certificate check is expanded in the research notes,
Section 11.1. Arbitrary countable models containing S_alpha do not qualify.
The supplied finite-assignment sets must be exhaustive: start with the
empty assignment and verify both directions of the recursion adjoining
each possible model element at the next length. These are bounded checks
over the supplied sets, as expanded in the notes, Section 14.2.

J is ccc. Its finite-cover construction also makes it omega^omega-bounding:
capture a sequence of deciding antichains at one stage, and use Lemma 4.4
to cover a new fusion tree by finitely many members of each antichain.
For any stronger tree, its body is covered by finitely many closed sets,
so one contains a nonempty relatively open piece. A finite restriction
to that piece lies below the corresponding covering tree. Thus the
finite family is predense below the fusion tree and forces the value
to be at most the maximum of its finitely many decided values. The capture
step uses Lemma 6.4; ccc is Corollary 6.5.

## Forcing predicates over H

**Lemma 1.** For a full generic G, G_alpha = G intersect S_alpha is
S_alpha-generic over M_alpha.

To check incompatibility preservation, if S,T in S_alpha have no common
extension there, the set of R in S_alpha with
[R] intersect [S] intersect [T] empty is dense. No R can be contained in
the intersection, so restriction to a finite node avoids it. The set
belongs to M_alpha and remains predense in J. It precludes a new common
extension of S,T in J. All dense sets in M_alpha are met by G_alpha;
preserved incompatibility and the usual dense set of common extensions
or incompatible conditions prove directedness. This proves the lemma.

**Lemma 2.** Ordinary forcing for bounded set-theoretic formulas has
Sigma_1^H and Pi_1^H definitions that agree on valid conditions and
hereditarily countable J-names.

Capture p and the names at a construction stage. Local positive forcing
in M_alpha is sound for full forcing: use Lemma 1, equality of name
evaluations, and bounded absoluteness between the transitive models
M_alpha[G_alpha] and L[G]. Conversely, a failure of local forcing gives
a local stronger condition forcing the bounded negation. Its soundness
contradicts full positive forcing. Thus local and full forcing agree.

Existence of an actual stage certificate and a local positive decision
is Sigma_1^H. Satisfaction in a supplied countable set model has a
countable Tarski-relation certificate. A local negative decision below p
gives a Sigma_1 definition of the complement on valid inputs. All fixed
HC names and conditions are captured at some sufficiently large stage.

The local bounded-forcing theorem does not assume that M_alpha has all
power sets. Internally, its countable S_alpha and P(omega) yield P(S_alpha)
and its regular-open Boolean completion. Boolean values of bounded
formulas with its set names and dense deciding conditions are therefore
available. No forcing theorem internal to the full structure H is used.

The valid-domain qualification matters: J membership and eligibility of
HC names need only be Sigma_1^H, not Delta_1^H.

**Lemma 3.** For n >= 1, forcing a Sigma_n or Pi_n formula over HC of
the extension has, respectively, a Sigma_n^H or Pi_n^H definition on
valid parameter names.

Every HC object in the extension has an HC name below any condition
forcing that it is HC: apply Goldstern's name-reduction lemma, Lemma
1.2.2 in [Schlicht's 2016 Bonn lecture notes, pp. 6-7](https://www.math.uni-bonn.de/people/schlicht/2016%20Lecture%20notes%20on%20forcing.pdf),
with J subset of H and ccc. Conversely, HC names evaluate in HC.
This uses the subset hypothesis of Lemma 1.2.2, not the stronger
elementhood hypothesis of Lemma 1.2.3 in that source.

Normalize Levy formulas over HC using Collection. Start with Lemma 2
for their bounded matrices. The maximum principle and name reduction
replace an existential HC quantifier by an existential eligible-name
quantifier. Universal HC quantifiers range over all eligible HC names.
The Sigma_1 eligibility guard is conjoined in the existential clause and
negated in the universal implication. It is absorbed by the corresponding
leading block. Induction on the blocks gives the asserted levels. The
first two cases and the domain qualifications are checked explicitly in
the research notes, Section 11.4.

## Removing the parameter and counting the level

Fix k. Uniform truth for liberal Sigma^1_k syntax is Sigma^1_k: effective
normalization and a Delta^1_1 truth predicate for the varying arithmetic
matrices give the required presentation. The original formula code and
node count are retained; no size-preserving normalization is assumed.
Unique naming combines Sigma^1_k truth with Pi^1_k uniqueness.
Thus the predicate Bad_k(n,t), saying some formula of size at most n
uniquely names a number greater than t, is Delta^1_{k+1}. Its number
quantifiers, including the formula-code quantifier, do not raise that
liberal projective level. Consequently

```
R_k(g) := exists b forall n>=b not Bad_k(n,g(n))
```

is Delta^1_{k+1} and says that g eventually bounds N_k in the universe
where it is evaluated.

Use the standard HC/projective correspondence in the extension first:
R_k has both Sigma_k and Pi_k definitions over its HC. This is the
uniform correspondence recalled in [Kanovei and Lyubetsky, Mathematics
11 (2023), 2517, Section 17, equation (1)](https://www.mdpi.com/2227-7390/11/11/2517).
Lemma 3, applied to both presentations, shows that

```
B_k(g) := [ 1_J forces R_k(check g) ]
```

is Delta_k^H. The top condition and check-name of g are valid parameters;
substitution of the canonical Delta_1 check-name map preserves these levels.

B_k has a solution in L. Indeed, for any name dot f of a function,
ccc plus bounding supplies a countable maximal antichain {p_i} with
p_i forcing dot f <=* g_i for ground-model g_i. Then
g(n) = max_{i<=n} g_i(n) is a single ground-model eventual bound forced
by the top. Apply this to the extension's fixed-level naming function.

Choose the <_L-least solution g_k. The canonical well-order has countable
Delta_1^H-definable initial segments, as recalled in the proof of Theorem
22.1 of [arXiv:1702.03566](https://arxiv.org/pdf/1702.03566). Minimality is
therefore a bounded test and Good_k(g), defining g_k, is Delta_k^H.
The graph of h_k(n)=g_k(n)+1 is Sigma_k^H via

```
exists g (Good_k(g) and x=g(n)+1).
```

Translate back to second-order arithmetic of L. The graph is Sigma^1_{k+1}.
For each n, insert its numeral once using
`exists u (u=bin(n) and Graph_h_k(u,x))`. Its size is at most
C_k + 6 log_2(n+2), and it names h_k(n) in L. In every full generic
extension, eventually N_k(n) <= g_k(n) < h_k(n). This proves the theorem.

## Fixed total families at the same level

**Proposition [paper; audit in research notes, Section 16].** Fix k >= 2
and one parameter-free Sigma^1_k formula phi(n,m), with only the indicated
free number variables. Assume

```
1_J forces forall n exists exactly one m phi(n,m).
```

Let dot f_phi be a name forced to be the function defined by phi. There
is a ground-model total function g_phi whose graph has a parameter-free
Sigma^1_k definition in L, such that

```
1_J forces dot f_phi <=* check(g_phi).
```

Consequently there is a constant C_phi, independent of the generic, with

```
f_phi^{L[a]}(n) < N_k^L(C_phi + 6 log_2(n+2))    eventually in n
```

in every J-generic extension. The cutoff may depend on the generic.

**Proof.** Restrict candidates g to ground-model functions omega -> omega.
In the extension, define

```
R_plus(g)  := exists b forall n>=b exists m<=g(n) phi(n,m);
R_minus(g) := exists b forall n>=b forall m
                             (not phi(n,m) or m<=g(n)).
```

R_plus is Sigma^1_k and R_minus is Pi^1_k in the liberal classes. Forced
totality and uniqueness make both equivalent to f_phi <=* g in every
generic extension: uniqueness gives R_plus => R_minus, and totality gives
R_minus => R_plus. This equivalence need not hold in unrelated universes.

Put r=k-1 >= 1. Translate R_plus and R_minus over HC in the extension
first. They have Sigma_r and Pi_r presentations, respectively. Lemma 3
and the Delta_1 check-name map give Sigma_r^H and Pi_r^H presentations of
the same ground-model predicate

```
B_phi(g) := Func(g) and [1_J forces R_plus(check g)].
```

Here Func(g) is the function-domain guard. Replacing R_plus by R_minus
gives the equivalent Pi_r^H presentation, with the same guard making
B_phi false off that domain. Thus B_phi is Delta_r^H. The fact that the
two tests agree is used semantically; it is not an additional quantified
test inside the defining formula.

B_phi is nonempty. The maximum principle supplies a name for the total
function defined by phi. Apply ccc plus bounding and the countable
antichain diagonal argument from the preceding proof to that name.
The name is used only to prove existence of a bound; it is not a
parameter in the definition of B_phi.

Using the good Delta_1 initial-segment map of <_L, define

```
Good_phi(g) := B_phi(g) and forall u in I(g) not B_phi(u),
where I(g) = {u : u <_L g}.
```

This is Delta_r^H and selects exactly one g_phi. In particular the claim
still holds for r=1: all quantifiers over earlier candidates are bounded
by I(g), and substitution of its Delta_1 map preserves both level-1
presentations. The graph
`exists g (Good_phi(g) and g(n)=m)` is Sigma_r^H, hence Sigma^1_k in L.

The function h_phi(n)=g_phi(n)+1 has a graph at the same projective level.
Insert bin(n) once into this fixed graph formula, giving size at most
C_phi+6 log_2(n+2). It uniquely names h_phi(n) in L. In each extension,
eventually f_phi(n) <= g_phi(n) < h_phi(n) <= N_k^L at that budget. This
proves the claim. The forced inequality uses the check-name of the
ground-model function; it does not assume its defining formula is
absolute to the extension. QED.

This proposition treats one fixed family guaranteed total and functional
by the top condition. Its constant may depend on phi, and no uniform
size bound on these constants across all formulas is asserted. If only
one particular extension sees phi as total and functional, working
below a condition that forces this retains that condition as a parameter
in this argument. Partial or nonfunctional descriptions are not covered.

## Partial families and polarity

**Proposition [paper; audit in research notes, Section 18].** Fix k>=2
and one parameter-free Pi^1_k formula psi(n,m). Assume the top condition
forces at most one output m at each input n. There is a parameter-free
Sigma^1_k-definable total function g_psi in L such that

```
1_J forces exists b forall n>=b forall m
                         (psi(n,m) implies m<=check(g_psi)(n)).
```

Thus, on defined inputs, eventually
`m < N_k^L(C_psi+6 log_2(n+2))`. The constant is independent of the
generic; the cutoff may depend on it. No totality is assumed for psi.

**Proof.** The eventual-bound test in the display is Sigma^1_k, because
negating psi gives Sigma^1_k and the other quantifiers are over numbers.
Put r=k-1. Translate over extension HC first, then use Lemma 3. The
predicate B_psi(g), saying g is a ground function and the top forces
this test for check(g), is Sigma_r^H. It is nonempty: complete the partial
function by 0 in each extension, take a name, and apply bounding plus
ccc and diagonalization. This existence proof does not require a
low-complexity definition of the completion or insert its name into B_psi.

Write B_psi(g) as exists w C(g,w), with C Pi_(r-1), bounded when r=1.
Choose the <_L-least certificate pair (g,w) satisfying C. Excluding earlier
pairs is bounded by the good initial-segment map: the selected-pair
predicate is Delta_r^H, including Delta_1 when r=1. Projecting to g's
numerical values gives a Sigma_r^H graph, hence Sigma^1_k in L. It is
important to select the certificate pair; merely taking the least g
from a Sigma_r predicate would not justify this count. Name its successor
and insert bin(n) once as before. QED.

**Counterexample [paper; audit in research notes, Section 17].** For every
k>=2, in L there is a fixed parameter-free Sigma^1_k partial function P_k
such that for every parameter-free Sigma^1_k-definable total g in L,

```
forall b exists e>=b (e in dom(P_k) and P_k(e)>g(e)).
```

**Proof.** Fix a universal Sigma^1_k relation U_k(e,n,m) for the original
syntax of two-number-variable formulas. In L, uniformize U_k(e,e,m) by a
parameter-free Sigma^1_k relation V(e,m), and let P_k(e) be the selected
value plus 1 whenever that section is nonempty. Uniformization in L is
the classical input: [Moschovakis, Descriptive Set Theory, Section 5A,
Exercise 5A.4, attributed to Addison](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf).
Here V is a subrelation of U_k(e,e,m), has exactly the same domain, and
has at most one value per input. In particular, it selects every
nonempty singleton section's unique value.
An HC reconstruction of this selection is given in notes Section 17.3.

Given g, conjoin arithmetic tautologies to its graph formula to obtain
infinitely many distinct syntax codes e_i for the same graph. At each
such input e_i, the section U_k(e_i,e_i,m) has the unique value g(e_i).
Therefore P_k(e_i)=g(e_i)+1. Distinct codes are unbounded, proving the
displayed failure of eventual domination. Codes for identically false
formulas have no output, so P_k is genuinely partial. QED.

For k=2 its numerical graph is unchanged in Jensen extensions by
Shoenfield absoluteness. For k>=3 use the same-level relativization to L
from Theorem 1.3 of `SECOND-ORDER-RECORDS-ACROSS-UNIVERSES.md`. Hence the
counterexample can be expressed by a fixed Sigma^1_k formula that the
top forces to be partial and functional. It refutes extending the
same-level TOTAL-BOUND conclusion to all partial positive families.
There is still an ordinary total bound in L: complete P_k by 0, giving
a Delta^1_(k+1) graph. The obstruction concerns definability at level k.

This does not refute a same-level naming-record bound. In fact the fixed
Sigma^1_k partial graph for P_k(e)+1, with bin(e) inserted once, gives

```
P_k(e) < N_k^L(C+6 log_2(e+2))    for every defined input e.
```

For a total functional Sigma^1_k graph phi, the formula
`forall v (not phi(n,v) or v=m)` is an equivalent Pi^1_k graph. At an
input where phi is undefined, that dual instead accepts EVERY m. This
explains why the partial Pi^1_k proposition cannot be applied to an
arbitrary partial Sigma^1_k graph by the same conversion.

## Remaining question

The target for a same-level comparison is
`N_k^{L[a]}(n) <= N_k^L(Cn+C)`, not a logarithmic-budget strict bound.
The latter would contradict monotonicity after combining it with the
known linear lower comparison from L. The present proof leaves one
extra level at the uniform unique-naming predicate. It does not prove
that this loss is necessary, nor does it give the formula-wise size
control that could remove it.

The theorem and supporting lemmas are not formalized or independently
refereed by a human. A separate agent found no substantive gap in the
reviewed proof with the expanded notes; its report records the reviewed
revision. The sources support the stated ingredients; the naming
comparisons are the paper arguments presented here. The additional
fixed-family propositions and partial-family counterexample have the
originating agent's audits in notes Sections 16-18. The partial-family
refinements have a separate-agent review in Section 19, conditional on
the stated forcing-preservation Lemma 3; that review did not reconstruct
all earlier forcing lemmas. Both reports identify their reviewed
revisions. The direct fixed-total-family audit remains in Section 16.
