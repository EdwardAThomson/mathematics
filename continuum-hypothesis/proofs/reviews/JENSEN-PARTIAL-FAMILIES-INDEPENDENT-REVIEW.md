# Independent review of the partial-family refinements

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

2026-11-28. Review by a separate agent. I read the
clean statements before the explanatory audits and did not treat the
originating agent's conclusions as evidence. No other agent was used.

Reviewed PR #50 at `465c154e4ef1d51862fc40d49b091c35ad08ee57`:

- `JENSEN-NAMING-UPPER-BOUND.md`, blob
  `9c88b9e0684332b90d4c0a276a17feea1041fe9c`, lines 305-382.
- `JENSEN-NAMING-RESEARCH-NOTES.md`, blob
  `eb40e062467f8b7491c96082f6629c5cdfcb2db3`, Sections 17-18,
  lines 1684-1957.

Both local files agree exactly with the published UTF-8 contents and
have the stated Git blob hashes. Fresh PR metadata confirmed this head
was open and draft. Line references below refer to this revision.

**Verdict: correct as paper arguments, with no substantive gap identified
in the new steps of Sections 17-18.** The uniformization counterexample
and the certificate-pair selection both survive this review. The
partial-Pi result depends on the draft's forcing-preservation Lemma 3
and its established ccc/bounding input. I checked their new application
here, not a fresh reconstruction of every earlier forcing lemma. This
is an independent agent review, not formal verification or human refereeing.

## 1. Universal truth and lightface uniformization: correct

Clean proof 347-353; notes 1706-1727. For fixed k, the eligible liberal
syntax is effectively recognizable and has an effective prenex
translation in the stated ZFC semantics. Universal Sigma^1_k truth can
therefore use the original formula code e as input. The translation
need not preserve formula size and need not give distinct normal forms
for distinct original codes.

Unrestricted arithmetic depth is harmless to this assertion: uniform
arithmetic satisfaction is Delta^1_1, and its appropriate presentation
can be absorbed into the innermost set block of a fixed positive
projective level. The claim would be wrong if it required uniform
arithmetic truth to be arithmetic, but that is not the claim being used.

The cited primary source is accurate: [Moschovakis, Descriptive Set
Theory, Exercise 5A.4, printed p. 210](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf)
states the lightface uniformization and Delta^1_k-basis results under
the hypothesis that all reals are constructible, for k>=2, and credits
Addison. This applies internally in L. It supplies a parameter-free
uniformizer, not merely a uniformizer with an unspecified real parameter.
Numerical product spaces are included; recursive coding also reduces
this use to the usual real spaces.

In particular the uniformizer V satisfies all three relevant conditions:

```
V(e,m) implies U_k(e,e,m);
exists m V(e,m) iff exists m U_k(e,e,m);
there is at most one m with V(e,m).
```

These ensure that P_k has exactly the stated domain and is functional
there. On a singleton section, its selected value must be that section's
unique member. No predicate recognizing uniquely naming formulas or
total graph formulas is being inserted into V.

## 2. Padding gives an eventual-domination obstruction: correct

Clean proof 355-360; notes 1731-1751. Given any parameter-free
Sigma^1_k graph of a total function g in L, repeated conjunction with
0=0 gives infinitely many distinct syntax codes e_i for the same graph.
This stays in the liberal class. The stipulated normalization only
renames bound variables; it does not quotient away tautological padding.
Even if a truth interpreter simplifies the translated formula, it
continues to accept the different original input codes.

At input e_i, U_k(e_i,e_i,m) consequently has exactly the value g(e_i).
Uniformization preserves that singleton section, so P_k(e_i)=g(e_i)+1.
Every infinite set of distinct natural codes is unbounded. Hence there
are violations beyond every proposed cutoff. This is stronger than
one diagonal violation, and does not need a self-referential formula.

The code e_i plays two legitimate roles: it selects a syntax graph and
is passed to that graph as an ordinary numerical argument. The graph
defines g on every natural input, so the second use requires no
additional assertion about e_i being a specially admissible input.

Codes of false graph formulas have no selected value; constant graph
formulas do have one. Padding each kind shows that both the domain and
its complement are infinite. The counterexample is genuinely partial.
Finite numerical constants in g's syntax cause no exception. The
extension to total Pi^1_k graphs is also valid by the usual total-graph
duality using only number quantifiers.

## 3. Completion, transport, and naming scope: correct

Clean proof 362-381; notes 1783-1822. Zero completion combines the
Sigma^1_k graph P_k with the Pi^1_k statement of absence of an output.
That Boolean combination is Delta^1_(k+1). It is a total ground-model
function, and its value on the domain is exactly P_k(e). Thus the
counterexample concerns the definability level of a total bound, not
absence of constructible bounds or a failure of forcing bounding.

At k=2, numerical instances of the fixed graph are absolute between L
and its Jensen extensions by Shoenfield absoluteness; see [Miller,
Descriptive Set Theory and Forcing, Theorem 20.2, printed p. 87](https://people.math.wisc.edu/~awmille1/res/dstfor.pdf).
All numerical instances therefore agree, giving equality of the partial
graphs, including their domains and functionality.

At k>=3, the cited relativization can be reconstructed structurally in
the liberal classes: guard existential real quantifiers by Constr and
universal real quantifiers by its negation, while stopping at
Sigma^1_2/Pi^1_2 subformulas. Their remaining free real parameters are
constructible by the outer guards, so Shoenfield applies. The guard has
the required polarity and a lower class, so closure preserves the
ambient Sigma^1_k/Pi^1_k level. Number quantifiers commute with this
structural induction. This argument does not depend on Cohen homogeneity
and applies to the Jensen extension as used here.

For k>=3 it is the RELATIVIZED graph formula that is used outside L,
not a claim that the original uniformizer remains a uniformizer there.
The text makes this distinction correctly. The infinitely many violating
inputs and the check-name of g are ground objects, so all the witnesses
persist in every Jensen extension. The formula defining g itself need
not be absolute.

The successor-of-P_k partial graph is Sigma^1_k and has a unique value
at every defined input. Inserting the input numeral once therefore
gives the stated strict naming-record bound on its domain. This does
not require a same-level total completion. The draft explicitly and
correctly separates this naming inequality from eventual domination
by a same-level definable total function.

## 4. The partial-Pi bound predicate and nonemptiness: correct

Clean proof 307-328; notes 1843-1879. The failure of psi(n,m) is
Sigma^1_k. The disjunction with m<=g(n), followed by the displayed number
quantifiers, is therefore still Sigma^1_k in the liberal classes. Empty
sections impose no requirement; their domain is not tested separately.

With r=k-1>=1, the extension-first HC translation gives a Sigma_r
formula. Applying Lemma 3 to that formula with the valid top condition
and canonical check-name produces the asserted Sigma_r^H bound
predicate. The function-domain guard and total Delta_1 check-name map
can be absorbed also when r=1. No typed forcing predicate is being
claimed Delta_1 on invalid input names.

The exact lightface HC/projective shift and its parameter-free form are
stated in [Kanovei-Lyubetsky, Mathematics 11 (2023), Section 17,
equation (1)](https://www.mdpi.com/2227-7390/11/11/2517). The shift is
applied in the extension before forcing preservation, not directly to
ground-model truth in place of extension truth.

For nonemptiness, the top-forced at-most-one hypothesis makes zero
completion a total function in every generic extension. Ambient ZFC
Separation and Replacement suffice to form that function, and ordinary
set forcing supplies a name. Its definition may have higher projective
complexity; that name is used only in the existence proof.

Bounding gives a dense set of conditions with ground eventual bounds.
Ccc supplies a countable maximal antichain p_i of such conditions.
For corresponding bounds g_i, max_(i<=n) g_i(n) eventually dominates
the completed function in a generic meeting p_i. Thus the top forces
an eventual bound and B_psi is nonempty in L. No maximum over all
generic values at one fixed input is asserted. The cutoff can depend
on the generic, as it must be allowed to do.

## 5. Certificate-pair selection, including r=1: correct

Clean proof 330-337; notes 1884-1903 and the parallel reconstruction
1755-1771. Write the positive predicate as exists w C(g,w), where C is
Pi_(r-1), bounded when r=1. HC^L has the Collection needed for this
Levy normal form. Include the function-domain condition and a correct
ordered-pair guard in C's presentation.

Let A(z) be the corresponding test on certificate pairs z=(g,w), and
let I(z) be the strict initial segment of the canonical L well-order.
Then the selected-pair predicate is

```
Sel(z) := A(z) and forall y in I(z) not A(y).
```

The existence of a total Delta_1 map to the HC initial-segment SET is
the necessary property. A merely Delta_1 binary ordering relation would
not justify replacing an unbounded leastness quantifier by a bounded one.
The needed good-map property is explicitly recalled in the proof of
[Kanovei-Lyubetsky, arXiv:1702.03566, Theorem 22.1, printed p. 32](https://arxiv.org/pdf/1702.03566).
Removing the endpoint from its inclusive initial segment is bounded.

For r>=2, A is Pi_(r-1) and the bounded exclusion is Sigma_(r-1), using
Collection for bounded universal closure. Their conjunction has both
Sigma_r and Pi_r presentations. Substituting the total Delta_1 map
preserves them. For r=1 both tests are bounded once I(z) is supplied;
the map's Delta_1 presentations give Sel both Sigma_1 and Pi_1
presentations. Thus the lowest case does not require a level-0 forcing
preservation theorem or hide a second unbounded block.

Nonemptiness and well-ordering give exactly one selected pair. Its first
component is a total function by the incorporated guard. The formula

```
exists z (Sel(z) and the first component of z takes n to m)
```

is Sigma_r^H because r>=1; all projections and evaluation are bounded
on valid objects. It defines a total numerical function graph in L.
The HC/projective translation gives Sigma^1_k. The fixed syntax of psi
can be incorporated into the formula; the particular completed name,
antichain, certificate witness, condition, and generic are not free real
parameters of that graph.

The alternative basis argument at notes 1905-1908 also works. Code
candidate functions by reals using a recursive graph code. The bound
predicate becomes a nonempty lightface Sigma^1_k set in L. The cited
Delta^1_k basis yields a candidate whose numerical graph is Delta^1_k
under that coding, in particular Sigma^1_k. This is a second selection
justification, not an assertion that B_psi itself has a negative
presentation.

## 6. Strict bound, finite-section remark, and duality: correct

Notes 1912-1940. Adding 1 to the selected total bound preserves its
graph class. One input numeral in the fixed graph supplies the stated
size and the strict inequality for every defined value beyond the
generic-dependent cutoff. No uniform control of the constants as psi
varies is proved or used.

The finite-section strengthening is valid as stated: forced finite
sections admit their maximum with default 0, so the same nonemptiness
argument works. It does not cover arbitrary infinite sections.

For total functional phi the displayed Pi^1_k dual defines the same
value. At a missing input of a partial phi that dual instead defines
every natural number. Thus its partial-function hypothesis fails there,
and there is no contradiction between the partial-Pi theorem and the
partial-Sigma counterexample.

## Disposition

| Claim | Verdict | Qualification |
|---|---|---|
| Lightface uniformization at fixed k>=2 in L | Correct | Exact cited classical result; no real parameter added |
| Padded diagonal defeats eventual domination | Correct | Original syntax codes remain distinct and unbounded |
| Zero completion and transport | Correct | At k>=3 transport the relativized formula |
| Positive bound predicate for partial Pi graphs | Correct | Uses the draft's stated forcing-preservation dependency |
| Least certificate-pair count | Correct, including r=1 | Requires the good initial-segment map and HC Collection |
| Alternate basis argument | Correct | Use a recursive coding of candidate function graphs |
| Same-level naming-record comparison | Still open | Failure of a definable total bound does not settle it |

**Wrong steps identified: none. Substantive fixable gaps identified:
none in the reviewed statements read with the notes.** Optional
presentation improvements are to display the uniformizer's domain
equality explicitly and spell out the real coding in the short alternate
basis argument. Those are clarifications, not new hypotheses or repairs
to a failed quantifier count. The reconstructed details above supply them.

No original proof, research-note, DEVLOG, or remote PR files were edited
by this reviewer. Only this standalone report was added.
