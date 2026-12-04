# Independent review of the direct partial-Sigma naming route

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

2026-11-28. Separate-agent review. I checked the
actual claims and primary sources without treating the originating
agent's self-audits as evidence. No further agent was used.

Reviewed PR #50 at `74a1fd57a58f03ede124c6639045646cc1e2f3a3`, open and
draft at inspection. The reviewed research-notes blob is
`0c12c98046e99683288202b6ad1f6ccdf6f95747`, Section 20, lines 2063-2375.
At the start of the audit the local notes had that same Git blob hash
and matched the published UTF-8 content. The unchanged clean proof had
blob `5aa07668f1ddf51832acd5e49c796844e4795799`, also verified remotely.
All line references below refer to the reviewed revision, not later edits.

**Verdict: the universal selector and both conditional coding reductions
are correct as paper arguments under the stated conventions. No
substantive failed mathematical step was identified.** There is one
minor coding-choice presentation gap to close: the efficient syntax
coding used in Section 20.5 must already be the coding used to define
U_3 and S in Section 20.4. An arbitrary Goedel numbering need not have
the asserted bit-length bound. This is a choice of convention available
at construction time, not a new mathematical hypothesis.

The domain corollary uses the earlier fixed-total-family theorem, and
its witness-localization version uses the earlier partial-Pi theorem.
This review checks the new applications, not a fresh reconstruction of
all their underlying forcing lemmas. None of the conditional reductions
proves the open same-level comparison. This is agent review, not formal
verification or human refereeing.

## 1. Domain criterion and HC localization: correct

Lines 2081-2108. If d is Pi^1_3, its negation is Sigma^1_3. Thus the
displayed completion remains Sigma^1_3. Forced correctness of d as the
domain and forced functionality make the completion total and
functional in every generic extension, including at outputs equal to 0.
The existing fixed-total-family theorem therefore applies. The same
argument at k>=2 is valid. If the domain equivalence holds only below
an arbitrary condition, the conditional proof retains that real
condition as a parameter, as the notes acknowledge.

Lines 2116-2145. The HC localization criterion also has the stated level.
In HC, bounded existential quantification of a Pi_1 condition stays
Pi_1 using Collection. Substitution of a total Delta_1 set map preserves
this class on its intended parameters. The intended-domain qualification
matters: no assertion is required for nongeneric candidate reals.

Write Gen(a) as forall s gamma(a,s) and the localized test as forall t
tau(a,n,m,t), with bounded matrices. The guarded universal formula has
the presentation

```
forall a,t exists s (not gamma(a,s) or tau(a,n,m,t)),
```

which is Pi_2 over HC. Nonreal or nongeneric a impose no condition;
the unique generic supplies exactly the relevant instance. This gives
a Pi^1_3 graph, and its number-quantified domain is still Pi^1_3 under
the liberal convention. The stated earlier theorems can be applied.

The text correctly treats the Delta_1 witness-container map as a
sufficient additional assumption. Existence of individual capture
stages does not establish such a uniform low-definition map.

## 2. Complete domain and positive fallback: correct

Lines 2149-2167. For each fixed lightface Sigma^1_k set A, substituting
bin(t) in its formula and adding m=0 effectively produces the proposed
code e_t. That formula ignores its other input, so diagonal evaluation
at e_t does not change its meaning. Uniformization preserves nonempty
sections, hence membership in the domain is exactly A(t). This proves
the stated computable many-one completeness inside L.

If that domain also had a Pi^1_k definition in L, zero completion would
be a total Sigma^1_k graph and would contradict the earlier partial
function's diagonal property. The claimed impossibility of a uniformly
top-forced Pi^1_k domain definition in all Jensen extensions similarly
follows from the new domain corollary and the prior transported
counterexample. It is not a claim about a negative definition that
happens to work in just one extension.

Lines 2176-2188. Adding the output 0 creates a nonempty relation with
at most two outputs, not a functional graph. A bound for that relation
would bound P_k. Thus the attempted completion fails for the exact
reason given, and the opposite-polarity finite-section result cannot
be applied to it.

## 3. Universal selector in the Jensen extension: correct

Lines 2192-2242. The genericity inputs are appropriate to the specified
single-real forcing. [Kanovei-Lyubetsky, arXiv:1408.3901v2, Corollary
7.2](https://arxiv.org/pdf/1408.3901v2) supplies Pi_1-HC / Pi^1_2
genericity; the original-J discussion in [arXiv:1702.03566, Section
2](https://arxiv.org/pdf/1702.03566) explicitly records uniqueness in a
single-real Jensen extension. The product extensions in these papers
do not have the required singleton property, and are correctly excluded.

The uniform HC/projective translation is the one recalled in
[Kanovei-Lyubetsky, Mathematics 11 (2023), Section 17, equation
(1)](https://www.mdpi.com/2227-7390/11/11/2517). Applied in W, it puts
the fixed universal Sigma^1_3 truth formula at Sigma_2 over HC^W and
Gen at Pi_1. Unrestricted arithmetic depth in the original syntax does
not require uniform arithmetic truth to be arithmetic: its Delta^1_1
presentation can be absorbed into the fixed projective quantifier
blocks. No size-preserving prenex conversion is needed.

### The relative good initial-segment map

The relative version of the canonical-order argument is sound here.
In W=L[a], condensation for the real predicate gives
HC^W=L_{omega_1^W}[a]. For clarity, take a countable elementary hull
containing a and the transitive closure of the HC object under study.
Collapse it; the collapse fixes a and that object and gives a countable
relative constructible level. Conversely each countable relative level
is hereditarily countable in W.

The canonical order's initial segments lie in such countable levels.
A relative hierarchy transcript, including the relative predicate and
the countable satisfaction data, checks the predecessor set by bounded
tests after its witnesses are supplied. This gives a Sigma_1 graph
uniformly in a. On the intended a this graph is total and single-valued;
existence of a different output defines its complement by another
Sigma_1 formula. Thus the required Delta_1 map exists on this domain.
It is unnecessary, and generally wrong, to assert totality on all HC
objects for an arbitrary candidate real a with W different from L[a].

The base good-order property is explicitly recalled in the proof of
[Kanovei-Lyubetsky, arXiv:1702.03566, Theorem
22.1](https://arxiv.org/pdf/1702.03566). Relativizing the construction to
a is an argument made here, rather than an assertion that the cited
paper states this exact selector lemma. The classical good-order
uniformization method also appears in [Moschovakis, Descriptive Set
Theory, Section 5A, especially 5A.4](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf).

### The selector count and its domain

For fixed intended a, select the least certificate pair z=(m,w).
Its positive certificate is Pi_1. Excluding earlier successful pairs is
Sigma_1 because the initial segment is an HC SET and Collection gives
bounded universal closure. The conjunction is Delta_2. Shape and
number-output guards can be included without adding a level.

To see explicitly that eliminating a costs no extra level, use

```
Gen(a)             = forall t gamma(a,t),
Sel(a,e,z)         = exists r forall s delta(a,e,z,r,s).
```

The displayed definition of S consequently has the Sigma_2 form
exists a,z,r forall t,s of a bounded matrix (including the projection
to m). It is therefore Sigma^1_3 in W, with no free real parameter.
Uniqueness of a is essential to functionality; for that a, uniqueness
of the least pair gives at most one output. Existence holds exactly
for nonempty U_3 sections. Singleton sections retain their original
value, irrespective of what happens on multivalued sections.

This is a partial selector, not a total interpreter or a test of unique
naming. False formula codes ensure it is genuinely partial. Hence the
construction does not contradict the earlier total-interpreter
obstruction. The same fixed construction works in each original
single-real Jensen extension, justifying the top-forced assertions.

## 4. Raw coding and the n log n reduction: correct with one coding convention

Lines 2268-2282. Once bound names are normalized and the free output
variable is fixed, each variable reference has index at most O(n).
Nonvariable node labels come from the specified finite alphabet. Prefix
tree coding with a size header and O(log(n+2))-bit index fields thus
has O(n log(n+2)) bits. The numerical code e can retain a leading 1,
so its logarithm satisfies the stated upper bound.

The original formulas' syntax and size are being encoded, not a
possibly much larger prenex formula. This distinction is necessary.
The universal interpreter may internally normalize the original code
without changing the input coding estimate.

For large codes the hypothesis about S bounds every uniquely named
value. Codes below the generic-dependent cutoff represent finitely
many formulas, each with at most one successful naming value in this
fixed W. A ground numeral above their finite maximum can be covered
by increasing the rescaling constant. No generic-independent cutoff
or real parameter is silently introduced by this step.

**Small presentation gap / remedy:** fix the efficient coding before
U_3 and S at line 2203, and use exactly that coding at lines 2273-2275
and 2303. If S were defined from an arbitrary pre-existing Goedel
numbering, its code lengths might grow much faster and the n log n
conclusion would not follow. The notes can be read as intending the
compatible choice, but stating it once removes the ambiguity.

A sufficient explicit convention is: a self-delimiting size header,
one fixed node slot per original node, finite label/arity bits and an
index field of width ceil(log_2(n+2)) at EVERY slot, zero-padding unused
fields, with a leading 1. This is computably decodable and injective on
canonical syntax. It gives the required O(n log(n+2)) upper bound; with
all slots retained it also gives a matching Theta bound. The latter
lower bound is not needed for the reviewed reduction. No change to
the selector proof's quantifier complexity is required.

Section 20.5 proves only a conditional n log n comparison. It does not
prove its logarithmic-index premise or a linear rescaling.

## 5. Arithmetic quotation and the conditional linear comparison: correct

Lines 2303-2319. The quotation argument is valid under the actual paper
convention that variable occurrences have unit node cost. Let b=n+2,
and let d be the number of base-b digits of e. From the code-length
bound,

```
d <= A n + O(1).
```

There are b+1 quantified variables. The successor-chain equations fix
x_i=i uniquely; the O(b) constraints and quantifiers cost O(b) nodes.
In the Horner term each digit j is represented by an already bound
variable x_j and the base by x_b. Each step adds only a constant number
of nodes, since its previous term appears once. The term costs O(d).
Equating the output to it therefore gives an arithmetic formula of
O(b+d)=O(n) nodes uniquely naming e.

For example, with the usual convention of one node per labeled binder
and primitive equality, an ordinary count gives at most 7b+4d+O(1)
nodes. Counting a binding variable separately changes only the linear
coefficient. It does not multiply by its index's bit length under the
paper convention. All variables can be renamed freshly before joining
the fixed H frame; canonical renaming does not change node counts.

The distinction from the Lean metric is real: charging variable indices
would invalidate this O(n) estimate for this construction. Section
20.6 correctly disclaims that alternate metric. The large digit and
base values are represented by bound variables with chain constraints,
not smuggled in as free large numeral labels.

Lines 2291-2301 and 2321-2331. If the stipulated ground partial H covers
the selector's defined outputs eventually, its fixed partial successor
graph is Sigma^1_3 in L. Conjoining the arithmetic quotation and
existentially binding the code preserves Sigma^1_3 and yields a unique
ground name above the actual value at O(n)+C_H cost. The finite
exceptional codes can again be covered by a constant. Allowing H's
finite defining formula to depend on the fixed extension is compatible
with C_a; it does not allow a free arbitrary real parameter.

No H has been constructed. Unspecified short names at different inputs
need not assemble into this fixed partial graph. Therefore the text
correctly refrains from upgrading the Section 20.5 hypothesis to the
stronger linear conclusion merely by pointing to arithmetic quotation.

## 6. Forcing-parameter discussion and disposition

Lines 2335-2356 identify valid limitations of the attempted method.
Choosing a positive certificate from some condition selects a possible
value, not necessarily the actual generic's value. Specifying the
actual value as a parameter has its own description cost. Allowing a
finite generic-dependent rescaling constant does not turn an arbitrary
infinite condition real into a short parameter-free ground name.
The negative upper-bound test and the mixed-polarity count explain a
loss in this route; they do not prove that every possible route must
lose a level. The notes preserve that distinction.

| Claim | Verdict | Scope or obligation |
|---|---|---|
| Domain criterion and localized HC witness version | Correct | Uses the identified prior fixed-family theorems and uniform map hypothesis |
| Complete domain and positive fallback example | Correct | Lightface completeness in L; fallback is a relation, not a function |
| Universal partial Sigma^1_3 selector | Correct | Intended unique generic a, W=L[a], relative good map |
| Raw O(n log n) code bound | Correct with coding choice made consistently | Minor presentation gap: choose the code before defining U_3/S |
| Finite-exception handling | Correct | Constants and cutoff may depend on the fixed extension |
| O(n) arithmetic quotation | Correct in the paper metric | Does not hold at that cost in the index-weighted Lean metric |
| Strong partial-H hypothesis implies linear comparison | Correct conditional reduction | Existence of H is unproved and not implied by nonuniform names |
| General partial-family / full same-level comparison | Still open | No unconditional comparison is obtained in Section 20 |

No wrong selector step, failed quantifier count, or substantive quotation
gap was identified. The coding-choice clarification is the concrete
fix requested before treating the cost reduction as unambiguous. A
standalone statement of the relative good-map lemma and an explicit
node count would also improve presentation, but the reconstruction
above supports the stated paper claims.

Only this standalone report was written by the reviewer. No original
proof, research-note, DEVLOG, or remote PR file was edited. The coding
remedy is a recommendation for the subsequent revision; any further
polynomial-reindexing work by the parent is outside this review.
