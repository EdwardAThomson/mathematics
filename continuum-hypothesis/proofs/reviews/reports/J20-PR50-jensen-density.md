# Codex report J20: PR #50 follow-up, Jensen density of Q

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J20
- PR: #50   Route to: the thread that owns PR #50
- Note: `large-numbers/JENSEN-NAMING-RESEARCH-NOTES.md` at commit `57fc526e4560d59fd6888cec55d186ba3cf79172` (blob `8d55a5d8dbc9bfe224d1a389d0bfc1bd99f5c729`)
- Brief: `large-numbers/reviews/JENSEN-DENSITY-REFEREE-BRIEF.md`, items 1–6 at the same commit (blob `5259a8bc28fdc1ff997e91cc502c73225114c834`). Queue read on rolling PR #78 at `be8e5dd48fdd0d2643be900039344c4e68986d0f` and claim recorded at `4e60bf8cfbb8294c66603d72726db2be493ac46f`.
- Date: 2026-11-30
- Sources actually read: note §§25–26, with §§22–24, §§20.4–20.6 and §§16–17 for the indicated dependencies. From Kanovei–Lyubetsky, [arXiv:1408.3901v2](https://arxiv.org/abs/1408.3901v2), read §§2–4 through Lemma 4.4, Definition 6.1, Proposition 6.2, Lemmas 6.3–6.4, Corollary 6.5 and the relevant supporting passages of §7 in [a full-text mirror of the version marked v2](https://www.academia.edu/77532130/A_countable_definable_set_containing_no_definable_elements). The direct PDF was unavailable through the reader. Used the source's single-real poset, not the product forcing as the forcing under audit. The earlier forcing-preservation, uniformization and fixed-total-family results are inputs from the pinned note and its stated scopes.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 1a | Quantifiers and density | HOLDS | One exponent and cutoff below a condition suffice; witnesses can vary across generics. |
| 1b | Earlier inputs | HOLDS | The calculation uses the earlier selector, coding, uniformization and forcing results at their stated strengths. |
| 1c | Level scope | HOLDS | The result in view concerns k=3; it supplies no higher-level comparison. |
| 2a | Two-input universality | HOLDS | A fixed Cantor-decoding formula realizes each eligible section. |
| 2b | One tuple selector | HOLDS | Variable tuple length uses number quantifiers, and one lightface uniformization suffices. |
| 2c | Width and positivity | HOLDS | Each pair of indices contributes at most one value, including for an infinite underlying section. |
| 2d | Eventual maximum inclusion | HOLDS | The actual cardinality is an external witness, and any tuple of that size exhausts its fiber. |
| 2e | No negative presentation | HOLDS | A finite negative presentation would give a forbidden total bound on the partial diagonal. |
| 3a | Canonical cover implies q in Q | HOLDS | A single size estimate yields a single exponent for the same q. |
| 3b | Q implies canonical cover | HOLDS | The T-trace has width at most (e+2)^(d+1), and its index costs only a fixed cutoff. |
| 3c | Parameters and exceptions | HOLDS | The quoted data are numbers, and the cutoffs can be fixed in the ground model. |
| 4a | Actual front cover and capture | HOLDS | Lemma 4.4 supplies at most 2^(h−1) labels. Lemma 6.4 supplies stages, with no input-dependent rate. |
| 4b | Stage parameters | HOLDS | A local labelled trace does not automatically give a parameter-free eligible relation. |
| 4c | Global truth | HOLDS | The internal omega-one example separates M from HC of L at Sigma-2. |
| 5a | Total postprocessing | HOLDS | Top-forced totality at every pair gives one ground bound, uniform in y for e beyond the cutoff. |
| 5b | Partial successor names | HOLDS | Composition preserves the partial domain and uses just one quoted numerical input. |
| 5c | Finite-fiber case and next-1 | HOLDS | The image has no more outputs than the original fiber; the next-1 operation is top-forced total. |
| 6 | Focused Jensen coverage attempt | NOT CHECKED | Finite batches seal on a common front; the required eventual rate and a bridge to canonical values remain unproved. |

Counts: 17 HOLDS, 0 FIX, 0 FAILS, 1 NOT CHECKED across 18 assigned rows.

## Item 1: Scope and dependencies (§25 and §§22–24)

**Verdict:** HOLDS (1a–1c)

**Where:** §25.1, “At a fixed projective level k,” and §22.5, “Put” before the definition of Q.

**Finding:** In a fixed extension the comparison constant is selected for that extension and then works for all budgets. Eventual coverage is equivalent after absorbing finitely many small inputs. The selector equivalence yields a numerical exponent and cutoff. If every generic extension has such witnesses, the top forces their existence and conditions deciding both numerals are dense. Conversely, a generic meeting Q obtains witnesses forced by that one condition. There is no swap to one absolute pair of numerals for all generics. A counterexample requires all the failure sets dense below one condition, by the truth lemma and the density of decisions.

The checked arguments use S's partial-functional selection of all nonempty sections, T separately in L, the common two-sided original-syntax code, its arithmetic quotation lemma, and lightface ground uniformization. The capture-to-cover equivalence itself uses these and ordinary forcing. The conditional possible-value relation additionally uses the valid-name Sigma-2 HC forcing lemma. Ccc is used for countability of deciding antichains and in the fixed-total-family bound. Bounding supplies finite conditional traces and is also used in the fixed-total-family argument. These earlier theorems were used at their stated revisions and hypotheses. The checked C hierarchy and equivalence use the k=3 selector, so there is no implication that they settle k>3.

**Consequence:** The target and its quantifiers are suitable for checking a prospective coverage proof at level 3.

**Confidence:** High for the scoped implication and the forcing quantifiers.

## Item 2: Canonical finite candidates (§26.1)

**Verdict:** HOLDS (2a–2e)

**Where:** §26.1, “Every parameter-free Sigma^1_3 relation” through the paragraph beginning “There is a useful consistency check.”

**Finding:** A relation on e,u can be converted to a one-input formula by existentially taking the arithmetically decoded pair. Thus one fixed index i for that formula makes A(i,e,u) agree for all e,u. The single E formula checks an arithmetically coded k-tuple of distinct numbers and the k bounded-number instances of A, with k≥1. Uniformization on coded triples (i,e,k), followed by the arithmetic maximum, yields one parameter-free Sigma^1_3 partial functional graph V. Its domain is the set of triples with at least k distinct outputs, even for infinite A-sections. The interval for i has e+1 points and the interval for k has (e+2)^r. Their product bounds the number of distinct z. The accepting predicate has no negative test for finiteness.

For a fixed positive R with polynomially bounded nonempty fibers, use its one index i_R once e≥i_R and choose k=|R_e| in the proof. Selection of k distinct members then returns the actual maximum. This is not a test for the exact cardinal inside the formula. Apply this also to the one-valued P_3. If C_r were Pi^1_3, then “t bounds the fiber at e” would be Sigma^1_3 by negation and number quantification. Its sections are nonempty for all e. Ground lightface uniformization gives a total upper bound, which eventually bounds P_3 on its domain. This contradicts §17, including for the original qualitative coding used to construct P_3. A positive membership relation with finite fibers does not thereby give a low-level total graph listing or maximizing those fibers.

**Consequence:** The C hierarchy gives a valid universal test family for positive finite upper relations of polynomial width.

**Confidence:** High, given the cited lightface uniformization theorem.

## Item 3: Uniform condition-level characterization (§26.2)

**Verdict:** HOLDS (3a–3c)

**Where:** §26.2, “If q forces the C_r cover” and “Conversely q in Q supplies d,b.”

**Finding:** Suppose q forces the eventual C_r bound. For each eligible e whose fiber is nonempty let k be its actual ground cardinality. Using a fixed tuple selector for C_r and k, the selected maximum z is at least every possible S-value below q. There is a ground successor name for z+1 with just the pair of numbers (e,k) quoted. If the fiber is empty, q forces the absence of an S-value there and no name is needed. A width bound k≤(e+2)^(r+1) and the Cantor formula give log(pair+2)=O_r(log(e+2)). For e of syntax size s this is O_r(s log(s+2)). The base-(s+2) arithmetic quotation costs O_r(s) nodes. The fixed successor frame therefore has size O_r(s) and an original-syntax code j with log(j+2)=O_r(s log(s+2)). The lower bound on log(e+2) in the same code then puts j≤(e+2)^d for one d at all sufficiently large eligible e. T preserves the unique output z+1. The name is independent of the generic below q, so the same q forces the strict comparison. Only finitely many bounded-size formulas need exclusion.

Conversely, a q in Q yields integers d,b and the fixed positive ground relation R_d dispensing only T-outputs at j≤(e+2)^d. Since each such j contributes at most one value, the width is at most (e+2)^d+1≤(e+2)^(d+1). Section 26.1 brings its maxima into C_(d+1) after increasing b above the index i_R. The strict upper inequality implies the weak coverage inequality. The semantics use check(C_r) and check(T)-values, with no reinterpretation of a projective definition in the forcing extension. Neither direction quotes a condition, a stage or an arbitrary real. All exponents and cutoff adjustments can be chosen in L.

**Consequence:** The stated coverage criterion characterizes membership in Q for the same condition, beyond merely comparing separate generic extensions.

**Confidence:** High. Both polynomial conversions use the two-sided coding appropriately.

## Item 4: What the exact construction supplies (§26.3)

**Verdict:** HOLDS (4a–4c)

**Where:** §26.3, “The source is the single-real forcing,” “Even a polynomial bound,” and “Another attempted shortcut.”

**Finding:** Apply the paper's Lemma 4.4 to a single coordinate K of the splitting-system construction and a predense D in the earlier P_λ. A height-h system with h>|s| has a leaf front indexed by 2^(h−1) binary strings, with a D-member containing each leaf tree. U_K(s) is contained in the union of those finitely many members. Lemma 6.4 lets one include countably many named predicates in stage reflection. For completed S, take labelled maximal deciding antichains for the total name (countable by ccc), reflect antichains and their labels along with the needed forcing-stage and predensity relations, and choose the stage beyond their countable union of support indices. One may use restrictions of the predicates as in the source's §7 application, and include stage membership explicitly in the reflected structure. Neither lemma gives a bound on the height at which the required dense test is met as a function of e.

Even with few labels, the relation using the selected stage or tree as a real parameter has no automatic parameter-free description. A tuple selected from a larger positive relation need not meet the largest local value. Nor does identifying the canonical construction model ensure agreement with global HC truth. The transitive countable model M has an internal omega-one and by its calculation no surjection from omega onto it. That same ordinal is infinite and countable in L, with a witnessing map in HC of L. Indeed all its infinite ordinals have such maps. The exhibited existential ordinal and universal function statement separates the two structures at Sigma-2. Internally computed HC of M is a third structure and the witness simply described for M need not belong to it. A reflected fragment with extra predicates as in Lemma 6.4 is not the assertion that the routine bounded-stage certificate alone verifies global predicates.

**Consequence:** Lemma 4.4 supports finite traces relative to a stage. It supplies neither the needed rate nor correctness of a substitution of stage truth for global truth.

**Confidence:** High for the stated source bounds and the transitive-model counterexample.

## Item 5: Restricted postprocessing (§26.4)

**Verdict:** HOLDS (5a–5c)

**Where:** §26.4, “Let P(e,y) be” and “More generally.”

**Finding:** The hypothesis requires that the single fixed graph F gives exactly one output for every numerical pair in every Jensen extension. Cantor decoding is total on omega, so §16 applies in one numerical input and gives a single total same-level ground bound g, top-forced eventual. Since pi(e,y)≥e, a cutoff in a given generic applies to all y beyond that e, even if y itself is very large. Composing the positive partial graph P with the total graph of g preserves its domain and positive class, using existential number quantification. Naming the successor uses only bin(e) in a fixed compiled frame. There is no same-level totalization or total bound for P.

If P instead has polynomially many y in each fiber, the image bound relation has at most that many values, and the same eventual cutoff covers all witnesses. The next-1 operation after y is total on every pair because every perfect tree has a restriction forcing a 1 beyond y. Its fixed graph uses the unique Jensen generic and an arithmetic test, and is eligible at Sigma^1_3. These arguments require a numerical y and do not provide an S-factorization.

**Consequence:** Fixed total postprocessing cannot alone yield a same-level separation in this scheme.

**Confidence:** High for the deductions from the fixed-total-family theorem as stated.

## Item 6: Focused construction-specific capture attempt (§26.5)

**Verdict:** NOT CHECKED (open)

**Where:** §26.5, “The work plan is to test control,” and §26.2, “(Capture-to-cover).”

**Finding:** I tried to seal batches of deciding antichains on one component of the exact stage construction, with the aim of reading all sufficiently large inputs below a fixed new tree. Here is the part the construction supplies. Let A_e be a captured maximal labelled deciding antichain for the completed S-name, with labels matching the actual full-forcing values. In the old stage let D_e consist of refinements of A_e members. Choose the reflection so these sets are dense there and their data are in the construction model. For a finite batch I, the intersection of D_e for e in I is dense and belongs to that model. Lemma 4.4 gives a common finite front of height h_I for U_K(s). For each front leaf one can assign a deciding label for every e in I. Thus in the same U_K(s), the possible values of the completed name for each e in I are confined to at most 2^(h_I−1) labels. To see that this covers generic values, use the finite union of covering bodies from the lemma. In perfect-tree forcing closed under restrictions, a generic real in the body of an old tree condition implies the filter contains that condition: refine any tree either into the old tree or to a finite restriction disjoint from its body. The generic must take the first alternative if its branch is in the body.

The attempted next lemma was a uniform stage bound for these batch covers, with h_I at most a fixed multiple of log(min(I)+2) for successive finite batches covering a tail, followed by a parameter-free positive finitization identifying or upper-covering those labels. The rate would supply polynomial width, but does not supply the second lemma. Lemma 4.4 guarantees meeting a dense set of finite systems eventually. It has no deadline indexed by the inputs. The gap between eventual meeting and a deadline is visible before imposing Definition 6.1's canonical choice. In the old clopen forcing let D be the predense deciders of the first 1. For any H, start a splitting component with the full clopen restrictions at heights up to H. Every one of these fronts has an all-zero prefix leaf that is contained in no D-member. The extension order freezes those earlier levels, yet the finite system can be extended to an M-generic sequence over the countable construction model. Thus an arbitrary generic splitting sequence has no deadline bound even for this one test. This shows precisely what genericity alone cannot supply. It gives no conclusion for the canonical least sequence at later stages. Giving every input a single common front by taking an infinite intersection is not available in general: for the names of successive initial segments of the generic, any perfect condition leaves infinitely much undetermined, so it cannot decide all sufficiently long prefixes. Even if one could bound the separate heights, taking the stage-defined labels as a ground relation would still use stage data. Using the global positive possible-value relation instead changes the fibers. For example, for any padded name of the position of the first 1 of the generic, the stage-zero clopen conditions allow every numerical value globally. Its global fiber is infinite although a local trace can have a single value. Selecting a tuple from the larger relation using the local cardinality gives no coverage argument. The example concerns that replacement step, not the actual capture-to-cover statement.

One sufficient bridge at the stopping point would be a single parameter-free Sigma^1_3 relation of polynomial fiber width whose fiber maxima dominate the labelled front maxima for all sufficiently large e below some U_K(s)≤p, for each p. Then item 2 gives membership of those bounding maxima in the canonical hierarchy, and item 3 gives q∈Q. Equivalently, a direct proof could show that some canonical tuple (i,k) with i≤e and k≤(e+2)^r reaches the maximum possible label for each large e, with one r below q. Neither a rate plus parameter-free trace nor this direct rank estimate follows from the finite-batch argument. There is no counterexample cone. The finite-batch result neither makes all failure sets dense below one p nor establishes an eventual upper bound there.

**Consequence:** The first unresolved same-level comparison and density of Q remain open. The finite-batch argument identifies why a simultaneous-stage shortcut does not establish controlled, eligible coverage. It does not alter the one-level theorem.

**Confidence:** High for finite-batch sealing and the stopping point of this attempt. No verdict on density.

## Outside the brief

No additional finding.
