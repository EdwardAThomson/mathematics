# Fresh independent review of J1 replacement sequences

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Review date: 2026-11-30. This is a new bounded mathematical paper audit of the fourth pass, not Lean verification or a human referee report. Earlier review verdicts were not taken as verdicts on R1-R6.

## Frozen target and preservation

- Repository / PR: the project's working repository, PR 72.
- Frozen commit: `b437572d8bec33d9969cdd6290fb1de69f83fb57`.
- Target: `large-numbers/reviews/J1-REPLACEMENT-SEQUENCE-NOTES.md`.
- Git blob: `43d3850cd2fc5922e0e1c2bc5c7fd2d1829e19d0`.
- SHA-256: `7ca2b6007d0d2191a519302725a4c3524d7c6048ab1c47ed4c317879c58788dc`.
- Exact local target: `J1-REPLACEMENT-SEQUENCE-NOTES.md`.

The local SHA-256 and raw Git blob hash were independently checked. The GitHub connector confirmed the target blob at the frozen commit. Line references below are to this target. The output directory did not exist before this review. No applicable local AGENTS.md was found at the local ancestors; frozen-commit requests for root, `large-numbers/`, and `large-numbers/reviews/` AGENTS.md each returned 404.

The following dependencies were read and their local raw blob hashes compared with connector reads at the same frozen commit:

| Dependency in `large-numbers/reviews/` | Frozen Git blob |
|---|---|
| `J1-ANALYTIC-REPAIR-NOTES.md`, corrected | `5f13227837960c46e464598a076f99e24e10eac6` |
| `J1-ANALYTIC-INDEPENDENT-REVIEW.md` | `65741a7523ae38d8d19eac2ed741881e6afbed5e` |
| `J1-ANALYTIC-DISPOSITION-CHECK.md` | `6fa305c79df1d992ec4ddb1a64bd458630747263` |
| `J1-SIGMA12-PARAMETER-NOTES.md`, corrected | `258691804949c0da8019cf7933fab11fd3e3d261` |
| `J1-SIGMA12-PARAMETER-INDEPENDENT-REVIEW.md` | `4ac1e473bd6c83aadf95f5c5edbdd539be16755f` |
| `J1-REPAIR-NOTES.md`, especially C1 | `f3aac0756610be73a50cdbb1546b855772f32786` |

The corrected analytic positive-set normalization is an explicitly accepted audited dependency, as authorized in the task. Its new uses here were checked; Schrittesser's complete source proof was not independently re-audited in this pass. Finite-front decisions, full-support bookkeeping, continuous witness reading, and the accepted-condition basis remain part of that dependency. None may be replaced by the previously rejected whole-tree decision or arbitrary-perfect-fibre shortcut.

Only this new review file was written. No checkout changes, staging, commits, publication, target repairs, further delegation, Jensen work, or other queue audits were performed.

## Verdict

**R1-R6 HOLDS within the stated scope and dependencies. No required mathematical FIX was found in the frozen fourth-pass note.** R1's certificate equivalence and the refinement assertions retain the corrected analytic normalization dependency. The low positivity complexity itself is independently source-supported.

The principal unresolved implication remains OPEN:

```
H and existence of a strongly-new z in Y intersect [q]
    ==> existence of a positive fixed bounded-rank piece.
```

Nothing in this review upgrades general M_omega, Theorem 50, or the headline conjecture.

| Frozen location / claim | Verdict | Exact limit |
|---|---|---|
| 40-76: full-domain analytic rank family and WO guard | HOLDS | Invalid relation codes are allowed before guarding. Positivity uses all Borel covers in the evaluating universe. |
| 80-120: R1 | HOLDS | Uniform Sigma^1_1 positivity; C1 equivalence uses corrected analytic normalization. No H or supplied strongly-new point is required. |
| 124-168: R2 | HOLDS | E is Sigma^1_2(r,q); Shoenfield applies to L[r] and W despite unequal omega_1. The new witness code need not be the original one. |
| 170-179: R3 | HOLDS | A positive externally countable rank bound implies some positive old countable bound. It does not move the original point. |
| 183-224: R4 | HOLDS, conditional as stated | H supplies a strongly-new replacement inside an old certified piece. The converse uses old-cover avoidance. |
| 228-256: R6 | HOLDS | Actual ordered countable-support Sacks iteration, with its specified coordinate generics; properness and a strengthening deciding the rank bound are essential. |
| 260-284: external-code shortcut | FAILS, correctly rejected by target | Strong newness over r need not survive adding a new wellorder code. The example is not claimed to be the fixed rank family. |
| 286-332: R5 | HOLDS | Under not E, no analytic all-small domain contains every WO code. Ill-founded LO sections are exactly the positive full [q]. |
| 334-342: old-code countability observation | HOLDS | The external enumeration is new and covers only old codes; it does not solve the higher-rank problem. |
| 346-369: broader complexity bounds | HOLDS as upper bounds | Inclusion Pi^1_3; arbitrary positive analytic-subset existence Sigma^1_4; strongly-new-point premise Sigma^1_3. No optimality asserted. |
| Required local corrections to R1-R6 | FIX: none required | The explicit dependencies and scope restrictions must be retained. |
| General M_omega, Theorem 50, headline conjecture | NOT CHECKED / OPEN | No full proof requested or established. |

## Check 1: analytic family, all-cover positivity, and R1

Fix the finite-oracle tree rule, and include q's old closed code in r. A failed rank inequality involves two natural labels, one queried relation bit of c, and finitely many input bits certifying the relevant present immediate-successor nodes. Failure of the closed q constraint also has a finite witness. Thus the displayed pair relation is closed uniformly on the entire real space of c, including nonorders. Projecting its natural witnesses gives a uniform analytic family A_c. Restricting first to WO would destroy this simple analytic-family premise; the target correctly delays that restriction.

The graphs H_n form a recursive Borel family on the recursively coded product space. Their anticliques have at most one possible next-coordinate real above each fixed whole earlier prefix. These are ordered lifts; no perfect-rectangle or product-ideal assertion is involved.

The primary uniform-complexity dependency is [Zapletal, Theorem 6.1(1), and Claims 6.5-6.7](https://people.clas.ufl.edu/zapletal/files/actionable2.pdf). The proof works uniformly in the real parameter for an analytic family. Claim 6.6 treats arbitrary Borel anticliques, and Claim 6.7 identifies actual ideal membership. Accordingly the theorem is about all Borel covers of the evaluating universe, not merely a preselected collection of old covers.

Independently checking the certificate direction: for a C1 map F and a Borel H_n-anticlique C, let D=F inverse[C]. For any fixed earlier input prefix u, D_u has at most one possible n-th coordinate. If two differed, nonanticipation fixes their earlier outputs while fibre injectivity separates their n-th outputs, violating anticliqueness. Hence D_u lies in a singleton times the later product and is meager. D is Borel, so Kuratowski-Ulam implies D is meager (for n=0 this is simply the same section argument with no earlier factor). Baire category prevents countably many such preimages covering the entire input product. Therefore C1 implies positivity against every Borel anticlique cover.

Conversely, the accepted analytic positive-set construction applies in the universe containing r,c, without a newness assumption: obtain an actual iteration condition forcing membership, select the analytic witness name, normalize by finite fronts, and extract C1 tables. All witness entries are natural numbers. Coherence, nonanticipation, separation, increasing grid parameters and finite tree tests are arithmetic conditions on their real code. This proves the claimed arithmetic Cert predicate and rules out a hidden Borel-code-validity or ordinal-label quantifier.

The use of normalization is legitimate precisely as a positive-set theorem. It would be invalid to manufacture its premise by assuming strong newness over r,c from strong newness over r.

## Check 2: R2-R3 and unequal omega_1

The exact prenex calculation is

```
exists c,d forall v
  [Cert(r,c,d) and LO(c) and not Descending(c,v)].
```

The matrix is arithmetic. In particular WO is not absorbed into an analytic domain, and no quantifier over arbitrary ordinals or a forcing predicate appears. E is therefore Sigma^1_2 with precisely the fixed old real parameters.

The relevant source is [Moschovakis, 8F.9-8F.10, printed pp409-411](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf). Its requirement that the standard model contain all ordinals below the ambient omega_1 does not require equality of the models' own omega_1 values. The inner class L[r] contains every ordinal; the theorem relativizes to r. Thus it applies here even when delta is countable in W.

Choose witnesses c_0,d_0 internally in M after reflection. Well-founded recursion there provides an order isomorphism from c_0 onto some eta_0<delta. That same set remains an order isomorphism externally, preventing new descending chains and preserving its ordinal type. Arithmetic satisfaction of Cert in these old reals is absolute. Reconstructing the certificate in W proves actual W-positivity, including resistance to new Borel covers. Internally it proves M-positivity. This explicitly checks the meaning of the reflected assertion, rather than equating old and external covering families.

For any two codes of the same infinite countable order type, compose f with the order isomorphism between their natural-number domains. This gives witnesses in both directions, so their rank pieces coincide within the evaluating universe. Hence an externally positive ordinal piece witnesses E, and reflection gives some old positive ordinal piece. No preservation of the chosen external bound, code, witness, or point is required.

## Check 3: H and both directions of R4

The implication (1) to (2) is R2 plus internal analytic normalization. For (2) to (3), the normalized fibre code at a valid prefix u is obtained from an old continuous-map code and u; it therefore belongs to L[r,u]. Its canonical splitting map and inverse also belong there. H applied to a real coding r and the whole finite prefix u supplies a_n outside this class. If its image z'_n belonged to the class, evaluating the inverse would put a_n there too. Thus the image is new over precisely the desired earlier-prefix parameter.

Every valid finite prefix has a perfect next fibre. Dependent choice extends indefinitely, with all coordinates in their assigned fibres. The certified closed branch space and its coherent natural witnesses then put the union in A_(c_0), including for the new branch constructed in W. This construction uses a fresh replacement sequence; it does not reuse or purport to retain the original point.

For (3) to (1), suppose M thinks A_(c_0) is small. Its sequence of Borel anticlique codes and their union code belongs to M. Coverage persists: a failure would make the old-coded analytic set A_(c_0) minus that Borel union nonempty, which is absolute by its well-founded-tree obstruction. Anticliqueness persists for the same reason applied to an analytic pair counterexample. Above u, the projection of a containing H_n-anticlique onto its n-th coordinate is analytic in M[u] and externally a singleton. Analytic nonemptiness gives a member in M[u]; external uniqueness identifies it with z'_n. This contradicts strong newness. Thus M regards the piece as positive; R1 or its certificate gives W-positivity.

The proof uses H only to produce the replacement in the positive condition. It never adds an external code to the newness parameter. These checks support exactly the displayed equivalence, not the still-missing implication from an arbitrary strongly-new Y-point to any positive piece.

## Check 4: R6, properness, and every-branch witnesses

The primary forcing input is [Zapletal, Theorem 5.18(3), especially its analytic-set proof on printed pp55-56](https://people.clas.ufl.edu/zapletal/files/actionable2.pdf). That proof addresses membership of the specified ordered generic sequence. The coordinate-preserving Sacks specialization and corrected reflection step remain the audited dependencies. An abstract Boolean equivalence alone would not suffice.

Forward direction: an old positive A_c yields a condition forcing its generic sequence into that analytic set. Any analytic witness, together with the old wellorder isomorphism for c, yields a decreasing ordinal labelling and hence well-foundedness of S_(x,y) in the extension. Therefore it forces membership in the fixed Sigma^1_2 interpretation of Y and in [q]. This argument does not claim that forcing membership alone gives witnesses on every nongeneric branch.

Reverse direction, stated explicitly: from p forcing membership, use the maximum principle to choose names y, a decreasing ordinal labelling rho, and an infinite countable ordinal bound eta. Properness of the actual length-omega Sacks iteration preserves delta. Hence p forces eta<check(delta). The set of extensions deciding an ordinal name is dense, so some p'<=p decides eta to one fixed ground ordinal eta_0<delta. This is a strengthening, not a claim that the original p decides all ranks. Choose an M-real code c for eta_0; its old isomorphism recodes rho into a natural witness f. Then p' forces its specified sequence into A_c. The analytic correspondence gives M-positivity and E.

There is no need to decide the new real y or the complete rank function. A uniform old bound across all possible witnesses below p is likewise unnecessary. Omega_1 preservation is essential here; countability in an arbitrary collapsing extension would not provide a ground countable code.

Finally, if no condition forces membership in Y intersect [q], the forcing definition of negation gives top forcing its complement. The actual condition q forces its generic sequence into its closed branch space, so q forces nonmembership in Y. The statement is about forcing over M, not all strongly-new sequences in W.

The separate all-branch refinement assertions are justified by the accepted analytic normalization: continuously read the full natural witness, and use a finite failure plus an accepted stronger-condition cylinder for contradiction. The natural C1 finite tests then persist to new outer branches. R6 does not silently substitute a product, whole-tree decision, or generic-density claim in an arbitrary closed perfect-fibre set for this argument.

## Check 5: R5 and the exact failed shortcuts

Let c be an ill-founded strict linear order on omega and choose a descending sequence b_0>_c b_1>_c.... For arbitrary x in [q] and any y, label each present tree node s by b_(length(s)); label absent nodes arbitrarily. Every immediate-successor inequality holds, independently of whether the tree is well founded. Thus A_c=[q]. The triangular parametrization of q and the Baire argument above show this section is positive.

Under not E, all WO sections are small. Consequently, on the Borel space LO, smallness is exactly WO. If analytic D contained every WO code and all its sections were small, then D intersect LO=WO would be analytic. Analytic boundedness forbids this because the infinite wellorder types on omega are unbounded below the ambient omega_1. The boundedness locator was independently checked at [Moschovakis, 4A.4 and Exercise 4A.6, printed pp149-150](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf).

This is a contradiction to the existence of D, not a merely unresolved complexity calculation. In the concrete empty-Y presentation with S always the full ill-founded tree, valid WO sections are empty while ill-founded LO sections equal [q]. This genuinely realizes not E. It has no strongly-new Y-point and therefore does not refute the weaker replacement principle under its full premise.

The other failed inference is also correctly isolated. For any strongly-new z, a pair-swapping order-type-omega code c can encode z_0. The closed set D_c fixing coordinate 0 to that decoded real contains z but is a single H_0-anticlique. Hence strong newness over r does not force positivity of an arbitrary external-code analytic piece. D_c is not asserted to be the fixed A_c, and the example has many other positive pieces when the target is the full space. It therefore supplies neither a counterexample to R4 nor a counterexample to the unresolved existential replacement principle.

The old reals of M are countable externally: CH in L[r] gives an old bijection from delta onto its reals, and delta is countable in W. Their external enumeration makes the old WO codes a countable Borel set in W. This is consistent with R5, which concerns every ambient WO code. That enumeration is an additional new parameter and supplies no higher-bound cover or preserved newness over itself.

## Check 6: broader quantifier bounds and downstream limit

For an arbitrary analytic code a, write x in D_a as exists t T(a,x,t), with arithmetic T. Write x in Y as exists y forall v R(r,x,y,v), with arithmetic R. Inclusion is equivalent to

```
forall x,t exists y forall v [not T(a,x,t) or R(r,x,y,v)].
```

When t is not a witness, an arbitrary y works; when it is a witness, this demands exactly Y-membership. Thus the Pi^1_3 upper bound is correct. Quantifying a and an analytic positivity witness gives a Sigma^1_4 upper bound. This is an upper bound for that bare formulation, not a lower-bound argument excluding simpler equivalents.

Uniform relativization of real constructibility gives a Sigma^1_2 definition of x_n in L[r,u]. Its complement, and the countable conjunction of coordinate tests, are Pi^1_2. Combining this with the existential point and Sigma^1_2 Y-witness gives an exists-real / forall-real / exists-real presentation, hence the stated Sigma^1_3 upper bound. The constructibility source proof was checked at [Moschovakis, 8F.7, printed pp405-407](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf); the present quantifier combinations were checked directly.

The mathematically useful new reduction is therefore valid: positivity of any fixed rank piece reflects to an old positive piece, and H then supplies a strongly-new replacement and old coherent refinement. The missing work is still to derive that first positivity premise from the arbitrary strongly-new point. No argument in R1-R6 does so, and neither rejected shortcut supplies a full counterexample. General M_omega, Theorem 50, and the headline conjecture remain OPEN.

## Source-reading limits

Primary PDFs were read through web text extraction at the author URLs, not through search snippets. Zapletal: Theorems 5.17-5.18, the analytic portion of 5.18(3), Theorem 6.1 and Claims 6.5-6.7. Moschovakis: relevant coanalytic/wellorder representation and boundedness passages, 8F.7 constructibility, 8F.8 rank representation, and 8F.9-8F.10 Shoenfield statements/proofs. No visual PDF-render audit is claimed or needed for these textual theorem/proof checks. No entire-book audit, new formal proof checking, or re-certification of Schrittesser's printed proof is implied.
