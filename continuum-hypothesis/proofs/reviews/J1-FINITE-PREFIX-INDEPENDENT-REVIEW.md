# Independent review of the J1 finite-prefix fragment

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Review date: 2026-11-30. This is a fresh bounded mathematical paper audit of the fifth pass, not Lean verification or a human referee report. The originating note's confidence was not treated as evidence for its new claims.

## Frozen target and preservation

- Repository / draft: the project's working repository, draft PR 84.
- Frozen commit: `0ae8c88f26f0a7c0f7a12efb2a0efbcea9dcad44`.
- Target: `large-numbers/reviews/J1-STRONG-NEW-POSITIVITY-NOTES.md`.
- Git blob: `86829cef3d9b8d97b849df02eb520061c62d81a8`.
- SHA-256: `d18f88c99be78c8845e9fe145c1427d239fdd08c5d856de5f12e3a1c0d88320e`.
- Exact local target: `J1-STRONG-NEW-POSITIVITY-NOTES.md`.

The entire target was read. Its local SHA-256 and raw Git blob hash were independently computed and agree with the pinned values. A GitHub directory read at the frozen commit independently confirmed the target blob and 23,054-byte size; frozen raw-file and blob reads were also made. Line references below refer to that frozen target.

The destination directory and review file were absent before writing. No applicable AGENTS.md was found at the local ancestors or the source/output-parent locations checked. Frozen GitHub requests for root, `large-numbers/`, and `large-numbers/reviews/` AGENTS.md returned 404. A read-only Git status required the command-local `safe.directory` option because of the checkout's ownership; no Git configuration was changed. The existing dirty files were preserved.

The following frozen dependency texts were consulted, with particular attention to their exact C1, analytic normalization, S3 and R6 scopes:

| Dependency in `large-numbers/reviews/` | Frozen Git blob |
|---|---|
| `J1-REPAIR-NOTES.md`, C1 | `f3aac0756610be73a50cdbb1546b855772f32786` |
| Corrected `J1-ANALYTIC-REPAIR-NOTES.md` | `5f13227837960c46e464598a076f99e24e10eac6` |
| `J1-ANALYTIC-INDEPENDENT-REVIEW.md` | `65741a7523ae38d8d19eac2ed741881e6afbed5e` |
| Corrected `J1-SIGMA12-PARAMETER-NOTES.md` | `258691804949c0da8019cf7933fab11fd3e3d261` |
| `J1-SIGMA12-PARAMETER-INDEPENDENT-REVIEW.md` | `4ac1e473bd6c83aadf95f5c5edbdd539be16755f` |
| `J1-REPLACEMENT-SEQUENCE-NOTES.md` | `43d3850cd2fc5922e0e1c2bc5c7fd2d1829e19d0` |
| `J1-REPLACEMENT-INDEPENDENT-REVIEW.md` | `ee93e9ce67e495c78885cef422b8ce129fb04319` |

The corrected local copies in `j1-audit-integration` were used for the analytic and parameter notes, supplemented by frozen GitHub reads. The displayed local raw blob checks for the analytic notes/review, parameter notes, replacement notes, and original C1 note matched the frozen blobs. The other independent reports were read through the connector at the same revision. Earlier reports are accepted only for the specifically corrected dependencies below; they are not verdicts on P1-P3 or Q1-Q2.

Only this new review was written. No existing file was edited, staged, committed or published. No further agents, other queue audits, J20 inspection, or Jensen work were undertaken.

## Verdict

**P1, P2, P3, Q1 and Q2 HOLDS within the stated scopes and the explicitly accepted corrected analytic/C1 dependencies. No required mathematical FIX was found in the frozen fifth-pass note.** In particular, the compact graph reflection genuinely has the claimed low complexity, and the resulting triangular construction supplies an actual ordered Sacks iteration condition.

| Claim / frozen lines | Verdict | Exact scope or failed inference |
|---|---|---|
| Relative sections and certificate relation, 55-91 | HOLDS | Fixed rank family and natural-witness arithmetic Cert; parameters are exactly the real coding `(r,u)`. |
| P1 uniformization and compact graph reflection, 95-133 | HOLDS | Coanalytic graph containment, separately stated injectivity, and a real code for a total compact-domain map. No H or omega1 equality. |
| P1 varying-code evaluation and iteration composition, 135-176 | HOLDS | Joint continuity is local on valid codes; finite-prefix inverses give continuous perfect compact fibres and actual Borel tree names. |
| P1 outer membership and R6, 178-195 | HOLDS | Full natural witnesses and wellorder guards persist; properness plus a strengthening deciding a rank bound is essential. |
| P2 and bounded-rank variant, 199-226 | HOLDS | A finite terminal prefix supplies E; finite backward propagation then gives E at the root. H is used only for the subsequent strongly-new replacement. |
| Necessary conditions under not E, 228-237 | HOLDS | Every finite-prefix E fails and every relative omega1 is below ambient omega1; no contradiction follows just from those facts. |
| P3, 246-314 | HOLDS | Relative collapse-plus-Cohen test, with H, all stated cardinal/newness equalities, and E true for the full-product target. |
| Q1, 318-339 | HOLDS | Avoidance of old-coded Borel small sets, interpreted externally; no identification with actual iteration generics. |
| Q2 and 8G.8 exclusion, 341-373 | HOLDS | Explicit internal uncountable antichains of closed positive sets below every q defeat CCC-in-M. |
| Bare analytic inclusion treated as Sigma^1_2 | FAILS as a shortcut; not used here | The valid formula instead includes coanalytic rank/certificate data. |
| Full-join capture implies finite-prefix capture | FAILS; correctly rejected | P3 separates these assertions but does not refute the unresolved target implication. |
| Applying 8G.8 from properness, H or low smallness complexity | FAILS; correctly rejected | Its internal CCC hypothesis is actually false here. |
| Required mathematical corrections | FIX: none required | Retain all code, outer-branch, corrected normalization and finite-prefix restrictions. |
| Arbitrary strong-new point implies E; general M_omega, Theorem 50, headline conjecture | NOT CHECKED as full theorems / remain OPEN | No terminal positive tail at omega, complete new general proof, or counterexample satisfying not E is supplied. |

## Check P1a: parameters, uniformization and compact graph reflection

Write `N=L[r,u]`. A finite prefix is coded by one real. Taking sections of the fixed closed condition and the fixed coanalytic finite-oracle rule uses only that real and r. The normal form is fixed before taking sections. No external ordinal enumeration is added to the parameter.

For all next x, the relation

```
R(x,(c,d)) iff x is in the first fibre, WO(c), and Cert(r,u^x,c,d)
```

is Pi^1_1(r,u): the first clause is closed, WO is coanalytic, and the selected natural-witness C1 predicate is arithmetic. Cert does not quantify over an arbitrary Borel cover or arbitrary ordinal alphabet. Its validity and completeness as a positivity certificate are the accepted R1/C1 dependency. Thus projection really expresses tail E.

The effective form of coanalytic uniformization preserves the displayed oracle. Coding the Cantor and Baire factors in recursively presented spaces causes no new parameter. A uniformizing relation R* may be taken coanalytic in `(r,u)` and contained in R, with exactly one value over every point in R's projection. The given x therefore yields a pair `(x,e)` in R* outside N.

The ordinary parameterized Mansfield conclusion applies to this coanalytic set, viewed as a Sigma^1_2 set, even when the two omega1 values differ. A nonempty perfect subset of its Polish ambient space contains a compact Cantor subset. Since it lies in a function graph, two different pairs in that Cantor subset cannot share their first coordinate. A homeomorphic Cantor parametrization G of the subset therefore has an injective first component g. Neither projection of an arbitrary perfect set nor general regularity of a coanalytic function is being assumed.

Here is the exact complexity check. Fix a coanalytic formula `R*(x,e) iff forall v A(r,u,x,e,v)` with A arithmetic. Code a continuous total map from Cantor space into `X times omega^omega` by finite uniform tables with increasing output lengths. Totality, extension and finite consistency requirements are arithmetic, using compactness of the domain rather than an unbounded Baire-domain modulus. Then

```
exists G [Code(G)
          and forall a,a' (a != a' implies g(a) != g(a'))
          and forall a,v A(r,u,g(a),e(a),v)]
```

is Sigma^1_2(r,u). Evaluation from these tables is arithmetic in the code and the input. Pair the universal real variables into one real. There is no intervening existential real witness depending on a.

Shoenfield consequently gives such a code G in N. This does not claim that the original x is in its range. For this fixed old G the universal properties are Pi^1_1. Their failure would be nonemptiness of an old-coded analytic set; an internal well-founded rank forbids a new witness in an outer ZFC universe. Thus total graph containment and injectivity apply to new inputs as well. Uniqueness of the whole uniformizing relation in every possible outer universe is unnecessary: reflected injectivity and reflected containment are the properties actually used.

The dangerous alternative formula would assert that an arbitrary analytic or compact image is contained in a Sigma^1_2 target, with pointwise existential Y-witnesses still unselected. That does not have this quantifier pattern. The target avoids that failure by retaining the coanalytic graph of wellorder codes and actual tail certificates.

## Check P1b: joint evaluation, compact fibres and an actual condition

The C1 data list integer grid parameters and finite output/natural-witness tables in a Baire real. For a valid d and input b, to determine a prescribed finite segment at coordinate j, choose a finite stage m>j whose output length reaches that segment. Validity guarantees such a stage. Read its finite grid parameters, the relevant finite input strings, and its one output-table value. Those finite pieces of d and b fix the requested output. This proves joint continuity relative to the space of valid codes. It does not assume one stage or modulus works for all valid d. The same argument reads any finite natural-witness prefix.

Because `a -> d_a` is continuous and takes only valid values, the displayed composition

```
F(a,b)_0 = g(a)
F(a,b)_(j+1) = F_(d_a)(b)_j
```

is continuous. For each fixed a, its later coordinates are nonanticipating and injective in their own input coordinate after the earlier inputs have been fixed. Its first component is injective in a. Induction therefore proves both directions of finite-prefix equality preservation. This is stronger than global injection alone.

Let D_i be the compact set of valid output prefixes of length i. The induced map from the first i input reals onto D_i is a continuous bijection between compact Hausdorff spaces, so has a continuous inverse. For v in D_i, recover these earlier inputs and vary just the next Cantor input. The resulting next-coordinate image C_i(v) is perfect, since its parametrization is continuous and injective. Joint continuity on the compact input domain gives continuity of `v -> C_i(v)` in the compact-set topology. The case i=0 is g's Cantor image.

This yields more than an arbitrary closed set with perfect fibres. Define its pruned binary tree by

```
s in K_i(v) iff C_i(v) intersects the Cantor cylinder [s].
```

For a clopen cylinder both this test and its negation are open in the hyperspace of nonempty compact sets. Thus each tree-membership coordinate is locally constant on D_i. Extend K_i to the full earlier-prefix space by the full binary tree off the closed domain D_i. The extension is Borel and everywhere takes perfect-tree values. No continuous extension off D_i is asserted or needed.

All constructions are made from real codes in N, and countably many tree-map codes are again a real code in N. At stage i use the Borel evaluation of this extension on the earlier generic coordinates as the Sacks-tree name. Induction on i shows that the earlier condition forces its prefix into D_i, so it uses the intended K_i. These names form a countable-support iteration condition. Its coordinate generics satisfy every finite-prefix condition, and its branch space is exactly the compact range P of F. This supplies the actual ordered iteration required by R6, without deciding a whole later tree.

The retained C1 finite tables also ensure the closed q tests. Since each valid prefix extends to a full branch, `P subset [q_u]` implies inclusion of the corresponding fibres and their pruned trees, and hence the represented condition is below q_u. Mere ordinary Cantor-image containment would not suffice for that conclusion.

## Check P1c: witnesses on outer branches and R6

For every outer a, graph containment gives actual WO(c_a) and actual arithmetic validity of d_a. Evaluating the certificate at any outer b supplies the entire natural witness, not only finite approximations with unrelated witnesses. Its rank labels decrease in c_a. The wellorder isomorphism in that evaluating universe transfers these labels to ordinals, excluding an infinite branch of the coanalytic test tree. Consequently the tail belongs to the fixed section Y_(u^g(a)) and its q section. Prefixing g(a) gives membership in Y_u and q_u.

This argument works in forcing extensions of N containing the same G and finite rules. There is no need to choose a uniform ordinal isomorphism continuously in a, or to assert that every c_a is an old real. In particular, the actual condition just constructed forces its specified generic sequence into the target section.

The accepted R6 applies to precisely that condition and that specified sequence. Internally, use names for the normal-form witness and its countable rank bound. Properness of the Sacks omega iteration preserves omega1^N. Some stronger condition decides this ordinal bound to a fixed eta below omega1^N. N has a real code for eta, and the strengthened condition forces membership in the corresponding analytic piece. The analytic generic-sequence correspondence gives its positivity, hence E(u) in N. Shoenfield transfers E(u) to W. No common rank bound for every branch below the original condition was silently assumed.

This verifies P1 without H. The new use of R6 is legitimate because the preceding paragraphs construct an actual condition and prove its forcing membership using persistent witnesses. The corrected finite-front normalization remains an accepted dependency in R1/R6; neither its old whole-tree defect nor the arbitrary-perfect-fibre shortcut is reintroduced.

## Check P2: finite capture and exact remaining deficit

For u_n equal to the first n whole reals of z, the suffix satisfies the same strong-newness tests relative to `(r,u_n)`: adjoining each successive suffix prefix gives exactly the original whole prefix. The section code lies in N_(u_n). If that model has ambient omega1, the corrected S3 applies in W with this inner model and the supplied external suffix. The witness bound is then countable in N_(u_n), giving an old analytic code there. Its analytic positivity gives E(u_n).

For i=n-1 down to zero, the original coordinate z_i is outside N_(u_i), and P1 takes E(u_(i+1)) to E(u_i). Only finitely many applications are needed. Reflection at the root gives an old certified refinement over L[r]. H is not used in this implication; it enters only when R4 is used afterward to select a strongly-new replacement in that refinement.

The stated rank-bound variant also holds for a witness in the fixed coanalytic normal form with bound below the finite-prefix model's omega1. Its old real code does not change that model or any of the suffix's newness parameters. This is not a conversion theorem for an arbitrary independently specified witness presentation.

Under not E at the root, contraposition of P1 along z prevents E at every finite prefix. S3 then prevents any such prefix from capturing ambient omega1, and prevents a suffix witness bound below that prefix model's omega1. The relative omega1 values are nondecreasing by inclusion of the constructible classes and at most ambient omega1; strict inequality at every finite stage is consistent with the displayed argument. No descending-ordinal contradiction, terminal positive tail at omega, or limit compactness principle has been obtained.

## Check P3: collapse, Cohen coordinates, H and full-join capture

Interpret the assertion as a relative forcing construction over M=L[r]. The finite-partial-function collapse of delta to omega has size delta in M, hence is kappa-cc for kappa=(omega2)^M. It preserves kappa. Every beta<kappa has an M-injection into delta, and the collapse makes delta countable; consequently all beta<kappa become countable. Thus kappa becomes omega1 in M[g]. Finite-condition Add(omega,kappa) is CCC by the Delta-system argument and preserves that omega1. Ground delta and kappa in these statements always mean the indicated ground ordinals, not the ambient cardinals bearing those names after collapse.

For H, a nice name for any W-real t over M[g] uses only countably many Cohen coordinates S in M[g]. Each antichain is countable, each condition has finite support, and only countably many natural-value decisions are involved. Therefore t lies in M[g][G restricted to S]. Choose xi outside S. Product factorization makes t_xi Cohen over this intermediate model, so it is outside it. The intermediate transitive ZFC model contains t and all ordinals and hence contains L[t]. This proves the quantified H assertion for every t in W.

The ground code-selection function `alpha -> c_alpha` exists by choice and replacement for all infinite alpha<delta. The collapse supplies a countable cofinal sequence of such ordinals; finite maxima followed by addition of omega stay below the ground uncountable regular delta. Each individual selected c_(alpha_n) belongs to M. For each finite n, the tuple of the first n such old reals belongs to M, although the infinite selection need not.

Joining c_(alpha_n) reversibly to t_n gives

```
L[r,z restricted to n] = M[t_i : i<n].
```

One containment uses recoverability of each t_i; the other uses that finite tuple of old codes. The finite Cohen tuple is generic over M[g], hence over M, for the same finite Cohen poset. Its extension of M is CCC and preserves delta. Factorization also makes t_n new over M[g][t_i:i<n], and therefore over its submodel M[t_i:i<n]. Since z_n computes t_n, z_n is strongly new over exactly the required prefix model.

The full z supplies the sequence of all selected codes to N=L[r,z]. Well-founded recursion computes their ordinal types internally, so N computes delta as their supremum. In ZFC a countable union of these countable ordinals is countable. Hence delta is countable in N. Every beta<kappa is then countable in N by its old injection into delta. Conversely kappa cannot be countable in N because N is an inner model of W, where kappa is uncountable. Thus omega1^N=kappa while every finite-prefix omega1 remains delta.

Finally, with q and Y full, the dummy well-founded presentation has an old positive bounded piece. Even if one retained another fixed normal form for the full target, the top condition forces full-target membership and reviewed R6 gives E. The example therefore separates full-join capture from finite-prefix capture and satisfies H and strong newness, but it fails the crucial not-E premise of a counterexample to the unresolved implication. It neither proves nor refutes a possible separate full-join sufficient theorem.

## Check Q1 and Q2: old-code avoidance and internal antichains

For an old Borel code, use its analytic code constructed in M. R1's uniform Sigma^1_1 positivity makes smallness absolute here. If the old set is small, M has a countable sequence of Borel anticlique codes covering it. Coverage persists because a counterexample is nonemptiness of an old-coded analytic difference with a Borel union. Anticliqueness persists because a violating pair is an analytic witness.

Above u equal to the first n reals of a putative strongly-new member of a covering H_n-anticlique, its possible next-coordinate values form an analytic set with code in L[r,u]. Externally it is a nonempty singleton. Analytic nonemptiness supplies a member internally, and external uniqueness identifies it with z_n. That contradicts strong newness. This proves exactly Q1's old-code quasigenericity, without H or a claim about meeting every dense set of the iteration.

For Q2, fixing the even bits of the first output to a and allowing its odd bits and all later coordinates to vary gives a closed iterated-perfect P_a. The interleaving map is triangular and preserves and reflects finite-prefix equality. Different a give disjoint sets. For any Borel H_n-anticlique C, its pullback under this map has at most one possible n-th real above every fixed earlier prefix. Its sections are meager; Kuratowski-Ulam makes the pullback meager. Baire category forbids a countable cover of the full input product. Thus every P_a is I-positive in M itself.

For an old q, compose with its old triangular homeomorphism F_q. Each resulting set is compact, below q, positive by the same pullback argument, and disjoint from every other member. The indexed family of closed codes is a set in M. Internally X is uncountable, so M has an uncountable antichain below every q. Reinterpreting M's reals as a countable collection in W does not satisfy a theorem hypothesis explicitly evaluated inside M.

Thus Moschovakis 8G.8 cannot be applied here: its CCC-in-M requirement fails, including its local version below q. Properness, definable analytic smallness and H do not remove this counterexample to that requirement. This is a precise failure of this theorem application, not a proof that every possible non-CCC approximation theorem is impossible.

## Source checks, failure tests and downstream scope

Primary sources were actually read through web PDF text extraction at these author URLs, including the relevant statements and proof passages:

- [Moschovakis, Descriptive Set Theory, 2009 author book](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf): 4E.4, printed p178, for effective coanalytic uniformization; 8F.9-8F.10, pp409-411, for Shoenfield; 8G.1-8G.4, pp416-419, for ordinary Mansfield; the CCC-in-model definition on p422 and 8G.8 with its proof on pp423-425. These supply the parameter-preserving uniformization, perfect-set and absoluteness inputs, and the exact internal CCC requirement. The quantifier calculation and the composition proof above were independently checked for this candidate.
- [Zapletal, Hypergraphs and proper forcing, 2017-11-23](https://people.clas.ufl.edu/zapletal/files/actionable2.pdf): Theorem 5.18 and its analytic-set/generic-sequence argument on printed pp53-56, and Theorem 6.1 on p57. They support the ordered analytic forcing correspondence and uniform smallness complexity. Their specialization, analytic-to-Borel reflection correction and finite-front normalization are accepted only as explicitly reviewed dependencies. The entire Schrittesser source proof was not re-audited. Example 2.7 on p5 identifies the Silver graph quotient.
- [Brendle, Halbeisen and Lowe, Silver Measurability and its relation to other regularity properties](https://user.math.uzh.ch/halbeisen/publications/pdf/belronto.pdf): Section 1.7, printed pp7-8, including the unpublished-counterexample report and Lemma 1.10. This confirms the limited warning in the candidate. No construction or proof of the reported unequal-omega1 Silver counterexample was recovered or used as a theorem about this ideal.

No rendered-page, whole-book, formal-proof, or new source-status certification is claimed. P3's cardinal, name-support and constructibility deductions were checked directly above from the stated standard forcing dependencies.

The decisive failure tests are satisfied. A fixed first coordinate cannot meet C1 separation, and a diagonal second coordinate cannot meet nonanticipation plus next-fibre injection. An arbitrary closed set with perfect fibres can have an open part with singleton first projection; the present compact triangular maps exclude that defect by proving continuous fibre variation. A later tree whose even branch bits recover an earlier generic cannot be decided as a whole ground tree; the present Borel tree names retain that dependence. Dropping the coanalytic certificate graph would reintroduce unselected existential target witnesses and invalidate the low-complexity reflection. Replacing finite-prefix capture by full-join capture would remove this proof's finite-stage justification for a terminal positive tail. P3 demonstrates that the two capture hypotheses differ; its own tails remain positive.

The verified new result is finite backward propagation from an actual positive tail, and therefore a positive fragment whenever a finite prefix captures ambient omega1 or supplies an appropriately low witness bound. The general implication from an arbitrary strongly-new target point to E remains OPEN. General M_omega, its original presentation/complexity obligations, Theorem 50 and the headline conjecture receive no upgrade. A full counterexample must still satisfy all original hypotheses including not E; neither P3 nor the Silver report supplies one.
