# Independent review of the J1 rank/parameter fragment

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Review date: 2026-11-30. This is a bounded independent paper audit of S1-S5, not Lean verification, a human referee report, or a renewed audit of the analytic theorem.

## Frozen target and scope

- Repository / PR: the project's working repository, PR 72.
- Published target, subsequently confirmed by parent: commit `8dbcf68b8aaf4fde1079f7f2d01c140dcc90f086`, `large-numbers/reviews/J1-SIGMA12-PARAMETER-NOTES.md`.
- Audited Git blob: `9036801d0dde5555a8f21d5ff703e683852ecd1e`.
- Audited file SHA-256: `bab444e4b46f74ea6326cc926443c63d399f1043662faebe4437a156560ec47b` (406 lines, 21,476 bytes).
- Frozen local copy: `J1-SIGMA12-PARAMETER-NOTES.frozen.md`.
- The source changed during initial reading, from blob `21e87d719175a4860b61fd88c65be64564a35fba` to the audited blob above. The latter was copied before substantive checking; parent confirmed it is the final frozen version. The review references its line numbers. It adds the explicit finite-test schedule and the persistent-totality argument, both included in this audit.
- Output path was unused. Existing instructions remain applicable; no new AGENTS.md was found in the source/review directories. No source, frozen report, queue, status register or existing review was edited. No committing, publication or further delegation was performed.

Write M=L[r], delta=omega_1^M, kappa=omega_1^W. All outer interpretations below mean transitive outer ZFC universes containing the indicated codes, with the fixed Sigma^1_2 formula interpreted there. A claim about the interpretation of Y is not a claim that an old set of old reals acquires new members.

## Verdict

**S1, S2, S4 and S5 HOLDS. S3 HOLDS conditional on the corrected audited analytic theorem, with one minor wording FIX.** No false substantive S1-S5 conclusion was found. The same-point analytic-piece principle is indeed false under the assumptions of S5. This does not refute iterated-perfect existence or the weaker replacement-sequence principle.

| Item / frozen lines | Verdict | Exact scope |
|---|---|---|
| Normal form and finite-node rule, 41-90 | HOLDS | Uniform oracle-recursive coanalytic tree rule from the fixed definition and r; no external presentation code. |
| S1, 92-126 | HOLDS | A well-founded countable tree has a countable rank bound in W; no bound below delta is asserted in the mixed case. |
| S2, 130-161 | HOLDS | Old wellorder code yields an old analytic code and persistent containment, including new points/witnesses. |
| S3, 165-211 | HOLDS, conditional as stated | Length omega, delta=kappa or a particular witness bound below delta; fixed U_eta presentation and corrected analytic dependency. |
| S3 application sentence, 192 | FIX (wording) | The theorem is applied in W with inner model M; the external z is not an element of M assumed available to an internal theorem application. |
| S4, 225-286 | HOLDS | Internal D subset WO gives one old countable ordinal bound valid for every new outer member of the analytic code. |
| S5, 294-334 | HOLDS | delta<kappa and H supply the strongly-new sequence; the contradiction concerns the same selected point. |
| General claims / replacement principle, 336-371 | NOT CHECKED / remain OPEN | This fragment neither proves the replacement principle nor upgrades M_omega, Theorem 50, their original representation/complexity clauses, or the headline conjecture. |

## Check S1: normal form and countable rank bound

The supplied sources do support the required normal form; their effective/uniform content matters. Encode X^omega as a single Cantor real using the fixed recursive bit pairing. Write the fixed Sigma^1_2(r) formula as an existential real quantifier over a Pi^1_1(r) relation. Applying the uniform coanalytic tree normal form to that relation gives S_(x,y), with each node-membership computation total and using finitely many input entries. Oracle r is retained. No presentation of the actual external set Y is selected afterward.

For fixed eta, use eta with its discrete alphabet topology for ordinal-label coordinates. A violation of the immediate-successor rank inequality fixes two labels and a finite amount of input information. It is therefore open. The explicit schedule at lines 78-84 produces a genuine prefix-closed finite-node tree: simulate finitely many membership tests for finitely many steps; defer queries outside the available prefix; retain all earlier checks. Every actual violation eventually appears. This gives equality with the closed rank-labelling relation for new inputs as well as old ones. Immediate-successor inequalities suffice, by transitivity, to decrease along every branch.

If S is well founded, well-founded induction gives countable node ranks: each node has only countably many immediate successors. There are countably many nodes, so gamma=sup_s(rank(s)+1) is countable in W. The specified eta=max(omega,gamma+1) is consequently below kappa and contains every required rank. Zero labels at absent nodes impose no additional restriction. Conversely, an infinite branch of S and a decreasing ordinal labelling would give an infinite descending ordinal sequence. This implication uses wellordering of the ordinal alphabet, not its countability.

The conclusion about countability is evaluated in W. It does not put eta below delta when delta<kappa. Although U_eta is an old set code whenever its ordinal parameter is in M, that fact by itself does not make it a real-coded analytic tree in M. S2 supplies exactly the additional real recoding needed later. The phrase “every set ordinal” in S1 is harmless if U_eta is extended by the same rule to smaller ordinals; the explicitly used domain throughout is eta>=omega.

## Check S2: old real recoding and persistence

For c coding an infinite wellorder of omega, the condition on (x,y,f) is closed: a failed inequality has a finite witness, since membership in S_(x,y) is decided by finitely many oracle computations. Its analytic projection thus has a tree code recursive in r,c. If c is in M, so is that code.

The old order isomorphism j:(omega,<_c)->eta persists externally. In particular <_c cannot acquire a descending sequence. Composing rho with j inverse proves that an external U_eta witness yields an external B_c witness for the **same x**. Neither y nor rho nor the resulting f is claimed to belong to M. Conversely, a B_c witness transfers by j to a decreasing ordinal labelling, which proves membership in the fixed interpretation of Y in every outer universe.

The distinction between the old relation code and possibly new points/witnesses is correctly maintained. S2 would not justify choosing c outside M and then assuming that the original strong-newness hypothesis survives that additional parameter.

## Check S3: same-omega_1 reduction and exact wording correction

When delta=kappa, S1's eta is below delta. M therefore contains a bijection omega->eta and the induced wellorder real c. This is an internal countability assertion about an ordinal below omega_1^M; it does not use an external enumeration. For c in L[r], L[r,c,u]=L[r,u] for every finite whole-real prefix u. Hence the same external z remains strongly new relative to either displayed parameter tuple.

The audited analytic theorem, including its finite-front, reflection and full-support corrections, now applies to the old analytic code B_c and q. It supplies P, continuous natural witnesses (y,f), and C1 data with codes in M. The old discrete order isomorphism converts the f-values into coherent ordinal labels below eta. Combining those with y gives witnesses for this exact U_eta presentation. The finite closed tests and S2 give persistent containment in Y. Coordinate structure and projection preservation come from the stipulated analytic dependency; they are not re-proved by rank countability alone.

**Minor FIX at line 192.** Literally applying a theorem *inside M* with external parameter z would be invalid. The analytic theorem is an external statement about old codes and a strongly-new point in W. The intended construction is valid, but the sentence should read:

> Apply the audited analytic theorem in W, with inner model M=L[r], to the analytic code for B_c intersect [q] in M and the given z. The positivity argument and the forcing/fusion construction take place inside M and produce their codes in M.

This replacement makes no new assumption. In particular it does not assert z in M. Parent has acknowledged the clarification; this review leaves the frozen note untouched.

The same proof works if only the particular witness rank is bounded below delta. It does not require H. Nor does the resulting U_eta certificate automatically transform into an independently fixed different Shoenfield tree or establish the original ordinal-witness projective-complexity clause. These restrictions are accurately recorded in the note.

## Check S4: persistent analytic boundedness

The explicit proof is sufficient; it does more than cite boundedness for old reals.

First take a standard closed witness representation C for D in M, encoding output and witness coordinates in Baire space. Pruning to nodes extendable in M loses no outer branch. For any removed finite node, the corresponding old subtree has no branch in M and hence an old well-founded rank; it cannot acquire a branch externally. There are only countably many nodes, and this reasoning is available in M. Enumerations of nonempty successor sets on the pruned tree give a continuous surjection from Baire space, also on new inputs. Any new closed witness follows this same pruned tree and can be pulled back by selecting the appropriate successor indices. Thus surjectivity to the reinterpreted D persists.

For the monotone map code g, truncating the decided output to input length n ensures a finite value even on constant-output cylinders. Internal continuity implies that lengths tend to infinity on each internal input. For each fixed m, the tree {s: length(g(s))<m} is prefix closed and has no infinite branch in M. Its old rank prevents a new branch. This proves external totality, rather than presupposing it. Consistency is a finite code condition. The composition defining the original surjection and this code agree externally as well: disagreement of total continuous interpretations is witnessed on a finite input cylinder and would already occur on an old completion.

The displayed V is a countable tree in M. A branch gives increasing input strings of unbounded length and a descending sequence in the corresponding f(a), so V is internally well founded. A rank function exists in M, and its root rank theta is countable in M. That same function forbids external branches of V.

For each external input a, map a finite descending sequence (t_0,...,t_(n-1)) to a V-node by selecting sufficiently long prefixes s_i of a. Select them recursively by extension of the prefix selected for the predecessor node. Each new comparison is eventually decided by g. Distinct descending sequences retain their distinct t-data, so the map is injective and preserves immediate extensions. Its existence does not require an old code for a.

V's well-foundedness first rules out a descending branch in f(a). The strict-linear-order axioms also persist: each failed axiom uses finitely many relation bits, hence would be witnessed on a finite cylinder with an old input completion. For a wellorder of type alpha, the descending-sequence tree has root rank alpha, since the rank of a nonempty sequence is the order-position of its last entry. The rank-preserving inequality along the embedding therefore gives alpha<=theta. Taking beta=theta+1 gives beta<delta in M. External surjectivity extends this bound to every member of reinterpreted D.

No compactness or uniform finite modulus for all Baire inputs is assumed. The per-output-length bad-input-tree ranks replace such an invalid assumption. Empty D is separately handled by analytic nonemptiness absoluteness. These details cover both internally existing and newly added ordinal codes.

## Check S5: same-point obstruction and its limits

The set Y={x:x_0 codes a wellorder of omega} is parameter-free Pi^1_1, hence Sigma^1_2 with a dummy existential witness. If delta<kappa, delta is countable in W and has a real wellorder code z_0 there. Such a code cannot be in M: well-founded recursion in M would compute an isomorphism onto the same ordinal delta, making omega_1^M countable internally. Thus coordinate 0 is new over r. For later coordinates, H applied to a real coding r and the whole finite preceding prefix gives a successor outside the required constructible class. Dependent choice in W yields the full strongly-new sequence.

If an analytic B coded in M contained this z and were externally contained in Y, its coordinate-0 projection D would have an analytic code in M. Internal members with internal witnesses are external members, and external wellfoundedness implies internal wellfoundedness. Thus M thinks D subset WO. S4 then bounds every external D-member below beta<delta, contradicting the order type delta of z_0. The same-point conclusion follows. The strong-newness of later coordinates is used to meet the proposed bridge's hypothesis, not to obtain the boundedness contradiction itself.

The prose introducing the obstruction should always be read with S5's explicit H hypothesis when it asserts existence of the full strongly-new sequence. delta<kappa alone establishes availability/newness of z_0 and its exclusion from old analytic subsets of WO; H supplies the later coordinates. The stated proposition includes H correctly. The upper comparison with omega_2^M is unused and unnecessary for the contradiction.

The pair-swapping map is a valid test of the limited conclusion. At coordinate 0, independently swap the two members of each successive pair of naturals while retaining the order of pairs. Each output codes order type omega; the input bit is recovered from that pair's comparison. The map is a continuous injection of compact Cantor space, so its image is perfect and has a parameter-free closed code. Keeping later coordinates free gives a projection-keeping iterated-perfect set in Y. Under H choose a nonconstructible input to this map, whose computable inverse ensures the output is also nonconstructible, and then choose later coordinates by H. Thus this old bounded piece can contain a different strongly-new sequence.

This directly shows why the exhibited example is not a counterexample to iterated-perfect existence. It also does not refute the weaker principle allowing replacement of z by some z'. For the usual descending-tree normal form of this WO example, all pair-swapping outputs have a uniform countable rank bound, so they illustrate the low-rank replacement route. No claim that the general replacement principle follows from this example, or from mere existence of an external iterated-perfect set, has been established.

## Primary-source verification and remaining boundary

Read the cited primary statements and relevant proofs, rather than relying on search snippets:

1. Joan R. Moschovakis and Yiannis N. Moschovakis, *Intuitionism and effective descriptive set theory*, author PDF typeset July 21, 2017, Section 5A, Theorems 5.2-5.3, printed pp19-20, [author PDF](https://www.math.ucla.edu/~joan/moschovakis-brouwer.pdf). The uniform analytic/coanalytic tree normal forms include recursive code transformations. Their grounded trees are well founded in classical ZFC. These facts support the fixed oracle rule in S1.
2. Yiannis N. Moschovakis, *Descriptive Set Theory*, second-edition author-posted version, title page April 8, 2009, [author book](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf). Read 8F.8 and its complete proof, printed pp407-409 (PDF pages 421-423), and 4A.4 / Exercise 4A.6, printed pp149-150 (PDF pages 163-164). The rank-labelled representation and the analytic ordinal-code boundedness locator agree with the draft. S4's persistent formulation was independently checked above, not attributed to the exercise as an explicit outer-model theorem.

Both PDFs were available by web text extraction. Screenshot requests for some relevant pages returned cache misses; no complete visual inspection or local download is claimed. No unavailable source is essential to the verdict. The already corrected analytic theorem remains an explicit conditional dependency, not a newly upgraded source status in this review.

The exact mixed-case obstruction remains eta possibly at least delta. An old ordinal parameter U_eta can exist without an old real enumerating eta; an arbitrary new enumeration can destroy strong newness. S5 shows that selecting another old analytic piece containing the **same** z cannot always fix that problem. No proof is given of the replacement-sequence principle, the mixed-case iterated-perfect conclusion, the general M_omega statement or its original tree/complexity clause, Theorem 50, or the headline CH-compression conjecture. Those general claims remain **OPEN**. Jensen remains paused; no other queue work was undertaken.
