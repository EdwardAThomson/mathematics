# Codex report J35: PR #119, J1 consolidated conditional theorem

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J35
- PR: #119   Route to: the thread that owns PR #119
- Note: large-numbers/J1-STATUS-AND-CONDITIONAL-THEOREM.md at commit 5cb1a7b266f4f3a988725b1434756679b6d73f96
- Brief: large-numbers/J1-STATUS-AND-CONDITIONAL-THEOREM.md §§2–7 (queue row J35)
- Date: 2026-12-01
- Sources actually read: Pinned §2–7 and frozen checklist; J4 report and the cited joins in CH-AS-COMPRESSION.md §§6★, 7c, 7f and 7o; pinned PR 90 and PR 95 source passages and merged J24 and J26 reports; cited statements from PR 100, PR 103 and PR 107 and this batch's preceding referee reports.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 1 | Theorem A and Corollary A′ | HOLDS | The assembly yields flatness at some countable λ; A′ retains its stated ω hypothesis. |
| 2 | Chain and status tags | FIX | Retag L6–L8 from merged J24 and J26, and keep the open caveats visible. |
| 3 | Exclusions and shape | FIX | Keep the conditional hypotheses and pointwise scope in each family. |
| Join 1 | Theorem G to G_λ | HOLDS | The ordinal-indexed proof imports the fusion, with the extra bookkeeping checked in J26. |
| Join 2 | G_λ to Lemma 1 | HOLDS | The forcing conclusion persists through the coded outer-model interpretation. |
| Join 3 | Lemma 1 to Theorem 41 | HOLDS | The r used for the generic witness contains precisely the data of this instance. |
| Join 4 | Theorem 41 to Lemma G′ | HOLDS | This route needs reflection at every countable stage, with no bound at ω. |
| Join 5 | Lemma G′ to Theorem 16 | HOLDS | G′ is required in W and CH in W comes from σ. |
| Join 6 | Use of H | FIX | Separate the hypotheses used to produce witnesses from the transfer that consumes them. |
| Join 7 | Generic witness and q | HOLDS | Invertible fibre maps preserve all prefix extensions when the base has the code. |
| Join 8 | Theorem 2.2 and exclusions | HOLDS | The displayed join correctly confines PR 107's witness theorem to ω. |
| Join 9 | First-order normal form | FIX | The normal form needs no bound on a generated Boolean algebra. |
| Join 10 | Forcing-built universes | HOLDS | The ambient extension contains W, and the base parameter x belongs to W. |
| 5 | Open fixes | FIX | The table needs to distinguish an applied wording change from an open proof detail. |
| 6 | Question F and its consequence | FAILS | A yes to Question F is a counterexample to the conjecture, and R* is only a necessary block test. |

## Item 1: Theorem A and Corollary A′ (§2)

**Verdict:** HOLDS
**Where:** The conditional theorem, its assembly, and the ω reading.
**Finding:** For each fixed countable λ, the assumption of a generic witness for every real supplies one at the code r of each forcing condition, continuous reader and formula. PR 95 Lemma 1 then gives the instance of Theorem 41 needed by the J4 reduction. Applying this across the countable lengths yields G′, then the Theorem 16 contradiction under the recorded dependencies. At a parameter with ω-flatness, the criterion in PR 107 Theorem 2.2 gives A′. The first-order formulation uses the normal-form issue in Join 9.
**Consequence:** The theorem's assembly checks out conditional on the cited links. A′ may also be used if flatness is known at any smaller countable length, by monotonicity.
**Confidence:** High for the assembly; it inherits the stated J4 5b caveat.

## Item 2: Chain and status tags (§3)

**Verdict:** FIX
**Where:** L1–L9 and the paragraph claiming that L6–L8 have no independent check.
**Finding:** Pinned main shows J24 and J26 fixed, with their reports and follow-ups present. The PR 90 source addresses J24's forcing-data capture, internal c* and relative setup. The PR 95 source addresses J26's setup, Vopěnka parameters and residual scope. J26 item 3 has Lemma 1 HOLDS. The L5 relative form and L9 now have returned reviews from this batch. The table's bottom-up rule is not a literal dependency order, since L1 cites L2 below it and the listed role of L9 is specifically the formal statement.
**Fix:** Retag L6–L8 as independently reviewed with the merged changes and cite J24 and J26. Keep L2 marked as relying on the medium-confidence J4 5b sketch, label L5's relative results and L9 with the precise new review status, and use the explicit Inputs column as the dependency order.
**Consequence:** The stale labels conceal which fixes are already incorporated and which open qualifications actually remain.
**Confidence:** High.

## Item 3: Exclusions and shape (§4)

**Verdict:** FIX
**Where:** C1–C6, their λ column, and the shape paragraph.
**Finding:** C1 and C2 supply witnesses at all countable lengths for every r under their stated hypotheses. C2 uses PR 95 Proposition 3 and its one-sided Vopěnka inclusion; J28 rejects the PR 100 Lemma 2 equality, which C2 need not use. In C3, one good base yields all lengths at reals in that base; full exclusion needs coverage of all r, or a good base at the actual flatness parameter. C4 requires the stated (IT) hypotheses; local genericity gives every λ. C5 comes from Theorem 2.2 and Corollary 2.3 at ω; Proposition 3.1 does not supply another exclusion. C6 needs strongly new b in the displayed extension inside W and an invertible recoding over its base; it supplies the witnessed length only. The shape paragraph also needs the precise PR 100 hypotheses and the qualifications in J28.
**Fix:** In the introduction to the table require witnesses for every (r,λ), or an instance that directly contradicts known flatness at its parameter and length. Remove the Lemma 2 equality as a support for C2, keep Proposition 3.1 out of the C5 warrant, state C6's newness, containment and invertibility, and cite J28's qualified shape findings.
**Consequence:** The advertised outright exclusions C1, C2 and locally generic C4 remain available. A result at one parameter or length must be applied at the relevant instance.
**Confidence:** High.

## Item Join 1: Theorem G to G_λ (§5)

**Verdict:** HOLDS
**Where:** PR 90 §2 to PR 95 §3.
**Finding:** The merged PR 95 proof cites PR 90's forcing data, internal splitting Boolean and nested projections. It explicitly fixes all coordinate ordinals with a real code for λ, uses complete closure of the earlier coordinate bits at a limit, takes the first opened disagreement in ordinal order, and inserts a newly opened coordinate with empty string. These are additions to the ω proof checked by J26 item 2, not a reduction of arbitrary countable order type to ω.
**Consequence:** The source bridge supports every countable λ at the cited status.
**Confidence:** High for the join.

## Item Join 2: G_λ to Lemma 1 (§5)

**Verdict:** HOLDS
**Where:** PR 95 §3 output to §4 inputs.
**Finding:** The actual prefix model is the real-generated intermediate of N[G]; Shoenfield transfers the supposed membership in Y, so the truth lemma yields the condition in N. The source now makes explicit that the continuous map and compact image are interpreted from their codes in W and its extensions, and the captured real ranking witnesses each image point's membership. This produces the forcing statement below q that Lemma 1 requires.
**Consequence:** The use of an inner base and the transfer to W line up.
**Confidence:** High.

## Item Join 3: Lemma 1 to Theorem 41 (§5)

**Verdict:** HOLDS
**Where:** PR 95 §4 to the (P_λ) use of Theorem 41.
**Finding:** The code r can include λ and its enumeration, q and the fibre maps, f and all real parameters. G_λ gives the contradiction to the specific q from this instance if the chosen z belongs to Y. This provides the local conclusion required by Theorem 41; it does not assert (P_λ) for every potentially nongeneric strongly new sequence.
**Consequence:** The assumption of witnesses for every (r,λ) supplies all instances the assembly consumes.
**Confidence:** High.

## Item Join 4: Theorem 41 to Lemma G′ (§5)

**Verdict:** HOLDS
**Where:** J4 item 4e and the corollary following Theorem 41.
**Finding:** A real witnessing a Σ¹₃ statement in the ω₁ iteration appears at some countable stage, which can be above ω. Shoenfield reflects the Π¹₂ matrix down to such a stage and Theorem 41 reflects to W from there. The stated route supplies this for every countable λ. Equivalently a cofinal set of such stages would suffice, with reflection at shorter stages following by monotonicity and absoluteness; an ω-only hypothesis supplies no such family.
**Consequence:** Some-length flatness is the valid conclusion. An ω-witness does not rule out flatness at the same real for a longer length. The wording 'only when the failing λ is ω' can also include a shorter failing length, since that implies ω-flatness.
**Confidence:** High.

## Item Join 5: Lemma G′ to Theorem 16 (§5)

**Verdict:** HOLDS
**Where:** The corollary of Theorem 41 to §7c Theorem 16.
**Finding:** The J4 implication moves the parameter-free Π¹₃ sentence from W to the ω₁ Sacks stage, then uses Schilhan's Corollary 3.5 at the ω₂ stage. Neither transfer requires H at intermediate stages. The ground CH hypothesis is supplied by ZFC + σ ⊢ CH.
**Consequence:** The join is valid at J4's recorded conditional status, including 5b.
**Confidence:** High.

## Item Join 6: Use of H (§5)

**Verdict:** FIX
**Where:** The uses listed in the H row.
**Finding:** H supplies the choices in Theorem 41's original step 3 and in PR 95 Proposition 2. Proposition 3 uses its stronger H_OD, and PR 100 Theorem 5 uses its own H_N as a good-base hypothesis, which implies H for N containing L. The transfer from an already supplied witness and the displayed block constructions do not require H. Theorem 16 starts with W ⊨ σ + H; the alternative hypothesis of generic witnesses at every (r,λ) would itself imply H by taking λ = 1 for every r.
**Fix:** Say explicitly that H_N is a separate stronger hypothesis in the good-base argument and that H is in the input of the Theorem 16 reduction. Do not list H_N as a consequence of H.
**Consequence:** The assembly is unaffected, and the sufficient criteria keep their exact logical strength.
**Confidence:** High.

## Item Join 7: Generic witness and q (§5)

**Verdict:** HOLDS
**Where:** The witness definitions and the fibre-coordinate transfer.
**Finding:** For q and countable length coded by r, both the coordinate map and its inverse are available at each stage from r and the earlier output. The entire prefix transformations in either direction are internal to the respective prefix extensions. Thus adjoining the original or recoded prefix to N gives the same model at each γ, and the recoded whole sequence is in the same N[G]. The transfer uses the fibre maps, independently of the HOD equality rejected in J28.
**Consequence:** Suppressing [q] in the abstract flatness definition is legitimate, provided r contains the actual q code when the criterion is applied.
**Confidence:** High.

## Item Join 8: Theorem 2.2 and exclusions (§5)

**Verdict:** HOLDS
**Where:** PR 107 Theorem 2.2 and Corollary 2.3 to C5 and the §7 constraints.
**Finding:** After the J31 definability repair, the infinite subset can be formed inside N[G]. Its increasing enumeration has order type ω, so the equalities used before a retained term take only finite steps. The compression does not supply reconstruction through an earlier infinite limit. The source's longer-length remark is conditional on precisely that extra reconstruction, and Proposition 3.1 does not justify it. The join states this boundary correctly, while §7's global encoding language goes beyond it.
**Consequence:** These results defeat ω-flatness at the corresponding parameter. Outright exclusion needs more than an ω-witness; C1 and locally generic C4 have the stronger coverage independently.
**Confidence:** High.

## Item Join 9: First-order normal form (§5)

**Verdict:** FIX
**Where:** PR 100 Lemma 4 to the theory-level formulation.
**Finding:** J28 identifies the gap in the stated bound on the size of the complete Boolean algebra generated by a real. For this join, choose in N a set of ordinals p coding the transitive closure of the actual set poset P and its name for the sequence. Then P and that name belong to L[r,p] ⊆ N. The same filter is generic over L[r,p], its valuation gives the same sequence, and L[r,p][y↾γ] ⊆ N[y↾γ] preserves strong newness downwards. This yields the intended quantification over sets of ordinals and set forcings.
**Fix:** Use this weaker coding form of the lemma in §2 and Join 9. Avoid relying on the stronger Boolean size assertion.
**Consequence:** The semantic assembly and the first-order sentence both survive.
**Confidence:** High.

## Item Join 10: Forcing-built universes (§5)

**Verdict:** HOLDS
**Where:** PR 95 Proposition 2 and Theorem 4 to C1.
**Finding:** The witness base L[x,r] and the sequence lie in W because x and r do. In the ambient set extension, the two intermediate-model applications provide the needed set extension L[x,r][z], which is inside W. If W itself is L[x][G], the membership of x in W is automatic. In using either form of the result, H is still required.
**Consequence:** C1's outright exclusion applies to the stated class.
**Confidence:** High.

## Item 5: Open fixes (§6)

**Verdict:** FIX
**Where:** The J4 and J1 status table.
**Finding:** Pinned §7o already incorporates J4 4b's wording correction and explains the (P_λ) bypass and single-W reading, although the older general wording remains in the displayed corollary. §6★ still has the old certification description. J4 5b remains a medium-confidence sketch with the limit argument unwritten. The merged J24 and J26 changes address their original FIX items. The listed older J1 review issues are off this route, as the status note says.
**Fix:** Synchronize L4 and §6 with the actual step-1 correction, distinguish the old statement of the corollary from its appended single-W clarification, and list 5b as outstanding at proof-detail level. Cross-reference the first-order normal-form clarification in J28.
**Consequence:** The audit does not promote the 5b sketch to a completed proof.
**Confidence:** High.

## Item 6: Question F and its consequence (§7)

**Verdict:** FAILS
**Where:** The yes/no paragraph, relation to R*, and final constraints.
**Finding:** Question F itself is a proper consistency question. Its positive branch supplies a σ of the required form with a model of ZFC + σ + H. This is precisely incompatible with the asserted provability of ¬H from ZFC + σ. A no gives the conjecture conditional on Theorem A. Also, R* looks only at selected rigid (IT) blocks of length ω; it cannot characterize Question F even restricted to that family and ω, since other inner extensions or sequences could supply a witness. Finally, the constraints on twisting and encoding need both the relevant parameter and enough length to contradict the actual flatness.
**Counterexample:** A model witnessing the yes branch satisfies σ and H. Soundness rules out a proof of ¬H from ZFC + σ for that very σ. The additional flatness property does not change this implication.
**Consequence:** This is a failed interpretation of a hypothetical yes, not a counterexample to the conditional theorem's assembly or evidence that Question F has a yes answer. Replace the yes-branch sentence with its direct counterexample consequence. Describe R* as a necessary obstruction for ω-flatness in the stated family. Say that witnesses at all (r,λ) are sufficient to exclude a model via this route, and scope the final twist and encoding sentences by Joins 4 and 8.
**Confidence:** High.

## Outside the brief

The review checks joins and status tags only. No internal proof was re-audited, and no off-route derivation was used.
