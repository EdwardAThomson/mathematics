# Codex report J2: PR #53, the restored aleph-four coding lemma

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J2
- PR: #53   Route to: the thread that owns PR #53
- Note: large-numbers/CH-PRICE-BOTH-SIDES.md at commit b71be58ac6a963493ce73ad674ea55c74398221b
- Brief: large-numbers/reviews/CH-PRICE-REFEREE-BRIEF.md, item 17, then item 16
- Date: 2026-11-30
- Sources actually read: the pinned note, especially §§5m, 5n, 5p and the §6 status table; the pinned brief and queue; Fischer–Friedman–Zdomskyy, Cardinal characteristics, projective wellorders and large continuum, September 11, 2012 preprint, §2 definitions and Propositions 2.3/2.6 with Claims 2.4–2.5 (printed pp. 2–8; pp. 4, 6, 7, 8 also rendered and inspected); Spencer Unger, A model of Cummings and Foreman revisited, §2, Definition 2.8 and Proposition 2.11; Maxwell Levine, Course Notes for Set Theory and Independence Proofs, §6.6, Lemmas 6.6.7, 6.6.9–6.6.10. The elementary-model, support, diagonal-union and compatibility calculations below were checked directly. No remembered theorem is used in place of those calculations.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 17a | Lift of Claim 2.5, internal restriction of arbitrary r | FIX | Closure under omega_1-sequences does not put external ordinal side conditions into M_i; a new internal-approximation/amalgamation lemma is needed. |
| 17b | Limits of the frozen-coordinate fusion | HOLDS | Only club coordinates are unioned; intermediate endpoints avoid cofinality omega_2, and the final endpoint is handled by 17c. |
| 17c | Diagonal-union choice of i | HOLDS | Normality works after the chain/enumeration bookkeeping is stated on the target cofinality-omega_2 indices. |
| 17d | omega_1 and omega_2 from term forcing and Easton | FIX | The argument applies to the higher tail; the bottom omega_2-to-omega_1 coding must be factored out and checked separately. |
| 17e | omega_4 chain condition from block-local names | FIX | The Delta-system calculation is valid for a dense canonical presentation; arbitrary block-local names cannot simply be counted. |
| 17-status | Lemma L_4, Theorem 28, and the §6 table | FIX | The amalgamation gap prevents declaring the aleph-four route restored or the actual stationarity problem solved. |
| 16a | The full-stage projection in §5n(A) | FIX | Correct the scope of the term-forcing projection and supply the bottom-quotient argument; see 17d. |
| 16b | Question 29 and strategic closure of the coding | FIX | Literal small-block Question 29 has an elementary positive answer, but its hypotheses exclude the intended larger coding blocks. |

Counts: 2 HOLDS, 6 FIX, 0 FAILS, 0 NOT CHECKED across the eight summary rows. The order follows the queue: item 17 first, item 16 second.

**Overall conclusion:** freezing the coding avoids the previously identified union-of-coding-conditions error. It does not by itself prove the lifted amalgamation. The claimed restoration of Lemma L_4 and the aleph-four consistency route is not established by the present proof. This report does not disprove either statement or the original FFZ aleph-three result.

## Item 17: Final restoration by the frozen-coordinate order (§5p)

### Item 17a: Internal restrictions and amalgamation

**Verdict:** FIX
**Where:** §5p, lines 1626–1628, beginning “Claim 2.5's amalgamation”, and lines 1639–1642, particularly the need for r restricted to K to belong to M_i.
**Finding:** Let M=M_i, with omega_2 a subset of M, |M|=aleph_2, M closed under omega_1-sequences, and M intersect omega_3=i. The frozen support of r has size at most aleph_1 at the higher coding coordinates. Therefore its intersection K with M is a small subset OF M, and K belongs to M. This does not imply that the full entries of r at K belong to M.

A higher coding entry has side condition s* contained in Z, where Z is a subset of omega_3. The label eta in an entry (s,s* union {eta}) need not belong to M. For eta in Z outside i, the tuple (empty,{eta}) is not in M: its singleton side condition would recover eta by elementary definable operations. This is a direct counterexample to inferring membership from small cardinality. Closure only handles sequences whose entries already lie in M.

Such labels cannot generally be excluded by dense normalization below M: Z is unbounded in the intended block, and after extending the lower part to permit a specific eta>=i in Z, adding eta to the side condition is legitimate and persists under further extension. On a frozen coding block indexed inside M, an arbitrary stronger r may therefore have an external side label. A normalization using constant or explicitly decided ordinal data does not cure this.

The source's Claim 2.5 uses internal frozen data to define its auxiliary dense set with parameters in M. The proposed lift does not establish the corresponding fact. Thus one cannot enumerate that auxiliary set among M's dense sets, or invoke elementarity to choose the required z, merely from M's sequence closure. The assertion that this is the same proof one cardinal higher skips the central check.

This does not prove that no compatible z exists: an internal approximation with a separately proved compatibility or fencing property might suffice. It does prove that the displayed closure justification is insufficient.
**Fix:** Keep Lemma L_4 conditional on an explicit restriction/amalgamation lemma for these higher coding entries. It must state how arbitrary r<=q is replaced by data in M, and prove that the resulting z in E intersect M can be amalgamated with ALL of r's external side labels. Prove that lemma for the actual almost disjoint family and mixed supports; do not assume full r restricted to K is internal, and do not extend the coding coordinates through the long fusion to conceal the issue.
**Consequence:** The conclusion that q is an (M,P_0)-generic condition, preservation of unkilled stationary subsets of omega_3, and the subsequent omega_3-preservation argument remain unproved on this route. Theorem 28 therefore remains conditional.
**Confidence:** high about the failed closure inference and missing proof obligation; this is not a counterexample to the existence of a different amalgamation proof.

### Item 17b: Fusion limits with coding frozen

**Verdict:** HOLDS
**Where:** §5p, lines 1622–1625, beginning “The fusion is <=*-decreasing”.
**Finding:** This part really avoids the earlier §5m error. Along <=*, the coding data and tree coordinates stay fixed. Only the club-shooting coordinates are end-extended.

For a chain of length nu<omega_2, union each increasing closed bounded club condition and append its supremum when needed. If the supremum is not already attained, its cofinality is at most aleph_1; it is therefore outside a kill target contained in cof^L(omega_2). If it is attained, it was already an allowed endpoint. The low Jech part preserves cofinality omega_2, so that reasoning is valid in the local forcing computation. Each union has size at most aleph_2. The frozen coding supports remain of size at most aleph_1, and the accumulated kill support remains of size at most aleph_2.

The sequence of local names is built in L. At a proper limit stage below omega_2, M's closure supplies the relevant sequence of earlier M-elements, so the block-local name is still formed in the appropriate ground presentation. No coding union in an extension of a different block is required.

At the final omega_2 stage, add i. Meeting the endpoint-extension requirements makes the union cofinal in i. Item 17c supplies i outside all active killed targets. Hence this final club condition is allowed, while the coding remains fixed.

The supremum need not have cofinality EXACTLY omega_1 at every intermediate limit unless an appropriate strict-growth schedule is imposed; the weaker at-most-omega_1 fact is what the argument needs. No master-condition conclusion follows from this lower-bound calculation alone.
**Consequence:** The specific old coding-union obstruction is removed. Genericity still depends on 17a, and the choice of endpoint on 17c.
**Confidence:** high for the limit/lower-bound calculation with the stated frozen supports.

### Item 17c: Diagonal-union choice of i

**Verdict:** HOLDS
**Where:** §5m, lines 1313–1319, imported at §5p, lines 1619–1621.
**Finding:** The normality argument can be made precise. Let kappa=omega_3 and let S be the target unkilled stationary set. Choose the increasing chain of models of size aleph_2, closed under omega_1-sequences, continuous at indices of cofinality omega_2. Include omega_2 as a subset of each model.

Arrange that the chain contains its stage indices. The union A of its target indices in omega_4 then contains all ordinals below kappa and has size exactly kappa. Enumerate it without repetition as e(beta). A club C of closure points for the enumeration and entry-stage maps ensures, for i in C intersect cof(omega_2),
```
M_i intersect omega_3=i,
M_i intersect A = {e(beta): beta<i}.
```
To obtain C, bound the enumeration indices of each M_j's entries below kappa and bound the stage at which each enumerated entry enters the chain. At the target cofinality, continuity gives both inclusions.

For each beta whose e(beta) is not the target's own index, S intersect S_e(beta) is nonstationary. Choose clubs avoiding these intersections. Their diagonal intersection is club in kappa. Choose i in S intersect C intersect that diagonal intersection. Then i avoids every other kill target indexed in M_i. The own target is not killed below the chosen starting condition.

The bookkeeping equality is needed on the target indices C intersect cof(omega_2), not literally at all points of a club with models closed under omega_1-sequences. No disjoint family of aleph_4 stationary sets is required.
**Consequence:** The choice of i needed for the final union is available. It does not supply the separate amalgamation step.
**Confidence:** high; the argument uses regularity and normality with fewer than kappa indices at each model.

### Item 17d: Lower cardinal preservation and the scope of term forcing

**Verdict:** FIX
**Where:** §5p, lines 1615–1617, citing §5n(A).
**Finding:** The term-forcing/Easton mechanism is valid for the HIGHER substage. Write R for the countable-support product of Jech tree forcings. In L it is countably closed and omega_2-cc under CH. For each block, the kill forcing on omega_3 followed by the omega_3-to-omega_2 almost disjoint coding is forced to be <omega_2-closed. Its term forcing has that closure in L. Mixed products preserve it: unions of fewer than omega_2 coding supports of size at most aleph_1 still have size at most aleph_1; kill supports may have size aleph_2.

The identity projection from R times the product of these terms onto the block iteration is standard and is verified by mixing names below a strengthened R-condition. Closure of the terms follows by the maximum principle applied to a short descending sequence of names. Easton's lemma then gives <omega_2-distributivity of the high term factor over R, so this projected higher substage preserves omega_1 and omega_2 without a hypothesis on the later value of 2^aleph_1.

But P_0 also includes K_mid, the BOTTOM omega_2-to-omega_1 coding. That factor is only countably closed and can add a subset of omega_1. It must not be included in a supposedly <omega_2-closed tail: such a tail cannot add an omega_1-sequence. If “K_code” in §5n includes every coding coordinate, its closure assertion is false; if it means only the higher coding, the final inference to the full P_0 omits the bottom quotient.
**Fix:** State the projection for the higher substage explicitly. Then factor the bottom coding and provide its quotient argument: with CH, countable supports and equal first components on a Delta-system root give omega_2-cc for the bottom coding. Also prove the required countable closure/no-new-reals statement in the quotient, retaining the block-local presentation.

A concrete route for the latter bookkeeping is that the high substage adds no countable ordinal sequences over L. Bottom conditions consist of countable ordinal data, so countable sequences of their ground codes stay in L. Their coordinatewise unions remain in the block models; the countable-support union remains a legitimate family. For the chain condition, root first components have only aleph_1 possibilities under CH, and finite unions of the side conditions give compatible extensions. Spell out how these evaluated families correspond to quotient conditions using block-local names. This supplies the missing factor rather than falsely asserting higher closure for it.
**Consequence:** The central lower-cardinal idea works. The full-stage conclusion needs this extra factorization/bookkeeping, independently of the unresolved stationarity argument.
**Confidence:** high for the high-substage argument and the need to separate the bottom factor.

### Item 17e: omega_4-cc and canonical block-local names

**Verdict:** FIX
**Where:** §5p, lines 1631–1634, beginning “This is the Delta-system in L”.
**Finding:** The cardinal-arithmetic calculation is sound ONCE a dense canonical block presentation of size at most aleph_3 is fixed. Arbitrary syntactic names cannot be counted simply by saying that they are block-local.

Here is the needed normalization/counting calculation in L. A Jech block has size aleph_1. Nice local names for closed bounded subsets of omega_3 of size at most aleph_2, together with the at most aleph_1 tree-target indices within the block, have at most (aleph_3)^(aleph_2)=aleph_3 codes. The higher coding condition has ordinal data of size at most aleph_1. Because the kill part is <omega_2-distributive over its Jech block, it can be decided as data from that block by strengthening the kill part, with a local mixed name used off the deciding condition. Those data and the deciding condition still have at most aleph_3 canonical codes. Bottom coding data are countable and can be decided by ordinary block strengthening. Only countably many bottom-active blocks require that strengthening; this respects the countable tree support. Higher coding normalization can be expressed by Jech names without activating a tree condition on every higher-active block.

With that dense presentation, take aleph_4 conditions. A generalized Delta-system argument yields aleph_4 supports with a common root of size at most aleph_2. There are at most (aleph_3)^(aleph_2)=aleph_3 assignments of canonical entries on the root. Thin to equal entries. Two such conditions are compatible by their coordinatewise union, since different off-root blocks are independent and unions of two supports respect every support bound.
**Fix:** Insert the dense-presentation lemma and its support-preserving normalization before the Delta-system argument. State the result for canonical representatives, not all block-local names. No use of small 2^aleph_1 in the final extension is required.
**Consequence:** This repairs the global chain-condition calculation for the stated block-local forcing template; it does not repair 17a or prove stationarity preservation.
**Confidence:** medium to high: the count and compatibility argument are explicit, while the precise normalized names must be included when the sketch is turned into a full forcing definition.

### Item 17-status: What §6 may currently conclude

**Verdict:** FIX
**Where:** §5p, lines 1637–1642, “Lemma L_4 is restored”, and §6, lines 1659–1666.
**Finding:** Freezing the coding fixes the previous lower-bound problem. The unproved internal restriction/amalgamation in 17a is a different issue and remains. The statement that Question 29 is answered and that only n>=5 remains open overstates what this proof establishes about the intended aleph-four construction.

The literal small-block Question 29 is handled below, but it is not the intended larger-block stationarity problem. This review does not re-audit the aleph-two and aleph-three rows or the definability/injectivity results assigned to other queue jobs.
**Fix:** Mark the aleph-four row “conditional on a higher-coding restriction/amalgamation lemma; frozen-fusion limits and diagonal choice checked”. Keep Theorem 28 conditional on Lemma L_4 and the other stated ingredients. Separate the solved literal small-block version of Question 29 from stationarity for the actual high coding blocks. Do not claim an impossibility theorem for the aleph-four route.
**Consequence:** The headline aleph-four conclusion remains unproved by the supplied argument; the broader conjecture is not refuted.
**Confidence:** high about the dependency/status correction.

## Item 16: The term-forcing analysis and Question 29 (§5n)

### Item 16a: Projection and lower cardinal preservation

**Verdict:** FIX
**Where:** §5n, lines 1451–1466, beginning “(A) holds: term forcing plus Easton's lemma”.
**Finding:** The projection, term-closure, support-union and Easton arguments are correct for the higher kill-plus-coding substage, as detailed in 17d. Their correct closure convention is that every descending sequence of length <omega_2 has a lower bound, yielding no new omega_1-sequences over the low factor.

The text does not distinguish the bottom coding in its conclusion about P_0. A term forcing for a tail including that bottom factor cannot have the claimed higher closure. The fact that a countably closed factor is harmless for omega_1 alone is not enough to preserve omega_2.
**Fix:** Use the explicit high-substage projection and the separate bottom quotient from 17d. State which supports go into each factor. This is the necessary correction whether “K_code” was intended to name only the higher coding or the whole chain.
**Consequence:** Lower-cardinal preservation has a workable mechanism and is independent of 17a, but the full statement needs the omitted factor.
**Confidence:** high for the distinction and core projection argument.

### Item 16b: Literal small-block Question 29 and strategic closure

**Verdict:** FIX
**Where:** §5n, lines 1481–1487, beginning “In L, let Q”, and its identification with the actual blocker.
**Finding:** Question 29 LITERALLY STATED has a positive answer in L. Let Q be a genuine ground-model product with supports of size at most aleph_1 and each block of size at most aleph_2. Under GCH, (aleph_2)^(aleph_1)=aleph_2. A Delta-system argument on aleph_3 conditions, followed by agreement on their root, shows Q is omega_3-Knaster. If R is omega_2-cc, it is also omega_3-cc. The product of an omega_3-Knaster forcing and an omega_3-cc forcing is omega_3-cc: thin a putative antichain to pairwise-compatible Q-components, then use the chain condition of R to obtain two compatible R-components. Consequently R times Q preserves every stationary subset of omega_3. No closure assumption on Q is needed for this conclusion.

This does NOT settle the intended construction, because the asserted small-block bound is not available there. In a block with |Z|=aleph_3, higher almost disjoint coding conditions have side sets s* contained in Z. Any dense subset must collectively contain every label eta in Z in one of its side conditions: apply density below the condition (empty,{eta}). A family of at most aleph_2 conditions has a union of side sets of size at most aleph_2, so cannot do that. Thus this coding block has density at least aleph_3, not aleph_2. The issue is not cured by changing to a small equivalent dense presentation. Club shooting on omega_3 likewise does not fit the stated small-block premise.

The UNCHANGED almost disjoint coding poset cannot be <omega_3-strategically closed in the convention implying <omega_3-distributivity. It adds a new X_2 contained in omega_2. To check newness directly, below any (s,s*) there are unboundedly many fresh points outside the union of its forbidden almost disjoint sets: use a family member not indexed in s* and regularity of omega_2 to remove its fewer-than-omega_2 small intersections. Choose such a beta above s. One extension adds beta; another skips it and end-extends beyond it. Thus below any condition one can make X_2 disagree with any prescribed old subset of omega_2. Strategic closure implying <omega_3-distributivity would forbid this new omega_2-sequence. A different coding design is not ruled out merely by this calculation, but the suggested stronger closure is unavailable for the unchanged poset.
**Fix:** Answer the literal small-block question positively with the above calculation, then restate the actual question using the larger blocks and their dependency/name structure. Keep their stationarity preservation open unless a suitable master-condition/amalgamation proof is supplied. Do not transfer the small-block chain condition to the product computed after forcing has made 2^aleph_1 large.
**Consequence:** This clarifies why the literal Question 29 is not the remaining obstacle for Lemma L_4; the actual obstacle is the larger-block stationarity/amalgamation problem in 17a.
**Confidence:** high for the small-block proof, density lower bound, and new-subset obstruction for the unchanged coding; no impossibility result for all alternative designs is asserted.

## Outside the brief

**Verdict:** FIX
**Where:** The cited September 2012 FFZ preprint, printed p. 7, Claim 2.5, clause (1) and the subsequent construction of z from w.
**Finding:** There is a source-level direction issue to resolve when using the displayed formula literally. The printed clause compares r's frozen entry below z's, whereas the construction extends w with w restricted to K equal to r restricted to K, giving z's entry below r's. The final amalgam uses z's root entries and needs that latter direction. This was checked on the rendered page, not inferred from OCR.
**Fix:** Use a corrected, explicitly stated extension direction when formulating the lifted auxiliary dense set, and verify its compatibility calculation. This report does not claim to refute the published FFZ theorem; it checks the cited preprint text and the proposed higher-cardinal transfer.
**Consequence:** A reference to the source's numbered claim is not a substitute for writing the higher-cardinal restriction and amalgamation argument.
**Confidence:** high for the printed direction mismatch; no assertion is made about an uninspected corrected journal version.

The summary counts cover the assigned brief items; this source-level caution is listed separately. No research note, checklist, other report, or Jensen file was edited. Jensen remains paused. No job beyond J2 was started.

Sources used for the specific mechanisms:

- [Fischer–Friedman–Zdomskyy, September 2012 preprint](https://www.dmg.tuwien.ac.at/zdomskyy/coding_ma_final_2012.pdf).
- [Unger, A model of Cummings and Foreman revisited, §2](https://www.math.cmu.edu/~sunger/Revised-MoreonCF.pdf).
- [Levine, Course Notes for Set Theory and Independence Proofs, §6.6](https://home.mathematik.uni-freiburg.de/maxwell/coursenotes-settheoryandindependenceproofs.pdf).

This is a paper audit, not formal verification or a human referee report. The positive subarguments, missing compatibility lemma, and limits of the conclusions are distinguished explicitly.
