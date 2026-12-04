# Independent review of J2 safe-endpoint selection

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Date: 2026-11-30. This is a new mathematical referee review, not an adoption of the originating agents' verdicts. No earlier positive verdict is treated as evidence of its own correctness. The review concerns the specified ground-L persistent-side block product, with kappa=omega2 and mu=omega3. It does not certify the source's intended coding realization.

## Frozen input and review scope

Repository: the project's working repository, PR #75, frozen commit `698ebac8a11d22d8abb5203f681a505474ac7201`.

Main target: `large-numbers/reviews/J2-SAFE-ENDPOINT-SELECTION-NOTES.md`.

- Git blob: `c4eead0ea497ca739ecaf257e4b0a7c27bb9f009`.
- SHA256: `38f3bb805c4214ff073994837848020c14e8d9316a1b60f36776a7b2a10e8a7a`.
- Audited local copy: `J2-SAFE-ENDPOINT-SELECTION-NOTES.md`.

Both local hashes were checked. A pinned GitHub read independently returned the same blob. The output directory was absent before this review was written.

Sources actually read:

1. The complete fourth-pass target, lines 1-317.
2. The complete same-revision first-, second-, and third-pass notes in `audit-inventory-draft/j2-repair`. Their local Git object hashes match pinned GitHub metadata at the frozen commit:

   | Dependency | Git blob |
   |---|---|
   | `J2-AMALGAMATION-REPAIR-NOTES.md` | `d5977ba2f5ad00b37aff56860a45b3c1be9df977` |
   | `J2-MIXED-SUPPORT-DENSE-SET-NOTES.md` | `e3547dc75ffd5d33ed4ff6a21e92d3cac99e60e2` |
   | `J2-NORMALIZATION-NOTES.md` | `a09353201b97dbfad84b140e38db89855c8ec918` |

3. The original J2 report at `25200bcdfb70493dd0c9e7e86d4ffbe4d9c4c0a6`, particularly items 17a-17e, the status finding, and 16a-16b; pinned blob `553675e9cd68245218e5e3590a49a4963f985324`.
4. `CH-PRICE-BOTH-SIDES.md` at source baseline `8e92f1d052eb8eb04bd10f516d479369961a340a`, sections 5m-5p, including the retained 5o detour; pinned blob `138298c7164334e7de35a82dcc32a76c522093c8`.
5. Fischer-Friedman-Zdomskyy, September 11, 2012 [preprint](https://www.dmg.tuwien.ac.at/zdomskyy/coding_ma_final_2012.pdf), section 2: the preliminary block definitions, coding and mixed supports, and Proposition 2.3 with Claims 2.4-2.5, read from the PDF extraction. This confirms the provenance of the frozen-coordinate method and its low-level tree setup. No journal correction was assumed. Printed order/side-inclusion ambiguities are not used to refute FFZ.

No applicable AGENTS.md was found in the local working folders, the checkout root, or the two local target ancestors. No checkout switching, reset, cleanup, staging, existing-file edit, commit, publication, further delegation, or Jensen work was performed.

## Verdict table

HOLDS means the stated argument works for the exact template and hypotheses identified below. FIX identifies a qualification that should be made explicit; it is not a counterexample to the underlying template result. FAILS identifies an inference refuted by an explicit example. NOT CHECKED identifies an unsupplied or unaudited downstream theorem.

| Item | Target location | Verdict | Finding |
|---|---|---|---|
| Fixed absent node and unique designated kill | 12-37 | HOLDS | Injectivity prevents another kill coordinate from having target rho; extensions retain the low decision. |
| Meaning of “not killed” | 27, 295 | FIX | Read as absence of the designated club-shooting action, not as a proved stationary-preservation theorem for P. |
| Ordinary density of safe initial bases | 39-48 | HOLDS | The level-omega candidates have size omega1 in L and a generic tree level is countable; this is an ordinary extension before freezing. |
| Safe-model diagonal selection | 71-89 | HOLDS | The entry-stage/enumeration closure club and diagonal intersection give exactly the safety for indices in N. |
| N in M, N subset M, delta in M | 52-69, 91-104 | HOLDS | Requires the stated large ambient structures and actual sequence closure; these requirements suffice. |
| Uniform bounds for local club names | 119-126 | HOLDS | Small local R supplies fewer than kappa possible suprema and an internal uniform bound. |
| Endpoint schedule and final lower bound | 128-156 | HOLDS | Support sizes, inactive branches, final cofinality and local names are respected. |
| Internal lower bound in outer M | 158-165 | HOLDS | A deterministic recursion from internal enumerations supplies internality without kappa-sequence closure of M. |
| One run automatically supplies a maximal family | 173-198 | FAILS | The explicitly rejected inference fails by the singleton-stem run. The note does not assert this inference. |
| Arbitrary concatenation of safe runs is closed | 200-216 | FAILS | Safe endpoints can accumulate at a forbidden target point. Again this is an inference the note rejects. |
| P to A restriction/projection | 220-227 | HOLDS | For the specified block product, stronger lower restrictions lift by retaining the tail names. |
| Internal countable low data of external r | 237-242 | HOLDS | Each low entry is in M because its entire small local poset is in M; closure then handles the tuple. |
| Anticipatable A family O is pure dense | 244-255 | HOLDS | The parameters are internal and the local reset gives the required conditional alignment. |
| A amalgam and master condition | 256-265 | HOLDS | The low restrictions amalgamate and r's stronger clubs remain valid and extend z's clubs. |
| Normalization/closure dependencies needed here | Third pass 73-252 | HOLDS | Independently checked for the exact fixed-local-name template; details below. |
| Ground name count and omega4-Knaster | Third pass 254-297 | HOLDS | The canonical block count and root argument work in L; this is not a quotient mu-cc theorem. |
| Actual coding quotient mu-cc | 272-289 | NOT CHECKED | No proof is supplied by the notes, and none is established by this review. |
| Source-specific lifted Z/model realization | 305; third pass 67-71 | NOT CHECKED | No actual encoding implementation with all intended certificate properties is supplied. |
| Full O(E,p), full P-master, full stationarity, bottom preservation, L4, Theorem 28 | 291-312 | NOT CHECKED | Remain open/conditional in the note. None follows from this review's positive template verdicts. |

There is no newly discovered counterexample to Lemma S, Lemma L, Proposition A, or the P to A projection under the exact stated template. The two FAILS rows concern overextensions expressly disclaimed in the target, not false positive claims made there.

## Fixed base and safe target: lines 12-48

Let rho=xi(alpha0,n0,gamma0), and assume the fixed low part forces gamma0 absent from its tree. The designated coordinate is then trivial below that low condition. An injective xi excludes a second coordinate with the same target index. Ordinary strengthening cannot change the forced absence. These statements need the global fixed map, not just injectivity within one block.

This establishes a coordinate fact. Other forcing can in principle destroy stationarity without using the designated coordinate, so “S_rho is not killed below p” should preferably say “the designated coordinate for S_rho stays inactive below p.” The later explicit open statuses make the intended meaning clear, but the shorter wording alone would overstate what has been proved.

Safe bases are ordinarily dense under the specified Jech realization. In L, the ground candidate level `omega^omega` has size omega1. The countably closed size-omega1 low block preserves omega1; its generic tree has countable levels. It therefore forces that some member of that ground candidate level is absent. The forcing theorem gives an extension deciding a particular such member absent. Existing tails stay valid under the stronger low prefix. Alternatively, fixing the level by end-extension and selecting an outside node gives the same result. An additional low block costs one countable-support entry. This does not imply that every already frozen p_low decides an absent node, much less any prescribed node. The target explicitly avoids that error.

## Safe auxiliary model: lines 50-107

The model construction can be carried out with the required parameters, including E, p, the stationary family, xi, the local forcing data and the relevant structures/satisfaction relations. Choose theta and Theta so those objects, the length-mu chain, its enumerations, and the requisite functions are in H_Theta. Actual closure is expressible there: all functions of length less than kappa into a candidate N are in H_Theta because the ambient regular cardinal is sufficiently large. This justifies the reflection step and avoids internal-versus-external closure confusion.

For completeness, build the increasing size-kappa elementary models N_j to include their stage indices. At stages of cofinality kappa take unions. Such unions are closed under sequences of length less than kappa: every such sequence is already contained in one earlier stage. At other stages close the hull, using kappa^(<kappa)=kappa in L. The union A of target indices has size mu, since the chain includes its indices. For an enumeration e:mu onto A, bound both the enumeration indices of each stage's entries and the entry stages of the enumerated objects. Closure points of those two bound functions and of the mu-cut function give, at cofinality-kappa j, the two displayed equalities in lines 80-81.

For every e(beta) different from rho choose C_beta avoiding S_rho intersect S_e(beta); use all of mu when e(beta)=rho. The diagonal intersection is club. A j in S_rho and the bookkeeping club and this diagonal intersection avoids every other S_e(beta) with beta<j. This is precisely the set of other target indices in N_j. No assertion about all omega4 targets is needed.

The resulting existence assertion has only M-parameters. Elementarity gives a witness N in M satisfying it in the actual large structure. An enumeration of N of length kappa in M, together with kappa subset M, yields N subset M. Its mu-cut delta is definable from N and mu, hence belongs to M, and is below M intersect mu. Closure shows cf(delta) is kappa: any shorter cofinal sequence would belong to N and recover delta inside N; cardinality gives the upper bound. The initial-segment assertion follows by enumerating each beta in N intersect mu with at most kappa many entries.

The proof does not incorporate arbitrary external r into N. This absence is essential for anticipation and is respected by the construction.

## Scheduled lower bound and internality: lines 109-169

Every v_xi in N has all its support indices in N: enumerate its support, of size at most kappa, inside N and use kappa subset N. Evaluating the fixed index maps then puts all its kill-target indices in N as well.

For any club name in such a condition, below the fixed local low condition choose an antichain deciding its supremum. The antichain has size at most omega1, and mu is regular, so its possible suprema have a strict upper bound b<mu. This fact and its witness can be selected in N. Thus b<delta. Only the local low poset is used; no chain condition for the whole low product is required at this step.

Enumerate all potential internal kill coordinates paired with all b<delta. There are kappa such pairs; N and delta being in M allow an enumeration in M. At each pair the local-name operation appends a successor beyond the old maximum and b on the active branch. A successor avoids a target in ground cof(kappa), and the small low forcing preserves that cofinality class. The inactive branch stays trivial. At a proper limit below kappa, the earlier list is in N by closure. The ordinary pure lower-bound argument appends a supremum of cofinality less than kappa if necessary, hence an allowed point.

At the final stage every active union is cofinal in delta. End-extension ensures closure below delta: a later maximum passes any putative smaller missing limit point. The only additional final point is delta. Every active target index is in N and is different from rho, since that designated coordinate is forced inactive. Lemma S therefore excludes delta from its target. Appending delta is valid. There are at most kappa club coordinates and each value has size at most kappa. Low/high/bottom supports and their frozen syntax never change. The club unions are R_alpha-names formed from a ground sequence of local names, so no other block's generic enters them.

The internality clause is correctly restricted to a run selected from M-parameters. Fix an enumeration of N in M and select the first available witness according to that enumeration; include the schedules and greedy rule among the parameters. At each proper stage all arguments needed to test existence are in N, including the earlier list of length less than kappa. The entire recursion and final name construction are definable in H_Theta. Their unique output is therefore in M. This does not claim that an arbitrary externally chosen kappa-sequence of N-elements belongs to M. Lemma L would need that qualification if quoted separately; the target includes it.

## What the obstruction examples establish: lines 171-216

At one internal high coordinate, with initially empty stem and side set, singleton stems `{beta}` for 0<beta<kappa are pairwise incompatible by end-extension. Each can be chosen with the current clubs and empty sides, then reset to the pure base. The requirement of a nonempty stem is dense for this almost-disjoint family: the complement of fewer than kappa protected B sets is unbounded, as witnessed by a further B label and bounded intersections. The family has mu labels, so such a further label is available. The endpoint schedule does not change this example. The valid actual extension with stem `{0}` is incompatible with the selected family. This refutes automatic maximality of that run; adding the omitted singleton resolves this particular example. It does not refute O(E,p).

For the accumulation example take beta different from rho. Pairwise nonstationary intersection makes S_rho minus S_beta stationary. Its accumulation points form a club, so choose gamma in S_beta intersect acc(S_rho minus S_beta). Select an increasing kappa-sequence of safe delta_xi cofinal in gamma. The closure of each proper prefix, ending at delta_xi, adds only limit points of cofinality less than kappa. Those added points avoid S_beta. These are valid end-extending club conditions, but any common closed bounded end-extension of the whole chain must contain gamma. Since gamma is forbidden, no lower bound exists. A later safe endpoint cannot remove an already forced internal limit point. This is a genuine failure of arbitrary concatenation, not a proof that every controlled multi-run strategy fails.

## Factor A and its weak master argument: lines 218-270

For the specified ground block product, the restriction pi_A:P to A is order preserving and onto: extend an A-condition by trivial coding data. If a<=pi_A(p), form p' with lower restriction a and exactly p's old local high and bottom names. The stronger local low/club prefix still forces the old high name to be a valid condition. The resulting stronger high prefix still forces validity of the old bottom name. Each block comparison is an ordinary iteration comparison; the support bounds are preserved. Thus p'<=p and pi_A(p')=a. This is the complete-projection lifting property. The assertion is proved for this template, rather than merely conditional on a further projection lemma. Applying it to a different source implementation still requires identifying that implementation with the template.

For Proposition A take M itself with the safe cut i, rather than assuming the arbitrary outer M of section 2 already has one. Lemma S's existence construction supplies suitable models containing the desired parameters. Enumerate the pure-dense families below the fixed base that belong to this M, interleaving all coordinate/bound requirements. Proper stages stay in M by its sequence closure; the final endpoint i is safe. The final q_A need not be in M. Here “M's pure dense families” is understood relative to the pure cone below p; the O families in the proof have that domain.

Given external r<=q_A, K=supp_low(r) intersect M is countable and belongs to M. For alpha in K, R_alpha is an M-element of size less than kappa, so every element of R_alpha belongs to M by an internal enumeration. In particular r_alpha belongs to M. The countable graph a of these entries is now genuinely a sequence of M-elements and belongs to M. This is exactly the argument that fails for external high side labels; no high entry is included in a here.

The predicate O(E,K,a,p) has only internal parameters. To see pure density, start with t<=*p, strengthen its low coordinates on K to a, and retain its clubs. Since a extends p_low and pure t has that same low part, this gives a condition w<=t. Choose z in E below w. Apply the block-local reset: on the branch containing z's local low condition use z's clubs, otherwise retain t's clubs. The resulting v has p's fixed low part, extends t purely, and agrees with z's clubs below z_low. Thus every compatible common low extension forces the required club comparison. No global-low-product test is introduced into a block name.

The fusion encounters this O. Since an encountered v and all predicate parameters are in M, elementarity supplies an actual witness z in E intersect M. Its countable low support lies in M. All overlap with r's low support is in K, where z_low extends a=r_low restricted to K. Combining z_low on its support with r_low outside M gives a countable-support common extension b. Keep r's club names: below b they extend q_A's, hence v's, hence z's by the O predicate. Stronger low conditions preserve their validity. With trivial entries treated as top, any extra z club coordinate must already be represented in the aligned stronger club part; no new larger support is required. These data give y<=r,z in A. Therefore E intersect M is predense below q_A.

This proof is a weak dense-set/master proof for A. It never demands that every internal extension of one internal reduction be compatible with r. The earlier external-label counterexample to that stronger demand is irrelevant to the valid A argument.

## Dependencies independently checked, and remaining limits

The normalization pass is needed to interpret the frozen names for the full-template statements. Its needed arguments survive independent inspection:

- In the R_alpha extension, fewer than kappa many club end-extensions have bounded union in regular mu; a new final supremum has cofinality less than kappa and avoids the target. This gives the stated closure of C_alpha. The persistent-side high order has the same short-chain closure by union, with fixed Z. Their local iteration is countably closed over L because R_alpha is countably closed.
- The uniform-decision lemma uses distributivity in the R extension, then the R maximum principle to choose names for the deciding club extension and resulting small ordinal data. It strengthens no low condition. It does not declare high data ground data.
- Applying that lemma simultaneously on fewer than kappa high-active blocks adds at most kappa kill coordinates and no low support. Deciding bottom data uses local countable closure on only countably many blocks, so it can strengthen/activate only countably many low blocks. Restoring high normal form afterwards retains the decided bottom tuple by forcing monotonicity. Arbitrary side labels are retained.
- In L, the antichain-coded R-name count gives at most kappa high stem representatives. The syntactic lift is fixed before fusion; pure extension retains those names literally. Local reset changes only club names and therefore respects this convention.
- The whole-block code bound is mu using GCH, the at-most-kappa internal kill index bound, and fixed Z-names. A mu+-sized Delta system of block supports, followed by equal root codes, gives the stated omega4-Knaster conclusion. It is a ground dense-presentation argument.

The second pass's conditional amalgam also respects admissibility: use only the two original side sets, whose membership is forced by the common stronger lower prefix, and take their union. For bottom sides, this uses a common actual high extension and monotonicity of the assertion that those labels lie in its eventual generic union. It does not substitute an unrelated high generic. These are the dependency checks needed for the fourth pass's scope; a verification of all intended formula/certificate properties of Z remains absent.

No step established mu-cc of the actual quotient in the A-generic universe. The quotient is the constrained image of the original local-name forcing, not a newly enlarged free product. A can destroy stationary subsets of mu and is not available as a mu-cc preservation step. Its short closure or absence of short new ordinal data does not transfer the free shadow's ground chain condition. Consequently neither the checked projection nor the omega4-Knaster count fills the missing quotient theorem.

The exact rejected implications are therefore: “one safe kappa-run implies maximality,” “safe endpoints imply arbitrary kappa-closure,” “ground free-shadow mu-cc implies actual quotient mu-cc,” and, outside the A proof, “small support makes external high side data internal.” The first two have the explicit counterexamples above. The third is an unsupported preservation inference here, rather than a refutation of this particular quotient's chain condition. The fourth is refuted by a constant high-side name carrying an external ordinal eta: its singleton side set would recover eta if the entry belonged to M. None may be used as a completed argument. No stronger impossibility conclusion is justified.

The target's final status is appropriately bounded. Full weak O(E,p), full P-master conditions, full omega3 stationary preservation, the global bottom quotient/preservation argument, the lifted encoding realization, Lemma L4, and Theorem 28 remain unestablished by these notes. The concrete wording correction about designated inactivity can be made without changing any of the four frozen input files in this audit.
