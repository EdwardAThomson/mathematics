# Independent review of J2's actual coding quotient

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Date: 2026-11-30. This is a fresh mathematical paper audit of the fifth bounded pass. Earlier positive reviews are dependencies to inspect, not certificates for the new proof. No Lean or other formal verification is claimed.

**Verdict: Theorem Q holds for the precisely specified ground-L persistent-side mixed-support template.** Its new reflection argument handles a new antichain of old normalized conditions, and its common extension belongs to the original ground forcing with projection exactly in the lower generic. I found no counterexample or unresolved mathematical step in that bounded theorem. This does not identify the intended source encoding with the template or establish L4/Theorem 28.

## Frozen target and evidence

Repository: the project's working repository, PR #75.

- Frozen target commit: `6b3365afae3f1a540b2b307f768f1d0738061cfb`.
- Path: `large-numbers/reviews/J2-CODING-QUOTIENT-NOTES.md`.
- Git blob: `88aa827faf745a0e8fb9724563d387f2537bca22`.
- SHA256: `da29c74a88bb29b724fd583ebf2853377b8b37022b0c711533df97d160a867bb`.
- Size: 470 lines, 23090 bytes.
- Audited copy: `J2-CODING-QUOTIENT-NOTES.md`.

The complete target was read. The local SHA256 and Git object hash match the requested freeze. A GitHub connector read at the exact commit independently returned the target blob above. The complete same-revision dependencies below were fetched through the connector, and their blobs matched the local copies actually read.

| Dependency | Git blob at the target commit | Local directory |
|---|---|---|
| `J2-AMALGAMATION-REPAIR-NOTES.md` | `d5977ba2f5ad00b37aff56860a45b3c1be9df977` | `audit-inventory-draft/j2-repair` |
| `J2-MIXED-SUPPORT-DENSE-SET-NOTES.md` | `e3547dc75ffd5d33ed4ff6a21e92d3cac99e60e2` | `audit-inventory-draft/j2-repair` |
| `J2-NORMALIZATION-NOTES.md` | `a09353201b97dbfad84b140e38db89855c8ec918` | `audit-inventory-draft/j2-repair` |
| Corrected `J2-SAFE-ENDPOINT-SELECTION-NOTES.md` | `ea2df33effc9ab9f3920302a5bc19d9ba7c05100` | `audit-inventory-draft/j2-audit-integration` |
| `J2-SAFE-ENDPOINT-INDEPENDENT-REVIEW.md` | `48d83cc4011f3e9f46e950de2719f58f8db3bfc1` | `audit-inventory-draft/j2-safe-endpoint-fresh-audit` |

Additional sources actually read for this review:

1. `CH-PRICE-BOTH-SIDES.md`, Sections 5m-5p and adjacent status text, at source baseline `8e92f1d052eb8eb04bd10f516d479369961a340a`, blob `138298c7164334e7de35a82dcc32a76c522093c8`. This supplies scope and the retained unresolved obligations; it supplies no substitute quotient proof.
2. Fischer-Friedman-Zdomskyy, September 11, 2012 [preprint, Section 2](https://www.dmg.tuwien.ac.at/zdomskyy/coding_ma_final_2012.pdf): preliminary local blocks, coding order, normalization and mixed supports, Proposition 2.3 and Claims 2.4-2.5, with Claim 2.7 read for the separate tree-preservation context. This was a fresh read of the relevant PDF extraction, not a presumed journal correction.
3. Spencer Unger, [A model of Cummings and Foreman revisited](https://www.math.cmu.edu/~sunger/Revised-MoreonCF.pdf), Definition 2.8 and its projection observation. Only the general term-forcing definition/projection is used here.
4. Maxwell Levine, [Course Notes for Set Theory and Independence Proofs](https://home.mathematik.uni-freiburg.de/maxwell/coursenotes-settheoryandindependenceproofs.pdf), Definition 6.6.2 and Lemma 6.6.10, checking the less-than-kappa closure/distributivity convention in Easton's lemma.

No applicable `AGENTS.md` was found at the checkout/ancestor locations or in the relevant local review tree. The destination file was absent and its directory unused before creation. The checkout's unrelated dirty state was observed and preserved. No checkout switch, reset, cleanup, staging, target edit, commit, publication, further agent, or Jensen work was performed. J20 was not inspected.

## Verdict table

HOLDS means the argument works for the stated template. FIX is a routine wording/formalization refinement, with its justification supplied below; it is not a missing hypothesis. FAILS marks a rejected overextension, not a false positive claim in the new target. NOT CHECKED marks a separate downstream obligation.

| Item | Target location | Verdict | Finding |
|---|---|---|---|
| Exact template, literal local names and mixed supports | 23-66 | HOLDS | The theorem uses the ground block product and the third-pass dense presentation, for arbitrary fixed local Z-names. |
| Local closure and dense normalization dependencies | Third-pass Sections 2-5 | HOLDS | Rechecked in the correct local universes; ordinary normalization preserves the four support bounds. |
| Low product R is countably closed and kappa-Knaster in L | 72-85 | HOLDS | CH gives the needed countable-support Delta system and equality count on its root. |
| Term product closure and local complete projection to A | 87-125 | HOLDS | Totalization and lifting use local antichain mixing; supports remain at most kappa. |
| A preserves omega1 and regular kappa | 127-137 | HOLDS | Easton applies to the ground term product; the intermediate A extension has the same R-generic. |
| Safe bases and A-master dependency | 141-156; corrected fourth-pass Sections 1-3, 5.1 | HOLDS | Ordinary safe-base density and diagonal safe-model selection work with arbitrary additional ground parameters. |
| A preserves regular mu=kappa+ | 158-178 | HOLDS | Master genericity bounds each value of a purported cofinal map from kappa; smaller ordinal domains reduce to this case. |
| Deciding sets for names valid only below a condition | 158-171 | FIX | Work in that cone or totalize the name off it; this makes the displayed dense-set argument formally global. |
| Actual quotient and pointwise density of ground D | 180-224 | HOLDS | Complete-projection lifting plus genericity supplies normalized extensions with projection in G. |
| Lemma R: elementary lift and ordinal reflection | 231-266 | HOLDS | Large preserved H_Theta and master genericity suffice; the antichain-to-dense-set detail is given below. |
| Lemma R: reflection of arbitrary individual ground D codes | 268-272 | HOLDS | The ground enumeration in M reduces this assertion to ordinal reflection. |
| Lemma C: high and bottom amalgamation | 288-341 | HOLDS | Retain original side labels, union only those labels, and use actual iteration monotonicity. |
| Lemma C: ground y and exact projection in G | 305-339 | HOLDS | The three inputs a,p,z are ground objects; no further lower strengthening is made. |
| Theorem Q: internal K and first-stem tuple t | 366-385 | HOLDS | Only a ground small set of internal stem names is collected. External side names are not internalized. |
| Theorem Q: new antichain reflection and contradiction | 352-403 | HOLDS | The new sequence enters M[G] through its name; the reflected individual z returns to M through Lemma R. |
| Universal internal reduction for an external side label | First-pass Section 3; excluded at 340-341 | FAILS | The retained singleton-label counterexample still applies to that stronger, unused demand. |
| Arbitrary pure kappa-stage closure | Second-pass Counterexample L; excluded at 434-437 | FAILS | A club chain can converge to a forbidden cofinality-kappa target point. The new proof does not use this closure. |
| Ground free-shadow Knaster transferred through A | Excluded at 398-403, 438-442 | NOT CHECKED | No such transfer is asserted or used; this review does not supply it. |
| Source-specific Z encoding and certificate interpretation | 64-66, 452 | NOT CHECKED | The arbitrary fixed-name theorem supplies neither the implementation nor its logical interpretation. |
| Full-P kappa/bottom preservation, Suslin trees, L4/Theorem 28 | 454-469 | NOT CHECKED | The quotient mu-cc theorem does not discharge these separate obligations. |

None of the positive claims about the new quotient theorem receives a FAILS verdict.

## A's cardinal prerequisites

Write kappa=omega2 and mu=omega3 in L. The mixed support bounds are countable for low and bottom blocks, less than kappa for high coding blocks, and at most kappa for individual kill coordinates. The block has only countably many high/bottom internal coordinates and at most kappa kill coordinates. These exact bounds matter throughout.

The countable-support low product R is countably closed by coordinatewise local lower bounds and a countable union of supports. In L, a kappa-sized family of countable supports has a kappa-sized Delta system under CH. The root admits at most `(omega1)^omega=omega1` assignments of local low conditions. Equality on that root gives a kappa-sized pairwise compatible family. Thus R preserves omega1 by closure and preserves regular kappa and mu by its kappa chain condition. This is a ground computation; it asserts no analogous bound on new families after A.

For the term forcing, local R_alpha has size omega1 and preserves regular kappa, regular mu, and the ground cofinality-kappa status of target points. In its extension, a descending club sequence of length lambda<kappa has a coordinatewise bounded union in mu. If the final supremum is new, its cofinality is at most the size of lambda and hence less than kappa, so it avoids the target. Union and append that supremum. Internal support and condition size stay at most kappa. This verifies the local closure needed to choose a lower term name by the maximum principle. It is closure in the R_alpha extension, not an assertion that R_alpha itself adds no omega1 sequences.

In L, a descending list of fewer than kappa total R_alpha-terms is forced to have a local lower bound. A canonical name for a lower bound is another total term. The global product T of these term orders with at-most-kappa kill support is therefore less-than-kappa closed: the union of fewer than kappa such supports still has size at most kappa. No kappa-length club lower bound is needed.

The projection from R times T to A requires a real locality check. A club name valid only below its local low condition u is mixed with the top club condition off u, giving a total term agreeing below u. For lifting below an image, let u' be the strengthened local low condition. Mix the desired stronger club name on the u' branch with the old term on branches incompatible with u'. Since u' forces the desired club below the old term, the resulting total term is below the old term in the term order. Each such mix is over one R_alpha antichain. It does not test membership of a global low-product condition in a generic. Only old or desired kill coordinates can become potentially nontrivial. Consequently the global kill support is still at most kappa and the low support is exactly the strengthened countable support. Replacing equivalent club aliases does not change this argument.

This is the general projection mechanism described immediately after [Unger's Definition 2.8](https://www.math.cmu.edu/~sunger/Revised-MoreonCF.pdf). The support and locality assertions above are additional checks for this template, not imported conclusions about a different iteration.

By [Easton's lemma, with Levine's stated conventions](https://home.mathematik.uni-freiburg.de/maxwell/coursenotes-settheoryandindependenceproofs.pdf), R forces the ground T to be less-than-kappa distributive. Closure of T need not persist as closure after R; distributivity is the conclusion used. The composite projection from R times T to A and then to R is the original low projection. Thus the A-generic extension is intermediate over the same R-generic extension. An ordinal sequence of length less than kappa added by A/R would also occur in the full product extension, contradicting that distributivity. This proves A's preservation of omega1 and regular kappa. It supplies no preservation argument for P's bottom coding quotient.

For regular mu, the fourth-pass dependency was checked again rather than accepted solely from the old report. Below any A-condition an ordinary low extension can fix a ground node absent from a countable generic tree level. The globally injective kill-index map then makes its unique designated coordinate inactive. This is a coordinate fact, not stationarity preservation by itself. The diagonal argument gives a ground model M of size kappa, closed under fewer than kappa sequences, with kappa contained in M and safe cut i=M intersect mu in that target. The construction can include any prescribed name or enumeration as an additional parameter. Pairwise nonstationary intersections of targets suffice for the diagonal club; pairwise disjointness is unnecessary.

The A-master proof also survives the new use. For an external r below the fusion, its countable internal low restriction is in M because each whole local low poset has size below kappa and belongs to M. The pure-dense family O for that restriction has internal parameters. The local reset supplies its club alignment. A chosen witness z in M has all its low support in M; combine its low data with r's external low data and retain r's stronger clubs. This is the actual A-amalgamation. The endpoint schedule controls every internally indexed active club and appends the safe cut. Arbitrary kappa closure is never asserted.

If a condition forces f:kappa to mu cofinal, include its name and the condition in the safe M and choose a master q below a safe extension. For every xi<kappa, xi is in M. A deciding condition from G intersect M therefore decides f(xi) to a member of M intersect mu=i. All values are below i, contradicting cofinality. To formalize the density when the name is valid only below the original condition, one can mix with a constant function off that condition, or adjoin the incompatible branch to the deciding dense set. Both operations preserve the parameters in M; this is the FIX row above. Any cofinal map from an ordinal lambda<mu reduces to one from kappa using a ground surjection onto lambda. Thus mu stays a regular cardinal. Since kappa is preserved and every ordinal strictly between kappa and ground mu already has a ground bijection with kappa, mu remains kappa+ in the A extension.

## Actual quotient and the large ambient structure

The raw quotient is exactly `{p in P^L : rho(p) in G}`, with the ground order. Compatibility requires a ground y below both conditions with rho(y) in G. This agrees with the separative quotient's incompatibility relation. For a ground a, compatibility with every member of G implies a in G: the ground dense set consisting of extensions of a and conditions incompatible with a must be met by G. Compatibility with just one member of G would not suffice.

The target correctly proves that ground D is pointwise dense in the quotient. Given p with rho(p) in G, lift each lower a<=rho(p) to an extension of p, then normalize. The downward closure of the resulting projections is a ground dense set below rho(p). A generic member below one of these projections puts that projection itself in G by upward closure. Thus one gets d in D below p which still belongs to the quotient. Ground density alone, without this argument, would not establish the claim.

Choose a regular Theta greater than the size of the set presentations of A and P, the hereditary sizes of the relevant names and code families, and the desired enumerations. Also include all fixed local forcing data among the parameters. There is no upper restriction on how large Theta may be. A's size gives a chain condition below Theta and therefore preserves its regularity. Names for members of H_Theta in the extension can be represented in ground H_Theta: fewer than Theta many pieces, each involving a forcing of size less than Theta, suffice. Conversely a name in H_Theta evaluates to a member of the extension's H_Theta. This is the usual relative H_Theta forcing/name setup. Formulas used below refer to that ambient structure; one need not assert elementarity into the entire forcing universe.

The possibly complex fixed Z-names can be included by making Theta larger. The name count for condition data does not range over freely changing Z-names. A purported antichain name F of length mu and a ground enumeration of D can likewise be placed in this H_Theta before the safe model is selected. Canonical aliases make the presentations set sized; they do not change the original quotient to an evaluated product.

## Lemma R: why individual ground codes return to M

Here master means that E intersect M is predense below q for every ground dense E in M. It implies that every generic G containing q meets E intersect M. Indeed the set of extensions of members of E intersect M is dense below q and is a ground set; genericity meets it, and upward closure puts the corresponding E-member in G.

For a maximal antichain B in M, apply this observation to the dense set of conditions below members of B. If a condition r from that dense set belongs to M, elementarity finds a witness b in B intersect M with r<=b. Hence G meets B intersect M. This supplies the detail behind the target's phrase that master genericity makes G meet the deciding antichain in M. It does not require B itself to be dense.

For an existential formula with finitely many parameter names in M, choose in M a maximal deciding antichain and a function assigning witness names in H_Theta on its affirmative branches. The relative forcing theorem and maximum principle supply those witnesses. Its met branch b is in M. If the existential statement is true in the extension, that branch is affirmative and its assigned witness name is in M. Its evaluation belongs to M[G]. This proves the Tarski-Vaught condition for M[G] elementary in the extension's H_Theta.

For an arbitrary name tau in M that happens to evaluate to an ordinal, use the dense set deciding either non-ordinalhood or an exact ordinal value. On the actual generic branch, the non-ordinal alternative cannot hold. A deciding condition in M has a unique ordinal value, which lies in M by elementarity of the ground forcing/name setup. The possible values are bounded below Theta and the deciding set is in H_Theta. Check names give the reverse inclusion. Therefore `M[G] intersect Ord = M intersect Ord`.

Ordinal reflection by itself would not license a ground-code assertion without a coding argument. The target supplies that argument. Put a ground bijection e:chi to D in M before choosing the master. If d is both in M[G] and in ground D, elementarity of M[G], with the ground parameter e, puts the unique inverse index e^-1(d) into M[G]. It is an ordinal and hence is in M. Ground evaluation of e now puts d in M. The conclusion is about any individual ground D-code, regardless of the ranks of its side names. It does not say that a new subset or enumeration of D belongs to M.

As a cross-check one can directly use the dense deciding set for a name whose value belongs to ground D: a deciding condition in M recovers its unique ground value in M. This is the same master-genericity mechanism, not a new sequence-closure assumption. I found no failure of Lemma R under the large-H_Theta hypotheses stated in the target.

## Lemma C: actual ground amalgamation with exact lower projection

Take p,z in D intersect Q_G and z in M. Since z's coding support has size less than kappa, an enumeration in M of length less than kappa and kappa contained in M show that every coding-support index of z belongs to M. Hence any coding overlap with p lies in K=supp_cd(p) intersect M. The required literal equality of first-stem names and bottom stems covers every such overlap, including a block where one type of entry is trivial.

Directedness of G supplies a ground a in G below both rho(p) and rho(z). Construct the extension with lower field literally a. At each common high internal coordinate, use the common stored first-stem name and a local R_alpha-name for the union of the two original side sets. The stronger low/club prefix a forces both original sides admissible for the same fixed Z. Their union has size less than kappa. No stem point is added relative to either condition, so neither protection clause has a new point to check. At a coordinate where only one high entry is nontrivial, retaining that entry extends the other top entry. Local names stay local.

Next handle bottom coordinates. At overlap use their equal ground first stem and the union of only their original countable side sets. The already constructed lower low/club/high condition is an actual common extension of the two original lower prefixes. Each original prefix forced its bottom side labels into the corresponding high generic union X. Forcing monotonicity retains both assertions below the common prefix. Consequently their union is admissible. Equal stems again make avoidance vacuous. The sole nontrivial tuple can be retained off overlap. No bottom label is justified by a different or newly substituted high generic.

There are only finite unions of supports here: high remains less than kappa, bottom remains countable, and low/kill supports are a's countable/at-most-kappa supports. Most importantly, no stage asks for a further extension of a to decide an admissibility or order statement. Those statements already follow by monotonicity. Thus rho(y)=a exactly, so it belongs to G. An arbitrary further strengthening below a, selected without generic control, would not be an adequate substitute; the proof avoids that mistake.

Although a was selected in the extension, each of a,p,z is individually a ground object. Taking these finite unions of local names, inserting their fixed syntactic lifts, and retaining the lower fields is a ground operation on ground inputs. There is therefore a y in the original ground P. It need not itself lie in D. If canonical side representatives are desired, choose equivalent local representatives without changing the lower field or the stored common first-stem names. No new product family selected by G is admitted as a condition.

This verifies the exact quotient compatibility criterion, not merely compatibility somewhere in P.

## Theorem Q: a new antichain without new Delta-system arithmetic

Assume a0 forces a sequence F of mu pairwise incompatible quotient conditions. Pointwise density above allows normalized representatives, still distinct and incompatible, and a ground name for the resulting sequence. Extend a0 to a safe base and choose the safe M to contain that base, the name F, D, its ground enumeration, the stem-family maps and all decoding data. Choose its A-master q below the base. In an extension containing q, Lemma R puts F in M[G]. Preservation of kappa and mu means that ground M still has size kappa while F has mu distinct members. Choose one member p outside M.

The distinction between new F and old p is decisive. The member p is an individual normalized ground condition, because that is how the actual quotient was defined. For that p and ground M, the set K=supp_cd(p) intersect M is a ground set of size less than kappa, contained in M. Ground sequence closure puts K in M. This argument does not assert that an arbitrary newly chosen small set of ground objects is internal; K is formed from two ground objects.

For each alpha in K and internal index n, the canonical high-stem family is in M by the fixed family map. An internal enumeration of its at-most-kappa members, together with kappa contained in M, places each possible stored stem name in M. A ground bottom first stem is a countable subset of omega1, whose elements are in M; ground closure puts that stem in M as well. The fixed empty representations supply missing entries. The graph t of all these first-stem data over K has size less than kappa: K is smaller than regular kappa and the internal index set is countable. Every element of its graph is internal, so t is in M.

Nothing in that argument places p's side sets in M. A high side name carrying an ordinal eta outside M may remain external. Its exclusion from t is both deliberate and sufficient for Lemma C.

In the extension's H_Theta, p witnesses that some member of range(F) intersect D has precisely the stem data t on K. All parameters of this formula belong to M[G]. Elementarity supplies a witness z in M[G]. The formula explicitly requires membership in ground D, so the ground-code part of Lemma R gives z in M. It follows that z differs from p. The support of z is internal and the literal stem equalities on K are exactly Lemma C's hypotheses. That lemma supplies a ground common extension with projection in G, contradicting F's pairwise incompatibility.

This works below a master extension of any alleged forcing counterexample a0. It proves the forcing statement that the actual quotient is mu-cc. There is no thinning of F by a ground Delta-system argument, no assertion about the extension's value of 2^(omega1), and no preservation transfer from the free shadow. Those absences are substantive features of the proof.

## Adversarial tests and limits

1. **External singleton side label.** At a common high block, let one original side be the constant name for {eta}, eta outside M, whenever admissible. Equality of stems still permits its union with the reflected condition's original side. The amalgam retains eta. The proof neither demands its internality nor drops it. The first-pass counterexample to universal internal reductions remains correct: an internal stem extension may add a point high in B_eta while avoiding all its own internal protected labels. Such arbitrary extensions are not quantified in Lemma C.
2. **New family and new choice of index.** The antichain and the index used to select p may be new. This does not make the selected ground p, the ground intersection K, or the ground graph t new objects. Reflection produces a ground z through its D-membership, not because M[G] is closed under new small sequences.
3. **Exact generic membership.** a is chosen in the directed generic, and y's lower field is precisely a. No appeal to mere compatibility with a generic member or to unrestricted ground P-compatibility occurs.
4. **Stacked bottom labels.** Both bottom admissibility assertions are inherited through the actual common high extension. A free high shadow or unrelated evaluated high generic would not suffice, and neither is used.
5. **Literal syntax.** Matching concerns fixed canonical first-stem names and their fixed lifts, not accidental equality after evaluation. Side-name unions can be made independently of those stored stems. This uses the normalized presentation as a ground dense suborder; it is not an enlarged evaluated coding forcing.
6. **Endpoint and support pressure.** Only a finite amalgam is constructed in Lemma C. The A-master dependency schedules its safe final endpoints. The rejected arbitrary pure kappa closure still fails when a length-kappa club chain converges to a point of its stationary target. This obstruction does not arise in the quotient argument.
7. **Partial names.** Globalize a name initially specified only below a condition, or use the cone's forcing relation. This routine adjustment gives genuine ground dense deciding sets in all reflection/cofinality arguments; it adds no global block dependency.

The direct preservation consequence is that a mu-cc quotient over the A extension preserves its regular mu and its stationary subsets of mu. Together with A's regular-mu preservation, the ground ordinal mu remains a regular cardinal after the full factor forcing. If the full forcing collapses kappa, however, that does not assert that the same ordinal is still the final model's omega3. Mu-cc alone does not prevent collapse or other damage below mu.

For an intended stationary target S, the correct use is: first prove that S is stationary after A below the relevant low decision, then apply quotient mu-cc. Designated inactivity alone is not the first theorem. The safe-model machinery provides a route to that A-stage proof, but a full source-specific stationary-preservation theorem and its model consequences are not separately developed or certified here.

The following remain separate: identifying the source's lifted Z-names and certificate interpretation; full-P kappa/global-bottom preservation; Suslin-tree preservation in the intended subsequent iteration; the original syntactic weak preparation O(E,p) if it is still desired; the complete L4 statement; and Theorem 28. No source, checklist, queue or proof-status label is upgraded by this report. A correct bounded quotient theorem is neither completion of those tasks nor an impossibility claim about aleph-four coding.

Only this new review file was created. The frozen target and all existing dependency files were left unchanged.
