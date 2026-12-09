# Codex report J7: PR #57, the length-ω₁ Laver model

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J7
- PR: #57   Route to: the thread that owns PR #57
- Note: large-numbers/REALS-THAT-ESCAPE-NAMING.md at ab7394b4ec6fa2658654c4b8e85f5b4d3909633e (blob 584a9c9caa129ec15ea612d34656a76cba594485)
- Brief: large-numbers/reviews/REALS-THAT-ESCAPE-NAMING-REFEREE-BRIEF.md, items 1–6 and the cross-check, at the same revision (blob a2fa6c49e294530c3ca5a4408981a5e49d058f1a)
- Date: 2026-11-30
- Sources actually read: the note's §§7–8, the assigned brief and queue, the relevant statements of Corollary 9 and Theorem 41 in CH-AS-COMPRESSION.md, and the J4 report. External texts: [Switzer, arXiv:1801.06497, §3.4 and proof of Theorem 3.5 in the current PDF](https://arxiv.org/pdf/1801.06497#page=12); [Laver, *On the consistency of Borel's conjecture*, Lemma 10](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6210-11511_2006_Article_BF02392416.pdf#page=14); [Brendle–Löwe, arXiv:math/9703203, Theorems 4.1 and 5.2 and §8](https://arxiv.org/pdf/math/9703203); [Ikegami, *Forcing Absoluteness and Regularity Properties*, the strongly arboreal examples and Theorem 4.1](https://pure.uva.nl/ws/files/952518/156985_333912.pdf#page=10); and [Khomskii, countable-support Sacks products, §5.2, Lemma 5.5](https://www.math.uni-hamburg.de/personen/khomskii/ST2013/bogotalecture.pdf#page=32). Only [Groszek's publisher abstract](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/combinatorics-on-ideals-and-forcing-with-trees/6067734CCC643F6AA0C2166D85935365) was read directly. Iteration factoring, preservation of the Laver property, and the proper master-condition argument are used as standard results; preservation was also corroborated in the [Vienna thesis, §2.1](https://utheses.univie.ac.at/thesis/18251#page=34), which cites Bartoszyński–Judah, Theorem 6.3.34.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 1a | Groszek minimality via Switzer | FIX | The statement is supported, but cite Switzer §3.4, proof of Theorem 3.5 in the current PDF. |
| 1b | Successor factoring | HOLDS | The next iterand is the full Laver forcing of the current stage. |
| 1c | Scope of Proposition 7 | HOLDS | Recovery uses the whole stage ground. |
| 2a | Proposition 6, block slaloms | HOLDS | Captured sets for fixed starting index are closed, null and nowhere dense. |
| 2b | Proposition 6, stages, meagreness and key rank | HOLDS | Properness bounds the stage of each real, and the next Laver real dominates that stage. |
| 2c | Proposition 6, regularity characterizations | HOLDS | The equivalences use boldface pointclasses and the relevant forcing ideals. |
| 3 | §8f, finite-reading coding | FIX | A threshold obstruction is valid; the universal decoding dichotomy is unsupported. |
| 4a | Projective complexity of the gate sentences | HOLDS | Both admit Π¹₄ presentations. |
| 4b | Product-Sacks gate | HOLDS | The countable-support product is bounding and a generic coordinate already contradicts either gate. |
| 5a | Parameterized version of R | FIX | The countermodel works; append dominance if claiming the sentence itself entails ground meagreness. |
| 5b | R′ from the #54 conjecture | HOLDS | The conjecture supplies the first disjunct. |
| 6a | One-step Laver absoluteness | HOLDS | Proposition 6 and Ikegami's Theorem 4.1 apply in W₁. |
| 6b | Iterating the one-step result | FIX | Identify intermediate successor premises and witness capture at limits; the first possible problematic successor is not an exhaustive list. |
| X | Cross-check with #54 | HOLDS | Theorem 41 has a separate positivity antecedent; the complete conjecture would exclude W₁ if established. |

## Item 1: Proposition 7 and Groszek (§8e)

**Verdict:** FIX (1a) / HOLDS (1b–1c)

**Where:** §8e, “One step is settled” and “Proposition 7.”

**Finding (1a):** Switzer takes an arbitrary ground W and a Laver real ℓ over W. In the proof of the Laver diagram theorem he invokes Groszek, Theorem 7, for precisely the statement that if x is a new real of W[ℓ], then ℓ belongs to W[x]. No extra hypothesis on W is imposed there. In the current arXiv PDF this is the proof of Theorem 3.5, while 3.15 is an observation about localization forcing. The check is of the restatement rather than Groszek's original proof.

**Fix (1a):** Cite Switzer §3.4, proof of Theorem 3.5 in the checked PDF, explicitly as the source for the restatement of Groszek's Theorem 7.

**Finding (1b):** The successor iteration is Pδ followed by a name for Laver forcing in the Pδ extension. The quotient at that successor is therefore Laver forcing of L[Gδ]. For ground trees the generic real determines the Laver filter: below any condition one can refine to a tree contained in a specified ground tree T or force the generic branch outside [T]. Indeed, if every node of the condition above its stem lies in T then the condition is contained in T; otherwise restrict to a node outside T. Consequently the generic filter consists exactly of the ground conditions whose bodies contain the generic branch. This gives L[Gδ+1] = L[Gδ][ℓδ].

**Finding (1c):** Minimality yields ℓδ in L[Gδ][x]. It does not remove Gδ as a parameter, identify an arbitrary L[r] with a stage, or cover a real first appearing at a countable limit.

**Consequence:** Proposition 7 supplies domination relative to the full prior stage in a single successor step. The global gate is still open in this review.

**Confidence:** High for the restatement and factoring. The citation to Groszek remains indirect.

## Item 2: Proposition 6 (§8b)

**Verdict:** HOLDS (2a–2c)

**Where:** §8b, “Proposition 6” and its proof.

**Finding (2a):** Index the binary blocks on [n²,(n+1)²) by integers below 2^(2n+1). Preservation of the Laver property for the countable-support iteration gives a ground slalom of eventual width at most 2^n for this ground-bounded name. For each fixed N the reals meeting the slalom at every n ≥ N form a ground-coded closed set. Each block has relative measure at most 2^(-n-1), and for arbitrarily large blocks at least one word is omitted, so the set is null and nowhere dense. The eventual capture set is a countable union of these sets. This also independently gives the no-Cohen conclusion. Every ground null or meagre Borel code remains available over L[r], and the nullness or meagreness of these particular codes is absolute.

**Finding (2b):** Laver's Lemma 10 gives cardinal preservation and CH at the stage in question for the iteration over L. To see absorption, take a countable elementary submodel containing the real name, iteration and a starting condition. A proper master condition forces that the generic decides each digit using a deciding antichain member in the countable submodel. All supports of those members lie below some δ < ω₁. The decisions can therefore be read using Gδ. Such master conditions exist below every starting condition, giving absorption for every real. If r is in L[Gδ], then L[r] is contained in that stage, and the next Laver real dominates its functions. For a fixed d, the functions eventually bounded by d are a countable union of closed nowhere dense sets in Baire space. For Cantor reals use the ground homeomorphism between Baire space and the comeagre subspace of binary reals with infinitely many ones, and add the countable complement. The next Laver real is new over the stage, hence outside L[r]. With CH, the note's key rank is therefore ω₁.

**Finding (2c):** Brendle–Löwe Theorem 4.1 identifies both boldface Laver measurability assertions with σ-boundedness of ω^ω ∩ L[r] for every r. In eventual domination, a countable collection of bounds gives one eventual bound by diagonal maximum. Their Theorem 5.2 and §8 give the Cohen and random existence characterizations at the boldface Δ¹₂ level. Proposition 6 supplies the Laver hypothesis and fails the two other hypotheses, so each corresponding regularity assertion fails.

**Consequence:** W₁ passes Corollary 9 items 1, 2 and 4. For item 4, ω₁ preservation from L gives the equality uniformly for L ⊆ L[r] ⊆ W₁.

**Confidence:** High for the direct arguments and the stated regularity equivalences. The standard Laver-property preservation theorem was used, not reproved.

## Item 3: Scope of the decoding obstruction (§8f)

**Verdict:** FIX

**Where:** §8f, “Local codings cannot prove (Code).”

**Finding:** For a specified constructible g and a comparison of the displayed form, prune above the stem so that each successor of a node ending in w exceeds g(w). More uniformly, arrange an increasing branch and impose the bound h(w) at such nodes, with h in L[a] eventually dominating every g in L. Each fixed g is then beaten on every branch after finitely many positions. This controls consecutive-value threshold tests. A decoder reading finitely many values may use different tests or select its reading positions adaptively. The note supplies no reduction of all such decoders to these thresholds, nor a theorem classifying the ways a real can belong to L[ℓ].

**Fix:** State the obstruction for the displayed threshold family and specify eventual behavior. Replace the local/global dichotomy with a statement that this coding method leaves (Code) unresolved.

**Consequence:** Neither (Code) nor its negation follows. Proposition 7 and the conditional use of R_Lav are unaffected.

**Confidence:** High, by direct pruning and inspection of the quantified claim.

## Item 4: Gate complexity and the Sacks product (§§8c, 8f)

**Verdict:** HOLDS (4a–4b)

**Where:** The displays defining σ_dom and σ_unb and the explanation of Corollary 9 item 3.

**Finding (4a):** Membership in L[r] is Σ¹₂(r). For either candidate real u, both eventual domination of every L[r] function and failure to be eventually bounded by any L[r] function have the form ∀f (f ∈ L[r] implies an arithmetic relation in u and f), hence are Π¹₂. Conjoining the Π¹₂ property with the Σ¹₂ membership u ∈ L[r ⊕ x] and existentially quantifying u gives a Σ¹₃ presentation. The leading universal real quantifiers give Π¹₄. This is an upper bound on complexity.

**Finding (4b):** Khomskii's Lemma 5.5 gives bounding for the countable-support product, not merely an iteration. If a product-generic filter exists in W₁, projection to one coordinate yields an ordinary Sacks-generic real x over L[r]. Then x is new and L[r ⊕ x] sits inside the bounding extension, so contains no function unbounded over L[r]. This contradicts σ_unb, and σ_dom implies σ_unb by applying domination to f+1 for each f in L[r]. One can also code the whole countable generic sequence into one real and apply product bounding directly. The gate is sufficient. No converse from absence of such generics is proved.

**Consequence:** Proving either gate in W₁ would check item 3 of Corollary 9. The overall gate remains open.

**Confidence:** High, using the exact product result and the direct quantifier count.

## Item 5: The conjectures (§8a)

**Verdict:** FIX (5a) / HOLDS (5b)

**Where:** §8a, “With a real parameter it fails at once” and “R′ follows.”

**Finding (5a):** L[ℓ] with ℓ Laver over L is a model of the Π¹₃(ℓ) sentence ∀x (x ∈ L[ℓ]), and that sentence entails CH because all reals are the reals of L[ℓ]. Ground L reals are meagre in that model, so this refutes the proposed parameter-allowing implication. The sentence by itself does not entail that meagreness. For example L with a constructible parameter satisfies the sentence and its reals are nonmeagre. The countermodel already suffices to refute the implication.

**Fix:** Say that meagreness holds in the countermodel, or conjoin “ℓ dominates ω^ω ∩ L” to the sentence. The added conjunct is Π¹₂(ℓ), so the resulting sentence remains Π¹₃(ℓ) and does entail the stated meagreness.

**Finding (5b):** The #54 conjecture, if established for the intended Π¹₃ class, supplies ∃r (ℝ ⊆ L[r]) under the same hypotheses. This implies the disjunction in R′ immediately.

**Consequence:** The parameterized counterexample does not settle the lightface question. R′ stays conditional on #54 or a separate argument.

**Confidence:** High, by the model and the immediate implication.

## Item 6: Laver absoluteness and the tail (§8d)

**Verdict:** HOLDS (6a) / FIX (6b)

**Where:** §8d, “W₁ and W₂ both satisfy” and the paragraph beginning “That is not yet.”

**Finding (6a):** Ikegami lists Laver among the strongly arboreal forcings. Laver is proper. Theorem 4.1 therefore applies to W₁ once the boldface Δ¹₂(Laver) assertion is supplied by Brendle–Löwe Theorem 4.1 and Proposition 6. This gives one-step Σ¹₃ elementarity with ground real parameters. The same domination premise holds at the endpoint W₂: the proper stage-absorption argument works at its uncountable cofinality, and each absorbed parameter has a later Laver stage.

**Finding (6b):** The implication applies at a successor only when its own ground meets the hypothesis. The step from W₁ to stage ω₁+1 is covered. Stage ω₁+1 is the first post-W₁ ground at which absorption into a strictly earlier stage no longer handles every parameter, so the next successor comparison is not supplied by that reasoning. Other later successor grounds may also need separate arguments. At a limit of uncountable cofinality, each real witness appears before the limit by the same properness argument, and Shoenfield transfers its Π¹₂ matrix. Thus a coherent chain of earlier Σ¹₃ agreements passes to such a limit. Countable-cofinality limits can add reals not present at any earlier stage and require a separate argument.

**Fix:** Describe ω₁+1 as the first intermediate ground needing an additional domination check, not a complete reduction for every later successor stage. State the distinction between uncountable-cofinality witness capture and countable-cofinality limits.

**Consequence:** The one-step theorem holds. The asserted comparison W₁ ≡_{Σ¹₃} W₂ remains open.

**Confidence:** High for the one-step theorem and the uncountable-cofinality capture argument. No tail absoluteness is inferred.

## Item X: Cross-check with PR #54 (§8f)

**Verdict:** HOLDS

**Where:** The final cross-reference and J1 status update.

**Finding:** W₁ satisfies H by Proposition 6. Theorem 41 of #54 also requires M_λ (or an adequate replacement positivity premise), and J4 checked the implication with a correction to the containment step. H alone does not yield the countable-stage Sacks elementarity asserted downstream. If the full chain were proved for W₁, its Π¹₃ theory could not yield CH under the conjecture, so the “live candidate” designation is consistent with the stated unresolved proof. The Sacks-product gate is only a necessary test for a CH-implying Π¹₃ theory, even if it is eventually passed.

**Consequence:** The current cross-reference accurately leaves W₁ unexcluded. Neither the review nor the Laver one-step theorem supplies the missing #54 premise or a separating sentence for W₁.

**Confidence:** High for the dependency comparison. The repaired fusion theorem was not audited here.

## Outside the brief

No additional result was audited.
