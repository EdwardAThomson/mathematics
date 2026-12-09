# Codex report J3: PR #52, Freiling's darts and inaccessibility to reals

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J3
- PR: #52   Route to: the thread that owns PR #52
- Note: large-numbers/FREILING-DARTS-AS-NAMING.md at commit 7fff1887efcb5b0398a504e2300b221be75b5b36 (blob 7f5df6eaa170000cc764c5ed7463ade0bbe76db9)
- Brief: large-numbers/reviews/FREILING-Q-REFEREE-BRIEF.md, items 10, 9, 8, 11, at the same commit (blob 840a2907cd77568a85e5b47338f88be662904809)
- Date: 2026-11-30
- Sources actually read: the pinned note, §§8, 8d and 8g as needed for definitions and dependencies, and §§8l–8p for the assigned results. The queue was read on the rolling branch at 25200bcdfb70493dd0c9e7e86d4ffbe4d9c4c0a6 before claiming J3. External sources read in the relevant passages: [Hamkins–Löwe, *The Modal Logic of Forcing*, p. 1814 before Theorem 30](https://www.ams.org/tran/2008-360-04/S0002-9947-07-04297-3/S0002-9947-07-04297-3.pdf#page=22), [Goldberg–Hathaway v2, Theorem 2.7 and Remark 2.8](https://arxiv.org/html/2505.01393v2#Thmtheorem2.7), [Goldberg, *The Ultrapower Axiom*, Definition 6.2.6 and Theorem 6.2.7, pp. 159–160](https://math.berkeley.edu/~goldberg/Papers/UABook.pdf#page=164), [Kanovei–Lyubetsky, arXiv:1408.3901v2, Corollary 6.5 and §7](https://arxiv.org/pdf/1408.3901v2#page=9), and [Solovay (1970), I.3.5 and I.4.1](https://people.math.wisc.edu/~awmille1/old/m873-03/solovay.pdf#page=19). Product forcing and nice-name arguments were reconstructed below from standard forcing facts. The note's Jech lemma numbers were not independently verified.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 10a | Theorem 29 | HOLDS | The countability argument gives the uniform inequality in every real parameter, which yields strong inaccessibility in each L[r]. |
| 10b | Corollary 30 | FIX | Show that the resulting definable well-order has type ω₁. Qualify the model list, since the Kanovei–Lyubetsky example itself fails global CODE. |
| 9a | Propositions 26 and 28, countability | HOLDS | The reals of each relevant ground and first Cohen extension are externally countable. |
| 9b | Propositions 26 and 28, product genericity | HOLDS | Sequential choice gives a product-generic pair without any Baire-property hypothesis on the target set. |
| 9c | Propositions 26 and 28, intersection and contradiction | HOLDS | Mutually Cohen extensions intersect in the ground, so degree comparability contradicts the choice of both points. |
| 9d | Corollary 27 | HOLDS | The generated extension is uniformly definable and the canonical OD(a,y) choice gives the stated function. |
| 8 | Lemma 24 | HOLDS | The equality uses the full ordinal-coded membership filter. |
| 11 | Question V | NOT CHECKED | The plain Lévy-collapse example and the implication from case 2 check out. The general comeager strict-inclusion question stays open in this review. |

## Item 10: Theorem 29 and Corollary 30 (§8o)

**Verdict:** HOLDS (10a) / FIX (10b)

**Where:** §8o, the paragraphs beginning “Theorem 29 (a counterexample needs an inaccessible)” and “Corollary 30.”

**Finding (10a):** Put κ = ω₁ of V. For any x, CODE(a ⊕ x) gives f(t) ⊆ Iₐ(x) whenever t ∈ Iₐ(x), since f(t) is countable and OD(a,x). Under the theorem's no-global-real-parameter hypothesis, choose u outside Iₐ(x). The anti-dart condition gives Iₐ(x) ⊆ f(u). This proves the needed countability directly. Only this part of the Theorem 17 reduction is needed. Joining x and a as in the note, L[x] ⊆ L[a,x] ⊆ HODₐ,ₓ, and ω₁^L[x] < κ follows because L[x] has an injection from its ω₁ into its reals.

The criterion uses the inequality for **all** real parameters. To see the strong-limit step directly, fix r and an infinite α < κ. Take a real w coding a well-order of ω of type α in V. Thus α < ω₁^L[r,w] < κ. The ordinal ω₁^L[r,w] is a cardinal in L[r], since a bijection with a smaller ordinal in L[r] would persist in L[r,w]. So the L[r]-cardinals below κ are unbounded in κ. The cardinal κ is regular in L[r] because a cofinal map of smaller order type in L[r] would also be in V. By GCH in L[r], this regular limit cardinal is strongly inaccessible there. Taking r constructible gives the consistency implication through the inner model L. This verifies the recalled criterion independently of the Jech pinpoint.

**Finding (10b):** If ω₁^L[r] = κ, then Iₐ(r) is uncountable. The same absorption argument forces Iₐ(r) = ℝ. The definition of Q in §8 requires a well-order of **type** ω₁. An arbitrary canonical OD(a,r) well-order need not already have that type. A short internal-CH argument supplies the type without assuming that a witness to CH survives into an arbitrary inner model.

The worked Kanovei–Lyubetsky model satisfies the ω₁ equality by ccc (Corollary 6.5), but its countable OD set with no OD members (end of §7) violates CODE at the empty parameter. It satisfies the OD(real) version of Q independently because the sequence of coordinate reals is coded by one real b and the whole model is L[b]. Arbitrary ω₁-preserving forcing extensions in the model list meet the cardinal premise. An application of Corollary 30 to them still requires CODE. The family labels “Jensen-type” and “Sacks-type” should be limited here to models known to preserve the relevant ω₁.

**Fix (10b):** After Iₐ(r) = ℝ, work in N = HODₐ,ᵣ. It contains f because f is OD(a), all the reals belong to N, and all entries in the transitive closure of its graph are hereditarily OD(a,r). Every nonempty countable f(t) has a sequence listing it coded by a real in V. That real is in N and the decoded sequence and its range agree there, so N sees that f(t) is countable. With all reals present, the anti-dart property holds in N. Apply the elementary Freiling implication inside N: if there were more than ℵ₁ reals, choose a set S of ℵ₁ of them and a point outside S and the union of its f-values, contradicting countability of the f-value of that point. Hence N satisfies CH. Also ω₁^N = κ since N and V have the same real codes of countable well-orders. A bijection from κ onto its reals in N gives the desired OD(a,r) order of type κ. Label the examples by which premises they satisfy and present the Kanovei–Lyubetsky example as a separate V = L[b] argument.

**Consequence:** Theorem 29 and the inaccessible-cardinal lower bound stand. Corollary 30 yields the OD(real) conclusion with the fix. It makes no projective complexity claim. Neither statement needs the Cohen or Vopěnka arguments in items 9 and 8.

**Confidence:** High. The argument uses the countability consequence of CODE and ambient regularity. The example's failure of CODE is explicit in the source.

## Item 9: Propositions 26 and 28 and Corollary 27 (§§8m–8n)

**Verdict:** HOLDS (9a–9d)

**Where:** §8m, the proof beginning “Suppose T is not meager” and the Corollary 27 proof beginning “H[y] is a class definable”; §8n, “Repeat the proof of Proposition 26 with M_z in place of H.”

**Finding (9a):** With M = HODₐ,ᶻ, its reals are Iₐ(z), countable in V by case 2. All its dense subsets of the countable Cohen forcing are encoded in those reals, since its poset is 2^{<ω} and has the canonical enumeration in M. The Cohen reals over M thus form a comeager set in V. For x chosen from that set, x is outside M, so totality gives z ∈ Iₐ(x). Any member of M is then hereditarily OD(a,x). The generic filter on finite strings is computed from x in HODₐ,ₓ, and evaluations of M-names lie in that inner model. Hence M[x] ⊆ HODₐ,ₓ, giving countably many reals in V. Independently, each real of M[x] is the evaluation of a nice Cohen name coded by a real of M. Proposition 26 uses the same argument with M = HODₐ.

**Finding (9b):** A nonmeager set meets every comeager set, regardless of its Baire property. First pick x in the target set Cohen over M and then y in the same set Cohen over M[x]. The Cohen poset computed in M[x] is the same poset, so the iteration is equivalent to the product. Directly, for a dense D in the product in M, the set of q for which some p ⊆ x has (p,q) ∈ D is dense in M[x]. For each q₀ this follows by letting x meet the dense set of p with some extension q ≤ q₀ satisfying (p,q) ∈ D. Genericity of y then meets D.

**Finding (9c):** For a common set of ordinals A in M[x] and M[y], choose names for A on each factor and a product condition (p,q) in the generic forcing those lifted names equal, both subsets of an ordinal λ. For any α < λ, opposite decisions by two extensions of p are impossible, since an extension of q decides the right name's α-membership and can pair with either extension of p. Thus p decides every membership bit and A is in M by the forcing relation. This gives equality of the inner models' intersection with M: if there were a common non-ground set, take one of minimal rank, so its elements are in some V_β^M. A ground-model well-order of V_β^M then codes it by a common set of ordinals. The two Cohen reals are outside M. If x and y both lie in the target set, their degree comparability puts one in both extensions and yields the contradiction in the note.

**Finding (9d):** One can define the generated model uniformly from a and y by using the coded algebra B of Lemma 24 and the least complete subalgebra C computed in H = HODₐ generated by the Boolean values of “n ∈ y.” The filter G_y ∩ C is determined by y: close those generators under complements and H-indexed joins by the canonical stage-by-stage construction in H. A ground-indexed join belongs to a generic ultrafilter iff one of the joined terms does, since the generic meets a ground-model maximal antichain refining the join and its complement. So every inner ZFC model containing H and y can reconstruct G_y ∩ C from y using the ground stage construction. Conversely, those initial Boolean values recover y from the restricted filter. Thus H[y] = H[G_y ∩ C], uniformly in y. On the comeager set of Cohen reals over H, ordinary Cohen-name evaluation already gives a simpler uniform definition sufficient for Corollary 27. The OD(a,y) well-order via least ordinal definition codes then gives an OD(a) selector.

**Consequence:** The comeager set of witnesses to strict inclusion in case 2, the relative version for each fixed z, and the uniform real-valued selector stand. These implications do not supply a universe realizing case 2.

**Confidence:** High. The proof uses countability in V and first-factor/second-factor genericity in the specified inner models.

## Item 8: Lemma 24 (§8l)

**Verdict:** HOLDS

**Where:** §8l, “Vopěnka reformulation,” especially “Lemma 24” and its two inclusions.

**Finding:** Use the canonical OD(a) enumeration π of the OD(a) subsets of 2^ω and transport the algebra to ordinal codes in H = HODₐ. The literal subsets of reals need not be in H. If a maximal antichain of codes is in H, the union of its decoded sets is OD(a) and equals 2^ω. Otherwise its nonempty complement provides a condition incompatible with the whole antichain. Therefore G_y, the codes whose decoded sets contain y, meets each such antichain. It is a set of ordinals in HODₐ,ᵧ, giving H[G_y] ⊆ HODₐ,ᵧ.

For the converse, take an OD(a,y) subset A of an ordinal λ. Use a fixed defining formula and its fixed ordinal parameters to form the OD(a) section for each ξ < λ. In H the *codes* of these sections form a sequence; include the zero code for empty sections. Membership in G_y recovers A. Every set in HODₐ,ᵧ has an OD(a,y) ordinal code of its well-founded extensional membership relation with a distinguished point, obtained by well-ordering its transitive closure in HODₐ,ᵧ. Decode in the extension by transitive collapse. This proves the stated equality with the full filter. Goldberg's Theorem 6.2.7 gives precisely this equality for HOD with no a parameter. The coding proof above relativizes it to a. Goldberg–Hathaway Theorem 2.7 and Remark 2.8 state the genericity form.

**Consequence:** Lemma 24 justifies the last clause of Proposition 26 and the filter reformulation. It does not identify H[G_y] with the smallest extension H[y].

**Confidence:** High. The code-level proof checks genericity and both inclusions.

## Item 11: Question V (§8p)

**Verdict:** NOT CHECKED

**Where:** §8p, “The precise open item,” and the model comparison immediately after Corollary 30 in §8o.

**Finding:** No answer or reference resolving the specified comeager strict-inclusion question in ZFC with ω₁ inaccessible to reals was located. In the full ZFC extension L[G] by the Lévy collapse below an inaccessible, the equality claimed in the note checks out. Apply Solovay I.4.1 to a ⊕ y. The full extension is an ordinal-definable homogeneous collapse extension of L[a,y]. Homogeneity puts the OD(a,y) sets of ordinals in L[a,y], and ordinal codes give HODₐ,ᵧ = L[a,y]. The same argument with a alone gives HODₐ = L[a], so HODₐ[y] = L[a,y] as well. This verifies the plain collapse case. The sentence suggesting that every positive example needs added rigid forcing only describes a possible construction route, since the plain-collapse calculation covers one model family.

**Consequence:** A general negative answer would exclude case 2 under CODE by Proposition 26, once Theorem 29 restricts the ambient ω₁. A positive answer alone would not produce an anti-dart function or prove failure of Q.

**Confidence:** High for the plain-collapse calculation and the stated implication. No verdict on the general question.

## Outside the brief

**Verdict:** FAILS

**Where:** §8l, Corollary 25, the second bullet beginning “it is impossible as soon as some pair has (G_y, G_y') generic.”

**Finding:** Full B has atoms. Mutual genericity for the full product does not imply that both filters are new, so existence of a pair generic in this sense gives no contradiction to comparability.

**Counterexample:** Take any two distinct OD(a) reals, for example the all-zero and all-one binary sequences. Each singleton is an atom with a code in H, and the two principal filters on those atoms form a product-generic pair over H. Every dense set of the product contains the pair of atoms, because this product condition has no proper nonzero strengthening. Both filters already belong to H, hence to each other's extensions. This breaks the claimed inference, including in any hypothetical case-2 universe.

**Consequence:** For the product route, require both reals to be outside H, or work below the OD(a) condition consisting of non-OD(a) reals. The relative algebra there has no atoms, since a cylinder can split any condition containing two distinct reals and a singleton condition would make its point OD(a). Existence of a product-generic pair in that restricted algebra needs its own argument. Lemma 24 and Propositions 26 and 28 are unaffected, because their use of Cohen forcing ensures both reals are new.

**Confidence:** High. The two singleton atoms show precisely why the full-product criterion is insufficient.
