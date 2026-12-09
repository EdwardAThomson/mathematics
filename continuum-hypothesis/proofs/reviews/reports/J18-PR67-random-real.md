# Codex report J18: PR #67, one random real and nameable ultrafilters

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J18
- PR: #67   Route to: the thread that owns PR #67
- Note: large-numbers/RANDOM-REAL-AND-ULTRAFILTERS.md at commit fb04f71fdf4009c630e24b867f09ae38ea477476
- Brief: large-numbers/reviews/RANDOM-REAL-REFEREE-BRIEF.md, items 1–6
- Date: 2026-12-03
- Sources actually read: the pinned note; LAVER-COMPLEMENTATION.md Thm 5; merged J21 report Item 8; [Schilhan, *Coanalytic ultrafilter bases*, Thms 1.1, 6.2–6.3 and Cor 6.4](https://arxiv.org/pdf/1912.09138); [Fremlin, *Measure Theory*, Vol. 5, §§551Q, 552C, 556F–G, 556K](https://www1.essex.ac.uk/maths/people/fremlin/chap55.pdf). The Maharam classification of separable atomless probability algebras is used as a standard fact.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 1 | Finite-flip 0–1 law | HOLDS | Cylinder independence extends to the completed Borel sigma-algebra. |
| 2 | Theorem 1 | FIX | C ⊆ B uses Π¹₂ absoluteness; B ⊆ C ∪ N uses Π¹₁. |
| 3 | Theorem 2 | FIX | The proof holds, and Schilhan's Theorem 6.2 already implies the conclusion. |
| 4 | Proposition 3 | HOLDS | The splitting null tests are coded in the ground. |
| 5 | Proposition 4 | FIX | Specify ground coordinates and discharge the quotient premise via Fremlin 556K. |
| 6 | Corollary 5 and Remark 6 | HOLDS | Bounding, direct domination splitting and the parity transform give the stated consequences. |

## Item 1: finite-flip 0–1 law (§0)

**Verdict:** HOLDS  
**Where:** “Lemma 0 (0–1 law for flip-invariant sets).”  
**Finding:** The measure μ(C∩D) agrees with μ(C)μ(D) on the finite-cylinder π-system by finite flips and equal cylinder weights. The π–λ theorem gives agreement on Borel sets. Passing to the completion is legitimate since both measures vanish on μ-null sets. Choose D=C and get μ(C)=μ(C)².  
**Consequence:** The test applies internally to the Borel Boolean representatives in Theorem 2.  
**Confidence:** High, by uniqueness of measures.

## Item 2: one random real kills Σ¹₂(a) definitions (§1)

**Verdict:** FIX  
**Where:** Theorem 1, Step 2, “The statements C ⊆ B and B ⊆ C ∪ N are Π¹₁.”  
**Finding:** The Shoenfield step transfers the actual chosen Σ¹₂ side to M[r]. Random ccc there gives the same ω₁ as M, so the countable witness lies inside an old countable-rank cut. The analytic approximation in M supplies C and N. The reverse containment B ⊆ C∪N is Π¹₁ in the codes. C ⊆ B generally requires a universal real followed by an existential analytic witness, hence is Π¹₂. The density-and-tail-flip calculation is valid: two subsets of the same cylinder with relative measure strictly above 1/2 meet in positive measure, and the two sets or their two complements have finite intersection. Schilhan Cor 6.4 gives the equivalent Δ¹₂(a) conclusion.  
**Fix:** Replace the joint Π¹₁ claim with “C ⊆ B is Π¹₂ and B ⊆ C ∪ N is Π¹₁ in the codes; both transfer by Shoenfield (or the appropriate lower-level absoluteness).”  
**Consequence:** No change to the result or to its ambient-universe scope.  
**Confidence:** High, from direct quantifier counts.

## Item 3: arbitrary ground-parameter definitions in one extension (§1)

**Verdict:** FIX  
**Where:** Theorem 2, §§(a)–(b), and the claim of novelty in the summary.  
**Finding:** The proof holds. Ground Borel representatives evaluate the forcing Boolean values at all M-random points, since the generic avoids the null symmetric differences. A positive alleged exceptional set can be used as a condition in an M-random extension; the same automorphism calculation then gives a contradiction there. No assumption of density of M-randoms in the particular ambient model is needed. The 0–1 law and the complement relation give respectively a 0-or-1 and a 1/2 measure for B if C is conull. Schilhan, *Coanalytic ultrafilter bases*, Theorem 6.2 already gives a stronger OD(M) splitting result for families with the free finite-intersection property, allowing a further ground-named forcing. Its trivial-further-forcing case gives Theorem 2.  
**Fix:** Credit Schilhan's Theorem 6.2 for the implication and describe the 0–1 proof as a separate proof.  
**Consequence:** The mathematical theorem remains available. The wording about prior art should change.  
**Confidence:** High, from the Boolean argument and source statement.

## Item 4: splitting every infinite ground set (§2)

**Verdict:** HOLDS  
**Where:** “Proposition 3 (no inner-model ultrafilter survives).”  
**Finding:** For each fixed infinite ground X, all but finitely many X-coordinates being fixed to either 0 or 1 is a ground-coded null Borel test. A nonprincipal ground ultrafilter would have to contain a ground base member almost on one side of the splitter if its generated filter decided the splitter. Neither side admits such a member. The surrounding discussion is about nonprincipal ultrafilters.  
**Consequence:** Random destroys ground nonprincipal generators even in a larger outer universe containing the random real.  
**Confidence:** High, by the explicit Borel null tests.

## Item 5: parameter census and random quotients (§2)

**Verdict:** FIX  
**Where:** Proposition 4(b) “More generally any s” and Proposition 4(c) “Conditional.”  
**Finding:** The even/odd case follows from the product-measure iteration, not the Cartesian product order on two ground random posets. More generally, if A is ground and coinfinite and s ∈ L[r↾A], then the other component is random over L[r↾A], hence over L[s]. No conclusion of this form follows just by allowing an unspecified read set of coordinates from the extension. The recollected quotient fact is correct. Fremlin 556K(b) gives a probability algebra after forcing with the closed subalgebra and 556F gives the forcing factorization. The countable metric density in the separable case can be seen as follows. For each old algebra element b, choose old finite-cylinder approximations b_n with μ(b△b_n)<2^(−2n). The quotient mass is the conditional expectation from 556K; the measure of the base events where the mass of b△b_n exceeds 2^(−n) is at most 2^(−n). Their limsup is null, so the subalgebra generic sees convergence. This holds for each old b, and quotient elements have old representatives by 556G(a). Thus the quotient is separable. The generic chooses the atomic or atomless part. On an atom the remaining forcing is trivial, hence L[s]=L[r]. On the atomless part the normalized separable probability algebra is fair-coin random forcing, furnishing a random real over L[s]. The corrected disintegration proof in the merged J21 report yields the same dichotomy.  
**Fix:** Say “any s in L[r↾A] for a ground coordinate set A with infinite complement.” Cite Fremlin 556F–G and 556K and use separability plus the atomic split, or point to the corrected disintegration route, to remove the conditional label on (c).  
**Consequence:** The parameter classification and the local random-extension test hold for all s ∈ L[r].  
**Confidence:** High, from the source theorem, quotient-denseness estimate and standard separable classification.

## Item 6: necessary conditions and the splitting lines (§§2–3)

**Verdict:** HOLDS  
**Where:** “Corollary 5” and “Remark 6.”  
**Finding:** Random is ω^ω-bounding (Fremlin §552C). A Cohen real computes an unbounded function over its ground, so a bounding extension contains no such real. Thus the two earlier necessary conditions for fixed ground a can hold in L[r] while Theorem 1 precludes a Δ¹₂(a) ultrafilter. For the domination construction, g_X(b_n) lies strictly beyond b_n and strictly below b_(n+1) for all sufficiently large n, so the alternating intervals split X. For the Silver line use Schilhan's parity-of-initial-ones transform. Given any ground infinite X and m, a Silver condition can choose a fresh free bit above m, then two points of X beyond that bit, using a further free bit between suitable points if needed. Decide finitely many bits so the parity takes both values at points of X above m. This is dense. An existing generating ultrafilter precludes a splitting real by the side decision, as noted. The later status of the splitting test is tracked by the newer reviewed sources.  
**Consequence:** The listed examples and the implication from a splitting witness to the failure of local ground generation are valid.  
**Confidence:** High, by the cited bounding result and finite-control arguments.

## Outside the brief

No additional result was audited.
