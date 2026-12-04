# Codex report J6: PR #58, Feferman's definiteness cutoffs

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J6
- PR: #58   Route to: the thread that owns PR #58
- Note: large-numbers/LADDER-WITHOUT-COMPLETED-INFINITY.md at commit 57fc526e4560d59fd6888cec55d186ba3cf79172
- Brief: large-numbers/reviews/LADDER-WITHOUT-COMPLETED-INFINITY-REFEREE-BRIEF.md, items 1–4 at the same commit
- Date: 2026-11-30
- Sources actually read: the note's definition of the iterated-jump rungs and §9, the assigned brief, and the queue at the pinned main revision before claiming J6. [Rathjen, arXiv:1405.4481v1](https://arxiv.org/pdf/1405.4481), Definitions 2.1 and 2.4, Remarks 2.2 and 2.5, Proposition 2.3, Proposition 3.2, Lemma 4.2, Definition 5.1, Theorem 5.2 and §6. [Feferman, On the strength of some semi-constructive theories](https://math.stanford.edu/~feferman/papers/SemiConstr.pdf), Theorem 5, especially part I. [Chan, The countable admissible ordinal equivalence relation](https://williamchan-math.github.io/papers/countable_admissible_ordinal_equivalence_relation.pdf), Propositions 3.2 and 3.4 and Theorem 3.3. [Ferreira, A new computation of the Σ-ordinal of KPω](https://webpages.ciencias.ulisboa.pt/~fjferreira/KPw_functional.pdf), §1 on the ordinal comparison. [Tharp, A quasi-intuitionistic set theory](https://doi.org/10.2307/2269954), bibliographic record and extract only. The finite-level SCS soundness argument below is reconstructed directly from Rathjen's finite-level application and realizability clauses.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| 1a | SCS axioms in admissible levels | HOLDS | Use Σ₁ collection for the executed witnesses, and the index recursion theorem for set induction. |
| 1b | Uniform realizer | HOLDS | Rathjen's finite-level application is uniform and every admissible level with infinity satisfies its ordinal hypothesis. |
| 1c | Bounded truth | HOLDS | Each bounded formula has a uniform truth-to-realizer procedure. |
| 2a | Harrison witnesses | HOLDS | The first admissible sees no descending real, while the next contains a hyperjump that computes one. |
| 2b | Negation and ∃ with bounded matrix | HOLDS | Both follow from the clauses and bounded truth. |
| 2c | Tag persistence | HOLDS | The same index, predicate and arguments persist across the two levels. |
| 3a | Arithmetic naming | HOLDS | All number quantifiers are bounded by ω. |
| 3b | Iterated-jump presentations | FIX | Use an explicit KP proof of existence for the chosen coded hierarchy, and qualify the ordinal comparison. |
| 4a | Bounded second-order translation in T | HOLDS | The two sorts are bounded by ω and the set of reals. |
| 4b | CH naming and third-order indefiniteness | HOLDS | Naming 1 is equivalent to Rathjen's CH intuitionistically. |
| 4c | Rathjen Remark 2.5 | HOLDS | It explicitly gives the inclusion of classical second-order arithmetic. |

## Item 1: Hypothesis (H) (§9)

**Verdict:** HOLDS (1a–1c)

**Where:** §9, the paragraph starting “Hypothesis (H). The realizability theorem for SCS”.

**Finding (1a):** Set M = Lα satisfying KP with infinity. Use Rathjen's Definition 5.1 with the universe and application both interpreted in M, and with the constructibility predicate empty. The core calculation for collection or choice starts with the realizer p of the premise. On any x∈a, execute p at x (and discharge its bounded membership premise if using the unbounded expansion). The existential clause returns a witness yₓ and a realizer rₓ. The evaluated application graph is Σ₁ over M, regardless of the complexity of the realized formula. Σ₁ collection on a bounds the computation certificates, and bounded separation from the collected certificates gives the graph x↦(yₓ,rₓ). This is a Σ₁ construction of the graph, since its correctness can be certified by a set of computation traces. For AC_Set, take f(x)=yₓ and read the associated rₓ at x. For strong collection take b=ran(f). The forwards realizer reads the pair for x, and the reverse realizer finds the constructibly least x∈a for a given y in b with f(x)=y and reads its rₓ. Bounded collection follows by discarding the reverse direction and restricting the formula, or by its own instance of this construction.

For set induction take a realizer p for the induction step. The application recursion theorem yields an index q such that q(x) applies the implication realizer p(x) to the index that, when given y∈x, runs q(y). Creating that index uses S-m-n and need not call q on any y yet. External induction on membership establishes definedness and correctness of q(x) for all x in M. This is an index fixed point, not a required internal set of all outputs. For MP, if a double-negation realizer exists then a witness to the bounded formula exists in M by (1c) and the negation clause. Search for the least such witness with Rathjen's application and attach its bounded-formula realizer. For Δ₀-LEM run the bounded truth test. For BOS first evaluate the premise on a and collect the output tags with their payloads. A bounded search in the graph either produces a negative instance and its payload or an index returning the positive payload at every x. Alternatively derive Δ₀-LEM and BOS from AC_Set as in Rathjen's Proposition 2.3. Pair, union, bounded separation and infinity use their admissible witnesses and the bounded truth procedures, and extensionality uses that a realized membership equivalence forces actual equality. The least-inductive-set formulation of infinity introduces a universal test on candidate sets, whose conclusion is realized by the bounded inclusion procedure on each candidate.

**Finding (1b):** Rathjen's §4 explicitly provides the necessary finite-level machinery, though his Theorem 5.2 itself concerns T in full L[A]. An admissible α with infinity is a limit of limits above ω: for each ξ<α, admissible closure gives the ordinal ξ+ω below α. Lemma 4.2(i) gives a single Σ₁ definition of application at all these levels. Its proof and Proposition 3.2 supply the canonical well-order search needed above, and the paragraph after Lemma 4.2 gives S-m-n and the recursion theorem for this application. The usual intuitionistic proof rules compose the indices by these operations. For instance implication introduction leaves an index accepting the antecedent realizer and universal introduction leaves an index accepting the set argument. All operations used to compile a fixed derivation depend on its finite syntax and carry any set parameters as inputs, so one hereditarily finite program index suffices for every such α. Strong collection is derivable in SCS (Rathjen Remark 2.2), and the direct construction above also handles it. Tharp's full proof was unavailable from the source checked and was not used.

**Finding (1c):** By induction on a fixed bounded formula, its bounded truth test is uniform in M. For true atoms use a trivial realizer. For conjunction and disjunction combine realizers with the appropriate tag. For a true classical implication, either the antecedent has no realizer, or return a realizer of the true consequent. For bounded existence pick the least witness and attach its realizer. For bounded universality return an index that computes the instance realizer on elements of the bound, with the membership implication vacuous elsewhere. The converse follows at each step, in particular by using the induction's truth-to-realizer direction on a true antecedent in the implication case.

**Consequence:** This gives (H) for the note's SCS with infinity by a paper argument. Cite it as a finite-level proof using Rathjen's §4, rather than a direct instance of Theorem 5.2 about T.

**Confidence:** High in the uniform application and bounded truth. High in the axiom argument using exactly the finite-level application, admissible collection and external soundness.

## Item 2: Theorem 7(2), Harrison argument (§9)

**Verdict:** HOLDS (2a–2c)

**Where:** §9, the proof starting “(2) Intuitionistically”.

**Finding (2a):** Put α=ω₁^CK and let β be the next admissible ordinal. The reals of Lα are HYP, so the recursive Harrison order has no descending sequence in Lα. For a natural number coding a node, the assertion that its strict initial segment is well-founded is Π¹₁, by quantifying over descending reals. Kleene's O computes this predicate. One can see O∈Lβ by writing it as recursive well-foundedness, equivalently existence of an ordinal ranking for the recursive tree or order within Lα for the standard well-order-index version of the hyperjump. In the recursive well-order-index version this is because a genuine recursive well-order has type below α, and its collapse exists in Lα: external induction along the true well-order builds the unique collapse on each principal initial segment. At each step admissible Σ₁ collection gathers the already existing smaller collapses using their bounded verification predicate. Their coherent union gives the next collapse, and a final collection over the recursive field gives the whole collapse. This uses external well-foundedness, so it cannot collapse the Harrison pseudo-order. A bounded definition over the set Lα in Lβ therefore gives the Π¹₁-complete real of recursive well-order indices, which suffices in place of O. Choose the least natural node outside the well-founded part and repeatedly choose the least natural predecessor outside that part. Each choice exists or the previous node would be in the well-founded part. The resulting descending real is computable from the hyperjump and hence belongs to Lβ.

**Finding (2b):** Falsity has no realizer, so every index realizes ¬ψ when ψ has no realizer, and none does when ψ has one. A realizer for ∃x δ has a genuine witness in its first component, and (1c) provides the realizer for the converse. Express P using a real coding the descending sequence and a bounded matrix in ω. The arithmetic description of the fixed recursive relation is bounded by ω too.

**Finding (2c):** The fixed parameters are the same at both levels, including ω if it is passed explicitly. The predicate is empty at both levels and the derivation fixes the same index. By Lemma 4.2(iv), the first output is preserved in the second level. The projection to its disjunction tag therefore agrees although the realizability of the two alternatives reverses. Uniqueness in “φ names 1” follows outright from the equality conjunct, giving the required intuitionistic equivalence to ¬P.

**Consequence:** With the proof in item 1 supplied, the proposed Π¹₁ indefiniteness example goes through for SCS. It concerns a naming sentence, without any separate maximal-record indefiniteness claim.

**Confidence:** High, from Harrison's pseudo-well-order and the explicit persistence lemma.

## Item 3: Theorem 7(1), arithmetic and iterated jumps (§9)

**Verdict:** HOLDS (3a) / FIX (3b)

**Where:** §9, the paragraph starting “(1) In SCS the set ω is available”, and the following cutoff table.

**Finding (3a):** Each fixed arithmetic formula needs only number quantifiers. With ω as a set, the interpretation is equivalent to a bounded formula. A fixed arithmetic naming sentence, including its uniqueness test over natural numbers, therefore has excluded middle.

**Finding (3b):** Feferman's Theorem 5(I) proves the needed negative interpretation, which is a stronger and more specific input than equality of proof-theoretic strength. Given a KP proof of ∃H δ(H) with bounded δ, the interpretation gives SCS ⊢ ¬¬∃H δ(H), since the negative translation of bounded δ is equivalent to δ under Δ₀-LEM. Markov's principle removes the double negation. A coded jump hierarchy on a specified arithmetic order uses a set of pairs of naturals, with its column-by-column jump and limit-join clauses arithmetic in the code and order. With coding witnesses packaged if necessary, its existence has that form. A choice of unique hierarchy that is provably available gives the asserted bounded naming interpretation. More generally the conditional naming assertion with any specified available H as parameter is immediate. An external statement that an arbitrary presentation has order type below Bachmann–Howard does not furnish the KP proof for that presentation. The note specifies neither a notation system and its certified segment-by-segment recursion nor a proof covering all its stated presentations. The ordinal source checked gives an ordinal comparison, rather than that missing presentation-specific theorem.

**Fix (3b):** Replace the blanket sentence by: “For a fixed coded order on which KP proves existence of the stated jump hierarchy by a Σ₁ theorem, SCS also proves existence of the hierarchy, by Feferman's negative interpretation and MP. In particular, this applies to any presentation equipped with a KP proof of the required well-founded recursion. With the hierarchy supplied, the resulting oracle naming statements are bounded in it and ω.” State/prove uniqueness as needed when eliminating the oracle parameter from the sentence. Qualify the table and the subsequent Bachmann–Howard comparison with this presentation condition. To keep an exact coverage claim about an ordinal notation system, specify the system and show that its individual segments have the needed KP proofs. A single induction argument for arbitrary true external indices does not follow from the ordinal equality.

**Consequence:** Arithmetic definiteness and the Π¹₁ example survive. Exact coverage of the iterated-jump ladder is a separate claim that needs the indicated notation work.

**Confidence:** High in the transfer for bounded-matrix existence and the scope of what it establishes. This review did not verify exact coverage for a chosen notation system.

## Item 4: Theorem 6, third order in T (§9)

**Verdict:** HOLDS (4a–4c)

**Where:** §9, Theorem 6 and the proof starting “(1) In T the quantifiers”.

**Finding (4a):** Use Rathjen's subset-of-ω presentation of the set of reals. Number variables range over ω and second-order variables over that set. Compositional translation, including the uniqueness test over ω, yields bounded formulas with those parameters. Bounded excluded middle transfers through the translation and the theory proves the existence of the sets used as bounds.

**Finding (4b):** Use CH in Rathjen's Definition 2.4 discussion, namely the stated surjection condition for nonempty subsets x of the real set. Sets of reals and surjection graphs are representable by third-order variables, using fixed real pairing and coding of naturals, with their necessary function conditions expressible at that order. Intuitionistically χ(1) is equivalent to CH by 1≠0, and under CH its uniqueness at 1 is immediate. Thus “χ names 1” is equivalent to CH in T, and excluded middle for the naming sentence would give Rathjen's rejected excluded middle for CH. The same reduction applies to the corresponding set-theoretic naming predicate. No claim about the numeral token count was checked here.

**Finding (4c):** Remark 2.5 explicitly states the quoted inclusion. Its comparison also places T below Zermelo set theory with choice. The relevant inclusion and Definition 2.4 suffice here.

**Consequence:** The line in the stated hierarchy of naming relations is at third order in T. This does not require (H).

**Confidence:** High, from the bounded translation, direct intuitionistic reduction and Rathjen's §6 conclusion.

## Outside the brief

**Verdict:** FIX

**Where:** §9, the “Reading” sentence saying definiteness occurs exactly when the quantifiers range over a set of the theory.

**Finding:** Boundedness is a sufficient criterion. It is not an exact syntactic characterization; for example ∀x (x=x) is definite even with an unbounded quantifier.

**Fix:** Say that bounding the quantifiers establishes definiteness for the lower rungs here, and that Theorems 6 and 7 provide specific indefinite examples at the stated higher rungs.

**Consequence:** The hierarchy claims above are unaffected.

**Confidence:** High, by the trivial unbounded theorem.
