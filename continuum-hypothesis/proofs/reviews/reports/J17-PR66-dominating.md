# Codex report J17: PR #66, one dominating real and the interleaving dependency

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J17
- PR: #66   Route to: the thread that owns PR #66
- Note: large-numbers/DOMINATING-REAL-KILLS-ULTRAFILTERS.md at commit fb04f71fdf4009c630e24b867f09ae38ea477476
- Brief: large-numbers/reviews/DOMINATING-AND-LAVER-REFEREE-BRIEF.md, items 6–10 and J16 item 1 as a dependency
- Date: 2026-12-03
- Sources actually read: the pinned note and LAVER-COMPLEMENTATION.md §1 and Thm 2 Step 1; [Miller, *Hechler and Laver Trees*, Thm 3 and Lemmas 5–6](https://people.math.wisc.edu/~awmille1/res/hechler.pdf); [Brendle–Löwe, Thms 4.1 and 5.2](https://arxiv.org/pdf/math/9703203); [Schilhan, *Coanalytic ultrafilter bases*, Cor 6.4 and Thm 1.1](https://arxiv.org/pdf/1912.09138); [Ikegami, *Forcing absoluteness and regularity properties*, Example 2.5 and Thm 4.1](https://pure.uva.nl/ws/files/952518/156985_333912.pdf); [Geschke–Quickert, *On Sacks forcing and the Sacks property*, §§1 and 3.2](https://www.math.uni-hamburg.de/home/geschke/papers/OnSacks_main.pdf); [Halbeisen, Lemma 23.5](https://people.math.ethz.ch/~halorenz/publications/pdf/cst.pdf#page=427). Standard Shoenfield tree and Cohen forcing mechanics were also reconstructed below.

## Summary

| Item | Result | Verdict | One line |
|---|---|---|---|
| J16.1 | Laver interleaving dependency | HOLDS | Check both strict boundary orders and the finite stem correction. |
| 6 | Analytic Laver dichotomy | FIX | Totalize the blocking rule outside the rank-infinite cone. The rank and labels work. |
| 7 | Covering and dominating-real kill | HOLDS | Equal ω₁ makes every bounded-rank piece analytic with an old code. |
| 8 | Small-ω₁ and Cohen case | HOLDS | One Cohen generic and a tail flip give incompatible members on the same side. |
| 9 | Local Laver measurability | HOLDS | The successor-index tree isomorphism preserves Laver splitting. |
| 10 | Sanity cases and literature priority | NOT CHECKED | Standard cases check out. An exact earlier statement of the local theorem was not established. |

## Item J16.1: interleaving dependency (§1 of LAVER-COMPLEMENTATION)

**Verdict:** HOLDS  
**Where:** §1, “Lemma 1 (interleaving).”  
**Finding:** Each successor set is unbounded, so choose the next coordinate greater than every previously generated movable boundary and every stem boundary. The fresh boundary is strictly larger still. If the first movable index is odd, fill that index on both branches before beginning either schedule at even K. For the disjoint pair, the x-interval ends before the y-interval begins, and the y-interval ends before the next x-interval begins. This also handles the first block with no preceding y-gap. For the covering pair, each block has a_even < c_even < a_odd < c_odd, and the next a_even is below that c_odd. These intervals cover a tail. Stem contributions only alter a finite prefix. A free ultrafilter admits neither two members with finite intersection nor two nonmembers with cofinite union. The pinned script at large-numbers/numerosity/laver_interleave_check.py independently ran 320 trials with zero failures.  
**Consequence:** The exclusion applies to all Laver trees in the ambient universe, independent of genericity or coincident successors. It supplies the dependency of Theorem 3.  
**Confidence:** High, by the explicit inequalities.

## Item 6: analytic Laver dichotomy (§1)

**Verdict:** FIX  
**Where:** Proof of Theorem 1, Step 2, “Put σ(u) = max”.  
**Finding:** This is the rank/label argument of Miller's Lemmas 5–6 and Thm 3, with the no-good-stem case converted to one eventual bound. The displayed σ as a function on all nodes refers to κ(u) and σ_(r,m) only defined on K. K need not be prefix closed as an unrestricted set of rank-infinite nodes. Starting from the given s in K, the threshold κ(u) does keep each prefix of any compliant branch in K. The finitely many prefixes of each u make the relevant maximum finite. For fixed m the prefix of length |s|+m eventually activates its one blocker and keeps it active. In Step 3 every branch through a graft reaches a finite leaf by rank descent. Witnesses from A_(r_k,t_k) give the simultaneous length-k initial segments of (x, union t_k), since |r_k| ≥ k.  
**Fix:** Put σ(u)=0 off K or off the cone under s, and for u in K above s take the maximum over r in K with s ⊆ r ⊆ u, together with κ(u), extending each blocker arbitrarily away from its own cone. The induction ensures every relevant prefix belongs to K. In the construction use every lower-ranked child and the least eligible next witness digit. This makes the rank unfolding and grafting canonical, while the families of blockers require only the stated countable choice.  
**Consequence:** The dichotomy used in Lemma 2 holds with this local clarification.  
**Confidence:** High, from the rank and branch checks.

## Item 7: covering and the dominating-real kill (§2)

**Verdict:** HOLDS  
**Where:** “Lemma 2 (covering)” and “Theorem 3 (one dominating real suffices).”  
**Finding:** In the equal-ω₁ case, a rank witness ranges over countably many countable ordinals, bounded below ω₁, and each restricted tree uses a bound countable already in M. The old real codes are therefore available for the analytic dichotomy. A true containment of a real-coded Laver body in a real-coded analytic set is Π¹₂, and domination-along-itself of a real-coded projection is Π¹₁ in the codes. Upward absoluteness applies to both. On a fixed recursive enumeration of nodes, domination of each old g is pointwise except at a finite set of nodes. Any particular branch meets that finite set at most finitely often. The recursive diagonal branch beats the one combined predictor everywhere. Thus absence of a homogeneous Laver tree contradicts the cover. For the pullback, both sides are Σ¹₂(a) via the computable interval map and complementation in a free ultrafilter. Interleaving excludes either homogeneous tree.  
**Consequence:** The main local theorem follows, with Item 8 covering the unequal-ω₁ case.  
**Confidence:** High, including the distinction between ambient and internal countability.

## Item 8: the small case and Cohen flip (§2)

**Verdict:** HOLDS  
**Where:** “Proposition 4 (the small case).”  
**Finding:** Since L[a] satisfies CH and computes a countable ω₁ in the ambient universe, enumerate externally the dense subsets coded by its reals. A real meeting them exists. If φ is Σ¹₂(a), the assertion that φ defines a free ultrafilter is Π¹₃(a): finite intersection, upward closure and disjointness failures have existential-real witnesses with combined Σ¹₂ and Π¹₂ tests, and failure of the choice of a side is likewise Σ¹₃. Thus the ultrafilter assertion passes downward to L[a]. The actual Cohen real's chosen Σ¹₂ side transfers to L[a][c] by Shoenfield, where ccc retains the ordinal cut. Some old analytic piece contains it and is forced by a condition, hence is comeagre on that cylinder. In L[a], the eventual-complement flip of the cylinder preserves category, so a point and its flip lie in the same piece. On either chosen side the resulting two members have finite intersection. This also agrees with Schilhan Cor 6.4.  
**Consequence:** The main theorem does not require the equal-ω₁ hypothesis.  
**Confidence:** High, by the two flips and both uses of absoluteness.

## Item 9: local measurability (§3)

**Verdict:** HOLDS  
**Where:** “Proposition 5 (local Laver measurability).”  
**Finding:** The coding of q recursively enumerates the immediate successors at each node, so it is an isomorphism between the finite-sequence tree and the part of q above its stem, and a homeomorphism on bodies. A Laver subtree maps to a Laver subtree after adjoining the initial stem segments. The pullbacks have parameter a⊕q, with L[a⊕q]=L[a]. The conclusion is only for q coded in L[a].  
**Consequence:** Lemma 2 gives the stated localized measurability assertion.  
**Confidence:** High, by explicit inverse and preservation of splitting.

## Item 10: sanity cases and literature (§3(iii))

**Verdict:** NOT CHECKED  
**Where:** “Sanity in known models” and the novelty note.  
**Finding:** The indicated unparameterized L, Cohen, Sacks and Miller checks agree with the classical inputs. Cohen and Miller can add unbounded functions without adding a dominating function over the ground. Sacks and Miller preserve a ground P-point as an ultrafilter base. A ground lightface Σ¹₂ definition restricted to constructible reals, then closed upward modulo finite, stays Σ¹₂ and yields Δ¹₂ once the generated filter is an ultrafilter. The Laver iteration argument needs absorption of each real parameter below a stage with a later Laver real. Brendle–Löwe Thm 4.1 states the scheme over every L[a], and Ikegami's regularity theorem concerns forcing absoluteness. Schilhan Cor 6.4 names the three generic-real cases. None of those inspected statements is the exact one-dominating-real formulation here. This source comparison is not an exhaustive priority search, especially for Spinas.  
**Consequence:** No novelty claim should be promoted from these checks.  
**Confidence:** High on the checked model comparisons; limited on literature priority.

## Outside the brief

No additional result was audited.
