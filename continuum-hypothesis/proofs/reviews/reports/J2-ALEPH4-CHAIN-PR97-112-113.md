# J2 follow-up: referee report on the ℵ₄ chain (PRs #97, #112, #113)

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J2 follow-up (the J2 row of `CODEX-REVIEW-QUEUE.md`, PR #53's Theorem 28)
- Targets, read together as one argument, at main `416c49f`:
  - PR #97: [J2-STAGE-ZERO-PRESERVATION-NOTES.md](../J2-STAGE-ZERO-PRESERVATION-NOTES.md) (stage 0: stationary pattern, quotient closure, Suslin trees, local coding)
  - PR #112: [J2-STAGE-ONE-ITERATION-NOTES.md](../J2-STAGE-ONE-ITERATION-NOTES.md) (stage 1: the length-ω₄ ccc iteration and the real certificates)
  - PR #113: [J2-COHERENT-CERTIFICATE-GUARD-NOTES.md](../J2-COHERENT-CERTIFICATE-GUARD-NOTES.md) (the explicit Π²₁ sentence, its ZFC upper bound, and realization)
- Upstream inputs used as already reviewed (their application was checked here, the theorems themselves were not re-audited):
  Lemma S, Lemma L and Proposition A ([safe endpoints](../J2-SAFE-ENDPOINT-SELECTION-NOTES.md), [review](../J2-SAFE-ENDPOINT-INDEPENDENT-REVIEW.md));
  Theorem N and Corollary CC ([normalization](../J2-NORMALIZATION-NOTES.md), reviewed inside the safe-endpoint review);
  Theorem Q ([coding quotient](../J2-CODING-QUOTIENT-NOTES.md), [review](../J2-QUOTIENT-INDEPENDENT-REVIEW.md));
  Theorem Cardinal ([full cardinal preservation](../J2-FULL-CARDINAL-PRESERVATION-NOTES.md), [review](../J2-FULL-CARDINAL-PRESERVATION-INDEPENDENT-REVIEW.md)).
  Also read: `CH-PRICE-BOTH-SIDES.md` §§5j–5p and §6, Lemma 23 and Corollary 2; the original [J2 report](J2-PR53-aleph4.md); J1-J2-DEPENDENCY-STATUS.md.
- Date: 2026-12-01. Paper review by Claude. No Lean. The three target notes were written on `codex/` branches, so this is a review by a different model from the author's.
- External sources (FFZ preprint, Hoffelner, Krueger's slides, Rinot) could not be fetched from this container (host blocked). Every external fact the chain uses is a standard textbook fact, listed in §5 below, and was checked against that standard statement rather than against the cited page.

## Verdict

**The chain is sound, and the result is unconditional at ZFC strength.**
Stage 0 (#97) delivers the exact stationary pattern and Suslin finite products. Stage 1 (#112) delivers a ccc model with c = ℵ₄ and a real certificate for every real. The sentence of #113 is Π²₁, implies c ≤ ℵ₄ in ZFC, and holds in that model. Together with the reviewed upstream template theorems this proves

> If ZFC is consistent, so is ZFC + σ⁽⁴⁾ + 2^ℵ₀ = ℵ₄, where σ⁽⁴⁾ is the explicit sentence of #113 §4.
> Conjoined with the Π²₁ negation of Corollary 2's Σ²₁ census for c ≤ ℵ₃, this is a Π²₁ route to 2^ℵ₀ = ℵ₄.

No large cardinal, no forcing axiom and no unproved lemma is used. The only hypothesis is Con(ZFC), via L. The model satisfies GCH-type cardinal arithmetic only in L. It does **not** satisfy MA, and it does not need to.

It closes every open item that the original J2 report left on Theorem 28:

| Original J2 finding | Closed by |
|---|---|
| 17a: lifted amalgamation for external high side labels | Bypassed. The master condition is built only for the low-plus-kill forcing A (Proposition A), and the full P is reached through Theorem Q (P/G_A is μ-cc). Used in #97 Prop S. |
| 17d / 16a: bottom ω₂ → ω₁ quotient | Theorem Bottom and Theorem Countable (#94, reviewed). |
| 17e: canonical names for the ω₄-cc | Theorem N and Corollary CC (reviewed). |
| Tree preservation, real payloads, c = ℵ₄ | #97 §4 and #112 (this report). |
| The Π²₁ sentence reading the same L-data in every model | #113 (this report). |

Counts over 19 rows: **15 HOLDS, 3 HOLDS with a FIX, 1 FIX, 0 FAILS, 0 NOT CHECKED.** The four FIXes are one interface statement (A: which presentation of Jech's forcing), two wording points (B, C(i)) and one status update (C(ii)). None is a missing argument.

## 1. Stage 0 (#97)

| # | Claim | Verdict | Reason |
|---|---|---|---|
| 1 | Prop S, inactive target preserved in A | HOLDS | See 1 below. |
| 2 | Prop S, passage from A to P | HOLDS | Theorem Q gives P/G_A μ-cc over an A-extension where μ is regular; μ-cc forcing adds no club avoiding a ground stationary subset of μ. |
| 3 | Prop S, active target killed | HOLDS | Local block is a complete projection; successor appends give unboundedness; end-extension gives closure; disjointness and club-ness are upward absolute. |
| 4 | Lemma R-closure (P/G_R countably closed) | HOLDS | See 4 below. |
| 5 | Finite products of tree slots Suslin after stage 0 | HOLDS, with FIX A | See 5 below. |
| 6 | Local coding and decoding (§5) | HOLDS | See 6 below. |

**1.** Given an A-condition p whose low part forces node γ₀ out of T_{α₀,n₀}, and an A-name Ĉ for a club in μ, Lemma S gives a safe model M with κ ⊆ M, M^{<κ} ⊆ M, δ = M ∩ μ ∈ S_ρ, and δ ∉ S_β for every other index β ∈ M. Proposition A gives an (M,A)-generic q ≤ p. For ν < δ the dense set "force some ordinal above ν into Ĉ" lies in M; a generic through q meets it inside M, and elementarity puts the witness ordinal in M ∩ μ = δ. So q forces Ĉ unbounded in δ, hence δ ∈ Ĉ ∩ S_ρ. The cone of conditions deciding γ₀ ∉ T is dense below that statement, so this covers every generic in which the node is absent. The "no coordinate assigned" case is vacuous here: with #113's index map (row 12) every ρ < I is assigned.

**4.** The argument is correct as written. Because R is countably closed in L, a descending ω-sequence of quotient conditions lies in L. The dense-set argument finds a ∈ G_R below every r_m (the "incompatible with some r_m, or below all of them" set is dense and lies in L). Then a local lower bound for the suffix names is chosen below each a_α using Lemma Local. The supports stay within the mixed bounds. The quotient order used is the restriction of P's order, which is the standard quotient by a projection. So the claim is about the right poset.

**5.** The three facts used are standard: (i) countably closed forcing preserves Suslin trees; (ii) J ∗ Ṫ has a countably closed dense subset (pairs of a countable tree and a top-level node), so any Suslin tree S of the ground survives J ∗ Ṫ; (iii) hence T ⊩ "S is ccc", so S ⊗ T is ccc and has no cofinal branch. Induct over a finite set F of slots (each new Jech copy is the same poset, since the earlier ones add no countable sequences). The rest of R is countably closed in L[G_F] (same poset, same countable sequences), and P/G_R is countably closed by row 4. Each finite product of distinct slots is Suslin in the stage-0 model.

**FIX A (interface between #97 §4 and #113 §2).** #113 reads every tree's order as *extension of sequences* through the L-least bijection (ω^{<ω₁})^L ↔ κ₁. #97 §4 only says "ordinary Jech posets" with "a fixed ground coding of the countable initial trees". Stage 0 must therefore use the version of Jech's forcing whose conditions are countable normal subtrees of (ω^{<ω₁})^L of successor height, ordered by end-extension. In that presentation the tree order is literally extension, so it is fixed in advance. Every argument in #97 §4 works unchanged for this version: at a limit, the union of the chosen nodes is the new top node. For normality, add countably many branch-unions, one through each node. The safe-endpoint "dense absent-node decisions" work unchanged too. This should be written into #97 §4, or into Theorem 28's statement. With the ω₁-node version of Jech's forcing, #113's fixed-order reading would be wrong: the order would then be generic and would have to be decoded from the payload.

**6.** For either persistent-side coding at regular base θ ∈ {κ, ω₁}, η ∈ target: adding η to the side is dense, and later stem points avoid B_η, so the intersection is bounded. η ∉ target: η never enters the side; the side has size < θ, and each B_ζ ∩ B_η is bounded. By regularity a new stem point of B_η above any bound is available, so the intersection is unbounded. Both decodings are upward absolute. The tagged Z (node markers, kill-club entries, and from #113 the block tag W_α at slot 0) is a fixed local R_α ∗ C_α-name. So the reviewed template theorems, which hold for arbitrary fixed local Z-names, apply.

## 2. Stage 1 (#112)

| # | Claim | Verdict | Reason |
|---|---|---|---|
| 7 | Successor steps keep every finite product U of unused slots Suslin | HOLDS | See 7 below. |
| 8 | Finite-support limits: P_λ × U ccc | HOLDS | Finite Δ-system on supports, choose β < λ above the finite root, use P_β × U ccc, unite disjoint tails. Works at every cofinality. |
| 9 | Schedule, nice-name count, c = ℵ₄ | HOLDS, with FIX B | See 9 below. |
| 10 | Real payload coding of E ⊆ ω₁ | HOLDS | Finite stems, finite protected sets ⊆ E; σ-centered; decodes E exactly by finite/infinite intersection with the L-least a.d. family. |
| 11 | Stage-0 stationary pattern and kill clubs survive the ccc iteration | HOLDS | For regular μ > ω₁, every club added by ccc forcing contains a ground club; kill clubs stay clubs. |

**7.** *Branch.* T × U is ccc by the invariant, so T ⊩ "U is ccc". U is a normal splitting tree, so a cofinal branch would give an uncountable antichain. *Specialize.* In V^U, T is still ccc, hence Aronszajn. By Baumgartner's theorem (Baumgartner–Malitz–Reinhardt: for an ω₁-tree with no cofinal branch, finite partial specializing maps form a ccc poset), B(T) is ccc there. B(T) is the same poset in V and V^U, so U × B(T) is ccc and B(T) ⊩ "U Suslin". The density arguments give a total specializing map. *Cohen and a.d. steps.* σ-centered × ccc is ccc. A named choice between "branch" and "specialize" is fine, because the slot is fixed and the two cases are argued separately in every extension. The successor-to-iteration step is also fine: V^{P_β × U} = V^{P_β}[G_U], and U ⊩ "Q_β is ccc" over V^{P_β}, so (P_β × U) ∗ Q̇_β is ccc.

**9.** Stage 0 adds no countable sequences, so I^ω = I holds in M. Iterands live on a ground label set of size ω₁. So each prefix has a dense presentation of size ≤ I, and each prefix has ≤ I nice names for reals. A real's name has countable support, which is bounded below the regular I, so the real is listed at some prefix β. The pair (β,i) recurs cofinally often, so the real is processed at some block α ≥ β. I distinct Cohen reals and ≤ I nice names give c = I. Since ccc preserves all cardinals and stage 0 preserved them (Theorem Cardinal), I = ω₄. **FIX B (wording):** say explicitly that the enumerations of nice names at each prefix, and the schedule, are chosen in M by a fixed well-order of M, along with the iteration itself. This is implicit in the text and changes nothing.

Every block is switched. Unscheduled blocks use a fixed real. So every tree in the final model is either specialized or branched, exactly as Δ(x∗y) dictates at its own block. The Cohen partner y is not needed for injectivity (Δ is already injective on x). It is harmless and matches FFZ's pattern.

## 3. The sentence (#113)

| # | Claim | Verdict | Reason |
|---|---|---|---|
| 12 | One-at-a-time definitions over H = L_I: W_ξ, ◇_E, S_ξ, ξ(α,n,γ), the node bijection, the three a.d. families | HOLDS | See 12 below. |
| 13 | Every valid U represents exactly L_I and the true κ₁, …, κ₄ | HOLDS, with FIX C(i) | See 13 below. |
| 14 | Alignment challenge J forces κ_j = ω_j | HOLDS | κ_j ≤ ω_j always; ∀J rules out any ambient injection κ_j → κ_{j−1}; induction on j. |
| 15 | The sentence is Π²₁ | HOLDS | Matrix uses only number and real quantifiers. Lemma 23, with U, J, x as parameters, turns ∃s ∀D into ∀F ∃s, and ∀x commutes with ∀F. The conjunct ¬(c ≤ ℵ₃) is Π²₁ by Corollary 2(1). |
| 16 | ZFC + sentence ⊢ c ≤ ℵ₄ | HOLDS | See 16 below. |
| 17 | The stage-1 model satisfies the sentence | HOLDS | Valid codes read the same H data. Alignment passes because cardinals are preserved. Each x has its block's real R and partner y. Payload holds by rows 6, 10. Positive clubs are the stage-0 kill clubs. Unmarked γ have stationary S_ξ (rows 1–3, 11), so every ambient club D meets them. |

**12.** H = L_I = H_I^L by condensation. Each object is the H-least witness to a first-order property, and H can verify that property. For ◇_E: P(μ)^L ⊆ L_{μ⁺} = H, and so are the clubs of L. For W_ξ: the code and an isomorphism to ξ have hereditary size ≤ μ. S_ξ = {δ ∈ E : D(δ) = W_ξ ∩ δ} is stationary in L because ◇_E guesses W_ξ stationarily often. If ξ ≠ ζ, then S_ξ ∩ S_ζ lies below the first difference of W_ξ and W_ζ, so it is bounded, which is stronger than the nonstationary intersections that stage 0 needs. **Observation:** ξ(α,n,γ) = κ₁·(ω·α+n)+γ is a *bijection* of I × ω × κ₁ onto I. Every ordinal below I has a unique form κ₁·ζ + γ, and every ζ < I has a unique form ω·α + n. So every target is assigned to exactly one node, and Prop S's "no coordinate" case never occurs. No length-I sequence is used as an element of H, which resolves the coherence obligation raised at the end of #112.

**13.** For a valid U, the collapse is some L_λ. Its domain is ℝ, so |λ| = c. The guard requires a fourth uncountable cardinal to be present as a label. So λ > I (strictly). True L-cardinals have no collapsing bijection in L_λ, and the bijections that collapse noncardinals below I lie in L_I. So the four designated labels are the true κ₁, …, κ₄. A valid code exists whenever c ≥ ℵ₄: label L_{c+ω} by the reals. **FIX C(i) (wording):** #113 §3 writes "λ ≥ c ≥ I". It should say that λ > I, which is enforced by the requirement that I be a label. It should also say that λ is a limit (a successor height would contradict "every element occurs at some level"). Neither point changes the argument.

**16.** If c < ℵ₄ there is nothing to prove. Otherwise fix a genuine U. Alignment makes κ_j = ω_j. For each x, Lemma 23 gives one certificate s that beats every D. At a fixed block α, a marked γ has a decoded club disjoint from S_{ξ(α,n,γ)}, so S_ξ is nonstationary. An unmarked γ has S_ξ meeting every ambient club, so S_ξ is stationary. So the marked set at (α,n) is {γ : S_{ξ(α,n,γ)} nonstationary}, which is the same for every certificate. The tree order is the fixed extension order. If x ≠ x' both certify at α, then Δ(x∗y) ≠ Δ(x'∗y'), so for some n one certificate gives a map f into ω that is injective on comparable nodes, and the other gives a linearly ordered subset of the same node set with lengths unbounded in ω₁. The second set is uncountable and f is injective on it, a contradiction. This uses nothing about T being a tree, only that the marked set is the same for both certificates. So x ↦ (least α certifying x) injects ℝ into I = ω₄.

## 4. Status rows

| # | Claim | Verdict | Reason |
|---|---|---|---|
| 18 | The three notes, with the reviewed template, prove Con(ZFC) ⇒ Con(ZFC + σ⁽⁴⁾ + c = ℵ₄) with σ⁽⁴⁾ Π²₁ | HOLDS | Rows 1–17 and the upstream reviews. |
| 19 | Source and status files | FIX C(ii) | See below. |

**FIX C(ii) (status integration).** `CH-PRICE-BOTH-SIDES.md` §5m (Lemma L₄, Theorem 28), §5p, the §6 table, `CH-PRICE-CHECKLIST.md` and `J1-J2-DEPENDENCY-STATUS.md` still say that the ℵ₄ route is conditional or unestablished. They should be updated as follows. (a) Lemma L₄ is replaced by the template stage 0: Theorem Cardinal + Prop S + #97 §4, with the Jech presentation of FIX A. (b) Theorem 28 is restated for #113's explicit sentence and #112's iteration, not for "FFZ's ccc stage", since no MA iteration is used. (c) The ℵ₄ row reads "Π²₁ at ZFC strength [paper, refereed once]". #113's sentence instantiates §5l's σ⁽⁴⁾ template with a three-step decoding chain (real → ω₁ → ω₂ → ω₃), a block tag W_α at slot 0, and a single club challenge D for all n and γ. Proposition 26 then applies to it directly. This report does **not** make those edits. It leaves them for a separate status PR, so that the sources stay frozen against the notes reviewed here.

## 5. Standard external facts used

1. Countably closed forcing preserves Suslin trees.
2. Jech's forcing for adding a Suslin tree T is countably closed, and J ∗ Ṫ has a countably closed dense subset (Jech, *Set Theory*, Thm 15.23 and the standard proof; any presentation by countable normal trees of successor height).
3. Baumgartner–Malitz–Reinhardt: for an ω₁-tree with no cofinal branch, the finite partial specializing maps form a ccc poset.
4. In L, ◇_λ⁺(S) holds for every stationary S ⊆ λ⁺ (Jensen).
5. Product lemma: P × Q is ccc iff P is ccc and P ⊩ "Q is ccc". σ-centered × ccc is ccc.
6. Finite-support iterations of ccc posets are ccc. For regular μ ≥ ω₂, a club added by ccc forcing contains a ground club.

## 6. What this does not cover

- The upstream template theorems (Lemma S, Lemma L, Prop A, Theorem N, Corollary CC, Theorem Q, Theorem Cardinal) are taken as reviewed. This report checked that their hypotheses hold in the application: the stationary family in cof(κ) ∩ μ with nonstationary intersections, the injective index map, fixed local Z-names, dense absent-node decisions, and the separate mixed supports. It did not re-audit their proofs.
- ℵ₅ and above (Lemma L_n for n ≥ 5, Question 30) are untouched. The next concrete attack is to add one middle coding layer ω₄ → ω₃ to the template and re-run the same three-part structure. That means a master condition for low plus kill only, a μ-cc quotient for the coding above the bottom, and Knaster for the bottom quotient. The new risk is the middle quotient's chain condition at ω₃ once 2^ℵ₁ = ℵ₅. That belongs in a new thread.
