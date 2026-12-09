# Codex report J36: PR #117, finite-aleph quotient induction

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J36 (run as a Claude thread, not Codex, as master status §7 allows; "run one, not both")
- PR: #117   Route to: a new status thread for the CH-price line (the #117 author thread is closed)
- Note: large-numbers/reviews/FINITE-ALEPH-QUOTIENT-INDUCTION-NOTES.md at main `5cb1a7b` (note last changed in `aadd89c`)
- Brief: none. Items are the note's sections, as the J36 row says: §§3–4 (intermediate cut), §5 (top cardinal μ), §8 (certificate and the changes to #112/#113), plus §2, §6, §7 for completeness, and a literature check.
- Date: 2026-12-01
- Sources actually read: the #117 note in full; the #115 report (model for this one); `J2-SAFE-ENDPOINT-SELECTION-NOTES.md` (Lemma S, Lemma L, Proposition A); `J2-CODING-QUOTIENT-NOTES.md` (Lemma R, Lemma C, Theorem Q); `J2-FULL-CARDINAL-PRESERVATION-NOTES.md` §§4–7 (Theorem Bottom, Theorem Countable, Theorem Cardinal); `J2-STAGE-ONE-ITERATION-NOTES.md` (#112) in full; `J2-COHERENT-CERTIFICATE-GUARD-NOTES.md` (#113) in full; `CH-PRICE-BOTH-SIDES.md` Corollary 2, §5m, §6 table and Question 30. Literature: see item L. Easton's lemma, the product lemma, the Δ-system lemma and Jensen's ◇ in L were checked against their standard textbook statements (Jech, *Set Theory*, Lemma 15.19 for Easton), not against the pages the note cites.

Paper review only. No Lean. The note was written on a `codex/` branch, so this is a review by a different model from the author's.

## Summary

**Verdict: the finite-n route holds.** For each fixed finite n ≥ 4, #117 with the reviewed ℵ₄ template gives
Con(ZFC) ⇒ Con(ZFC + σ⁽ⁿ⁾ + 2^ℵ₀ = ℵ_n), with σ⁽ⁿ⁾ a Π²₁ sentence that implies c ≤ ℵ_n in ZFC.
At n = 4 it reproduces the #115 result by a different proof of the ω₂ step. No step fails. The two FIXes are presentation: the sentence σ⁽ⁿ⁾ and the edits to #112/#113 are described, not written out. The new idea (§4: count antichains in a *ground* auxiliary poset S_j and move its chain condition through Easton's lemma) is correct and is exactly what avoids the 2^ℵ₁ problem that blocked a direct Theorem-Bottom thinning at middle levels.

| Item | Result | Verdict | One line |
|---|---|---|---|
| 1 | §1 forcing, supports, exact-lifting projections P→B_j, P→A, P→R | HOLDS | Same lifting as #94/#75: omitted layers come later in each local iteration, so old names stay valid. |
| 2a | §2 local closure of each layer | HOLDS | Prefix through layer i is <θ_i-closed over R_α; clubs <K-closed and θ_i ≤ K. |
| 2b | §2 normalization D and canonical stem families of size ≤ θ_i | HOLDS | Increasing-i passes only strengthen larger-base layers; count θ_i^{θ_{i−1}} = θ_i under GCH. |
| 2c | §2 pointwise density of D in each actual quotient | HOLDS | Same lift-then-normalize argument as Coding-Quotient §3. |
| 3 | §3 term forcing T_j <θ_j-closed; R × T_j → B_j; B_j preserves θ_j | HOLDS | Standard term projection plus Easton (ii). |
| 4a | §4 S_j is θ_j-Knaster in L | HOLDS | Supports < θ_{j−1} (countable at j = 2); GCH Δ-system; ≤ θ_{j−1} root assignments. |
| 4b | §4 B_j forces ground S_j θ_j-cc | HOLDS | Easton (i) for T_j over R × S_j, product lemma, then pass down to the B_j model. |
| 4c | §4 matching omitted stems ⇒ compatible in the actual quotient (projection exactly a) | HOLDS | Same-stem side-set union; admissibility by monotonicity; no new stem points. |
| 4d | §4 conclusion: P/G_{B_j} θ_j-cc, so P preserves θ_j for 2 ≤ j ≤ m | HOLDS | Antichain maps to an antichain of ground S_j. |
| 5a | §5 A preserves θ_i (i ≤ m) and μ; Lemma S / Lemma L / Prop A with K for ω₂ | HOLDS | Every use of κ = ω₂ in those proofs is one of: |R_α| < κ, κ^{<κ} = κ, targets in cof(κ), μ = κ⁺. All hold for K. |
| 5b | §5 stationarity of inactive targets in A | HOLDS | As #115 row 1. |
| 5c | §5 P/G_A μ-cc by reflection (Theorem Q with m layers) | HOLDS | Coding support of p is < K across all layers; all stem families have size ≤ K, so the stem tuple on K is in M₀. |
| 6 | §6 I-cc, countable closure, all cardinals and cofinalities | HOLDS | μ^K = μ < I for codes and roots. |
| 7 | §7 Suslin finite products | HOLDS | Unchanged from #97 §4 with FIX A; only R and the countably closed P/G_R are used. |
| 8a | §8 ground data over H = L_I (◇ on μ ∩ cof(K), W_ξ, S_ξ, index map, m+1 a.d. families) | HOLDS | Same one-at-a-time definitions as #113 §2; every object has hereditary L-size ≤ μ. |
| 8b | §8 stage 1 (#112) at length I = ω_n | HOLDS | #112 uses only: I regular, I^ω = I, labels from a set of size ω₁, μ ≥ ω₂ regular for club survival. |
| 8c | §8 the sentence σ⁽ⁿ⁾: guard with n labels, alignment, decoding chain of length n−1, club challenge, Π²₁ form, ZFC ⊢ c ≤ ℵ_n | HOLDS, with FIX D | The generalization is mechanical and correct, but σ⁽ⁿ⁾ is never written out. |
| 8d | §8 claim "ℵ₅ (all finite n) proved" may enter the status files | FIX E | Status integration, left for a separate PR as with #115/#116. |
| 8e | König remark: c = ℵ_ω impossible | HOLDS | cf(2^ℵ₀) > ω. |
| L | Literature: c = ℵ_n (n ≥ 4) with a definable / Π²₁ certificate | see item L | Definable well-orders with large continuum are known (Harrington 1977; Hoffelner 2025, any regular κ). A **Π²₁ sentence pinning c = ℵ_n** was not found. |

Counts over 20 rows (L excluded): **18 HOLDS, 1 HOLDS with a FIX, 1 FIX, 0 FAILS, 0 NOT CHECKED.**

Notation as in the note: θ_i = ω_i^L (1 ≤ i ≤ n), m = n−2, K = θ_m, μ = θ_{m+1}, I = θ_n. Layer i codes a subset of θ_{i+1} into a subset of θ_i.

## Item 2: normalization (§2)

**Verdict:** HOLDS
**Where:** §2, "There is a ground dense set D of normalized conditions".
**Finding:** Step 1 decides layer 1 to ground data by strengthening the countably closed local prefix (this may touch low fields on a countable set). Step 2 processes i = 2,…,m in increasing order. At layer i the strengthening is of clubs and layers i+1,…,m only, which are earlier in the local iteration and have larger bases. These are exactly the layers not yet processed, so later passes never undo an earlier decision: earlier decisions are names over a prefix that only gets stronger (step 3). New blocks added to layer i' > i number < θ_i ≤ θ_{i'}, and are handled when i' is processed. So the passes terminate after m − 1 steps with every support bound intact. The canonical family count is right: a stem of size < θ_i is the range of an R_α-name for a function θ_{i−1} → θ_i ∪ {dummy}, each value is an antichain-labelled name in a poset of size ω₁, so there are at most θ_i^{θ_{i−1}} = θ_i of them under GCH.
**Consequence:** §4 (S_j values), §5 (stem tuple in M₀), §6 (block-code count).
**Confidence:** high.

## Item 3: term projection at an intermediate cut (§3)

**Verdict:** HOLDS
**Where:** §3, "Fix 2 ≤ j ≤ m".
**Finding:** Over R_α the clubs and layers m,…,j are <θ_j-closed, since every base involved is ≥ θ_j and the clubs are <K-closed with θ_j ≤ K. Hence T_j is <θ_j-closed in L: supports at layer i ≥ j are unions of < θ_j sets each < θ_i, so < θ_i by regularity; club supports stay ≤ K. The mixing construction of R × T_j → B_j is the one reviewed for A (Coding-Quotient §2.1, Full-Cardinal §3), with more fields. R is countably closed and θ₂-Knaster (CH Δ-system, ω₁^ω = ω₁ root assignments), so θ_j-cc. Easton's lemma (Jech 15.19(ii)) makes T_j <θ_j-distributive over R, and every B_j extension sits between the same R extension and an R × T_j extension. So θ_j stays regular after B_j.
**Consequence:** 4b uses this model sandwich.
**Confidence:** high; the argument is the reviewed ℵ₄ one with a different cut.

## Item 4: the ground auxiliary poset and the lower quotient (§4)

**Verdict:** HOLDS (all four rows)
**Where:** §4 throughout.
**Finding.**

(a) An S_j condition lives on pairs (α,i), i < j. Its support has size < θ_{j−1}: layer j−1 has support < θ_{j−1}, lower layers less, and at j = 2 it is countable. GCH gives the θ_j-sized Δ-system (θ_{j−1}^{<θ_{j−1}} = θ_{j−1} < θ_j), and the root carries at most θ_{j−1}^{<θ_{j−1}} = θ_{j−1} assignments of canonical stem tuples. Thinning to agreement gives pairwise unions. So S_j is θ_j-Knaster in L.

(b) This is the key step and it is correct. Easton's lemma part (i) (Jech 15.19(i)) needs only that R × S_j is θ_j-cc and T_j is <θ_j-closed (the proof uses lower bounds at limits below θ_j only). So T_j forces R × S_j θ_j-cc. The product lemma (if P × Q is λ-cc then P ⊩ Q λ-cc) then gives S_j θ_j-cc in L[G_{T_j} × G_R]. Any B_j-generic lifts to such a product generic through the complete projection. θ_j is the same regular cardinal in both models (item 3), and an antichain of a ground poset stays an antichain in an outer model. So S_j is θ_j-cc in L[G_{B_j}]. Note what this avoids: L[G_{B_j}] can have 2^ℵ₁ = I (R alone adds I subsets of ω₁), so a direct Δ-system thinning there, as in Theorem Bottom, would fail for j ≥ 3. The note says so and does not do it.

(c) Given p, z in the actual quotient with compatible S_j images, take a ∈ G_{B_j} below both projections and keep a literally. At the omitted layers, in iteration order (bases decreasing), keep the common stem name and union the two side-set names. Layer j−1 side sets are admissible because a's retained layer-j stems are stronger than both originals. Lower layers are admissible because y's own entries at the layer above already extend both originals. Unions have size < θ_i. No new stem point is added, so no protection clause can fail. The result is a ground condition (ground operations on three ground inputs) with projection exactly a. This is Lemma C of the Coding-Quotient note, applied once per omitted layer.

(d) A θ_j-antichain in the quotient refines, by 2c, to a normalized one. By (c) its S_j images are pairwise incompatible, which contradicts (b).

**Consequence:** P preserves θ_j for every 2 ≤ j ≤ m. At n = 4 (j = 2 only) this is a second proof of Theorem Bottom, by a ground count instead of a count in L[G_B].
**Confidence:** high. The one place I looked hardest is 4b, and the Easton/product-lemma chain is the standard one.

## Item 5: the top cardinal μ (§5)

**Verdict:** HOLDS (rows 5a–5c)
**Where:** §5, "At μ = K⁺".
**Finding.** The first read called this thin, so here is the check line by line against the ℵ₄ proofs it reuses.

(a) *A preserves θ_i, i ≤ m.* The club term forcing is <K-closed and R is θ₂-cc, so by Easton A adds no <K sequences over the R extension. *A preserves μ.* This uses Lemma S, Lemma L and Proposition A with K in place of κ = ω₂. In those proofs κ = ω₂ is used only through: (i) |R_α| = ω₁ < κ, which gives the uniform bound b < δ on a club name's possible maxima (Lemma L) and puts each local low condition in M (Prop A); (ii) κ^{<κ} = κ, for the chain of size-κ models closed under <κ sequences (Lemma S); (iii) targets lie in μ ∩ cof(κ), so limits of chains shorter than κ avoid them and the appended δ has cofinality κ; (iv) μ = κ⁺ with μ^{<κ} = μ. Each holds for K in L under GCH. Countable low supports are subsets of M because M^{<K} ⊆ M. The local reset lemma is local to R_α and size-free. Nothing in Prop A uses the coding layers, so the number of layers does not matter.

(b) *Stationarity of an inactive target.* Identical to #115 row 1. The injective index map ensures the reserved index has no other kill coordinate.

(c) *P/G_A is μ-cc.* This is Theorem Q with m layers instead of two. The two facts it needs are both true here. First, a normalized p has coding support of size < K: layers i ≥ 2 have support < θ_i ≤ K, layer 1 is countable, and a finite union stays < K. Second, every stem name on every layer comes from a canonical family of size ≤ θ_i ≤ K, which is a subset of M₀. So the stem tuple on K = supp_cd(p) ∩ M₀ (length < K) is in M₀ by <K closure. Lemma R reflects a z ∈ M₀ ∩ ground D with the same stems on K. Its coding support lies inside M₀, so all overlap is in K. The amalgam is item 4c done for every layer, from top to bottom, under a ∈ G_A. The top layer's permitted set is a fixed R_α*C_α-name, which a forces both side sets into. The note correctly makes no use of a chain condition of A (A kills stationary sets at μ and is not μ-cc).

**Consequence:** with item 4, P preserves μ and the inactive targets stay stationary, while active ones are killed by end-extension (as #97 Prop S).
**Confidence:** high for (a)–(b); medium-high for (c), only because Theorem Q itself was reviewed once (#115 took it as reviewed, and so does this report).

## Item 6: top chain condition (§6)

**Verdict:** HOLDS
**Finding:** A normalized block has ≤ μ codes: club names are R_α-names for ≤ K-sized subsets of μ (μ^K = μ in L since μ = K⁺ is regular), side names are < θ_i-sized label sets below θ_{i+1} ≤ μ, and there are finitely many layers. Block supports are ≤ K. Δ-system for I = μ⁺ needs μ^K = μ < I, and the root has ≤ μ^K = μ assignments. Literal agreement on the root plus disjoint unions is a common extension in the mixed product. Countable closure is Theorem Countable with layer i ≥ 2 supports staying < θ_i under countable unions. Cardinals: ω₁ and CH by closure, θ_2…θ_m by item 4, μ by item 5, I and above by I-cc. Cofinalities follow by the usual ground-cofinal-map argument.
**Confidence:** high.

## Item 7: trees (§7)

**Verdict:** HOLDS
**Finding:** The tree argument only sees R and the countable closure of P/G_R in L[G_R]. Both are argued as in #97 §4 / Lemma R-closure, with the separate support bounds checked layer by layer. FIX A of #115 (the ω^{<ω₁}-subtree presentation of Jech's forcing) is invoked explicitly. Nothing here depends on n.
**Confidence:** high.

## Item 8: the certificate and the changes to #112/#113 (§8)

**8a. Ground data. Verdict:** HOLDS. H = L_I = H_I^L by condensation as in #113 §2. ◇ on the stationary set μ ∩ cof(K) holds in L because μ = K⁺ (Jensen). W_ξ ⊆ μ codes ξ < I = μ⁺. S_ξ = {δ ∈ E : D(δ) = W_ξ ∩ δ} has bounded pairwise intersections. ξ(α,s,γ) = θ₁·(ω·α+s)+γ is a bijection I × ω × θ₁ → I (#115's observation carries over unchanged). The m+1 almost-disjoint families (θ₁ subsets of ω; θ_{i+1} subsets of θ_i for 1 ≤ i ≤ m) exist in L by the branch construction, since 2^{<θ_i} = θ_i and 2^{θ_i} = θ_{i+1}. The largest has hereditary size μ, so all are H-least objects in H. Nothing of length I is an element of H.

**8b. Stage 1. Verdict:** HOLDS. I read #112 for every use of ω₄. It uses: I regular; I^ω = I (true after stage 0, which adds no countable sequences); iterand labels from a ground set of size ω₁; stage-0 cardinals preserved (now Item 6); and, for club survival, that μ is regular ≥ ω₂. All hold at I = ω_n. The payload real codes one subset of ω₁ (the layer-1 sets plus switch witnesses), as before.

**8c. The sentence. Verdict:** HOLDS, with FIX D.
**Finding:** Each change from σ⁽⁴⁾ is mechanical and correct:
- Guard: require the n-th uncountable cardinal to be a label. Then λ > I and the n labels are the true θ₁,…,θ_n, by #113 §3 verbatim (with #115 FIX C(i)).
- Alignment: ∀J against injections θ_j → θ_{j−1} for 1 ≤ j ≤ n. By induction this forces θ_j = ω_j.
- Payload: real → subset of ω₁ (finite intersections), then n−2 bounded-intersection steps ω₁ → ω₂ → … → θ_m → μ. Each step is a fixed first-order formula over labels, with membership in the previous decoded set substituted in. For fixed n the matrix is a fixed finite formula in the number and real sorts. No existential set-of-reals quantifier is needed for any decoded set, exactly as #113 §4 says for three steps.
- Club challenge: one ∀D, read on labels below μ. Lemma 23 moves it in front as before.
- Lower bound: Corollary 2(1) gives c ≤ ℵ_{n−1} as Σ²₁ for every n, so c ≥ ℵ_n is Π²₁.
- ZFC ⊢ σ⁽ⁿ⁾ → c ≤ ℵ_n: #113 §5 verbatim with I = ω_n. The marked set at each (α,s) is the same for every certificate, and opposite switches cannot coexist. So the least certifying block injects ℝ into ω_n.
- Truth in the model: valid codes read the same H, alignment passes since cardinals are preserved, payloads decode by upward absoluteness of bounded and unbounded intersection at each preserved regular θ_i, and stationarity survives ccc (8b).

**Fix (D):** The note says "for fixed n this is a finite second-order matrix" but never states σ⁽ⁿ⁾. Before promotion, write it out once with n as a parameter, in the form of #113 §4:
```
σ⁽ⁿ⁾ :≡ ∀U ∀J ∀x ∃s ∀D [ Valid_n(U) → (Align_n(U,J) ∧ Payload_n(U,x,s) ∧ Meets_n(U,s,D)) ]
```
Here Valid_n requires θ_n as a label. Align_n ranges over 1 ≤ j ≤ n. Payload_n decodes through the fixed chain real → θ₁ → … → θ_{n−2} → θ_{n−1} = μ and checks the tag W_α for α < θ_n. Meets_n reads D below μ. Then conjoin ¬(c ≤ ℵ_{n−1}). Also record the generalized #112 statement: "length I = ω_n; uses only I regular, I^ω = I, labels from a size-ω₁ set". It belongs in the status file or as a short addendum to the #117 note, not as an edit to #112/#113, which stay ℵ₄-specific and reviewed.
**Consequence:** none for correctness; it is what a reader needs to check Proposition 26's Π²₁ claim for the specific sentence.
**Confidence:** high.

**8d. Status. Verdict:** FIX E (status integration).
**Fix:** In a separate status PR (as #116 was for #115): change the "ℵ_n, n ≥ 5" row of `CH-PRICE-BOTH-SIDES.md` §6 from "open" to "Π²₁ at ZFC strength [paper, refereed once (J36)]". Retire Lemma L_n and answer Question 30 "yes, for each finite n" with a pointer to #117 plus this report. Update §5m's surrounding text, `CH-PRICE-CHECKLIST.md` item "Lemma L₅ [open]", `J1-J2-DEPENDENCY-STATUS.md` and master status §1 line 1. **This PR does not make those edits**, and master status still says ℵ₅ is open, as instructed. Promotion should say "refereed once, by a Claude thread". Like #115, it is one independent paper check, not two.

**8e. König. Verdict:** HOLDS. If c had cofinality ω, c^ω > c by König, but (2^ω)^ω = 2^ω. So the finite route cannot be extended to ℵ_ω, and the next case on this line is ℵ_{ω+1} (#121).

## Item L: literature check

**Question:** Is c = ℵ_n for n ≥ 4 with a definable certificate, in particular a Π²₁ sentence that implies c ≤ ℵ_n, already known?

**Findings** (from what was read, with the depth of reading noted):
- **FFZ line, c = ℵ₂, ℵ₃.** Fischer–Friedman (APAL 2010) give a Δ¹₃ well-order with c = ℵ₂. Fischer–Friedman–Zdomskyy, *Projective wellorders and mad families with large continuum* (APAL 162, 2011) and *Cardinal characteristics, projective wellorders and large continuum* (APAL 164, 2013) reach c = ℵ₃, the latter with MA, by killing constructible stationary subsets of ω₂ ∩ cof(ω₁) and almost-disjoint coding at ω₂ and ω₁. This is the template #117 lifts. [Khomskii's habilitation, §1.3 survey, read; FFZ 2013 abstract only.] Hoffelner, arXiv 2605.21189 (Theorem 1.1), uses the same apparatus and again gets only c = ℵ₃. [about 60% read verbatim, the rest in summary]
- **Arbitrarily large continuum with a Δ¹₃ well-order is known.** Harrington, *Long projective wellorderings* (Ann. Math. Logic 12, 1977), Theorem A, as attributed by Khomskii's habilitation and by Fischer–Millhouse, *Optimal projective spectra*. [Harrington's paper itself not read.] Hoffelner, *A universe with large continuum, global Σ-uniformization and a projective well-order of its reals* (arXiv 2506.12393), Theorem 1.3: over L, for any regular κ, a forcing extension with 2^ℵ₀ = κ and a Δ¹₃ well-order. This covers κ = ℵ_n as a value. [read in full via html] Its method is different: Jensen–Solovay almost-disjoint coding over an ω₁-sequence of L-Suslin trees, inside a ccc finite-support iteration. There is no killing of stationary sets above ω₁ and no coding chain ω_k → … → ω₁, and its well-order compares reals by "(b₀,b₁) is coded into S", not by a block ordinal below κ. (Its §4 lemma assumes an inaccessible limit of inaccessibles in L for the higher uniformization clauses. That is not our concern, but it means Theorem 1.3 as stated "from V = L" should be read with care.)
- **What these do not give.** A Δ¹₃ well-order of the reals does not by itself yield a Π²₁ sentence that implies c ≤ ℵ_n. The upper-bound statement "every proper initial segment has size < ℵ_n" is Σ²₁ in form, which is the wrong side (Corollary 2). The #113/#117 device is different: a real certificate reads off a block ordinal below ω_n^L, and the stationarity pattern on L-definable sets makes that read-off unique, which injects ℝ into ω_n. I found no statement of this kind for any n ≥ 4, or even for n = 2, 3, outside this repository. The second-order-logic literature (e.g. Väänänen, *Second order logic or set theory?*) came up in the search but was not read, so it is not checked here.

**Conclusion:** The forcing ingredients are known (stationary-set coding at ℵ₃ from FFZ; large continuum with definable well-orders from Harrington 1977 and Hoffelner 2025). The specific claim, a Π²₁ sentence consistent with ZFC (from Con(ZFC) alone) and implying c = ℵ_n, for each finite n ≥ 4, was **not found** in the literature read. The multi-level stationary-killing stage 0 is "coding the universe"-adjacent (Jensen; S. Friedman), as `CH-PRICE-BOTH-SIDES.md` §5l already says. A specialist would likely regard the finite-n lift as expected once ℵ₄ works, so novelty should be claimed for the Π²₁ pricing, not for the forcing. **Confidence:** medium. Harrington's paper and FFZ 2011/2013 were not read in full, and a search cannot prove absence.

## Outside the brief

1. **PR #121 should now get a queue row.** Master status §4 parks #121 "until #117 passes". With 0 FAILS here, add a row (J37) for `ALEPH-OMEGA-SUCCESSOR-BUNDLED-CODING-NOTES.md`. Scope it to §§1–4 (the bundled finite-cascade coding of a subset of ℵ_ω by a real, and its cardinal preservation) and §6 (the obstructions), with an explicit literature check, since §§1–4 are probably folklore. It is not a continuum result at ℵ_{ω+1}, and the row should say so. This report does not add the row and does not referee #121.
2. **The intermediate-cut trick is worth a sentence in `CH-PRICE-BOTH-SIDES.md` §5n.** It replaces the "Easton's lemma at the bottom" idea in Question 30's statement: count in a ground auxiliary poset of omitted stems, and transfer its chain condition with Easton part (i) through the closed term forcing. That is the reusable method.
3. **#120's Lean file** formalises item 4c's order-theoretic step only (same-stem union, exact-prefix amalgam). It is consistent with what is refereed here. The chain-condition counts and the Easton steps (4a, 4b) are not formalised, and this report does not depend on #120.
