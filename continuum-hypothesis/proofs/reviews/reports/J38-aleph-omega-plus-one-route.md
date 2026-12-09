# Codex report J38: PRs #144 and #149, the ℵ_{ω+1} route and Lemma M

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

- Job: J38 (run as a Claude thread, not Codex, as J36 and J37 were)
- PR: #144 (route note, merged) and #149 (Lemma M)   Route to: the CH-price line (both author threads are closed); master status §7
- Notes: large-numbers/ALEPH-OMEGA-PLUS-ONE-ROUTE.md and large-numbers/LEMMA-M-ALEPH-OMEGA-PLUS-ONE.md, both at `7c16796` (head of #149, branch `claude/project-thread-ez19ks`)
- Brief: none. Items are the results the J38 row names, with the Lemma M note's §5 weak points first: Lemmas 2.1–2.2, Lemma 3.3 at each kill host, Lemma 3.4 in the actual quotient, stage 1 at length ℵ_{ω+1}, then Theorem 4.2 and Corollary 4.3.
- Date: 2026-12-04
- Sources actually read: both notes in full; `lemma-m/projection_check.py` (read and re-run: 0 failures on both toy instances); `reviews/J2-COHERENT-CERTIFICATE-GUARD-NOTES.md` (#113) §§4–5; `reviews/J2-STAGE-ONE-ITERATION-NOTES.md` (#112) §§1, 3–5; the J37 report (as the model). The #117 note §§2–5 and #121 §5 were **not** re-read; where the notes cite them I used the J36 and J37 reports' summaries. Literature: the arXiv abstract of Hoffelner 2506.12393 (read: "for a regular cardinal κ"); one further search for a Π²₁ certificate for c = ℵ_{ω+1} (nothing found). Jech's Suslin-tree forcing, Baumgartner specialisation, safe-model master conditions, the Δ-system lemma and König's theorem are from memory, against standard textbook statements.

Paper review only. No Lean. Both notes were written by other Claude threads, and I have tried not to lean on their reasoning: every item below was re-derived.

## Summary

**What the two notes claim.** Over L (θ_i = ω_i, μ = ℵ_ω, I = ℵ_{ω+1}): a Π²₁ sentence σ^{(ω+1)} with ZFC ⊢ σ^{(ω+1)} ∧ c ≥ ℵ_{ω+1} → c = ℵ_{ω+1} (Theorem 4.2), and a model of σ^{(ω+1)} + c = ℵ_{ω+1} (Corollary 4.3). The model is stage 0 = R ⋉ 𝐏 (a Cohen Z ⊆ N with countable conditions, which switches on ground "kill S_t, then code the club down to ω₁" posets P_t), followed by the #112 stage-1 iteration of length I. I·ω mutually generic Suslin trees are read from Z along the I countable branches of ∏ ω_{i+1}.

**Verdict: the route holds on paper. 0 FAILS.** Two FIXes, both one clause, plus two typo-level notes:

- **FIX A (Theorem 4.2, Payload_ω):** the "cofinal branch" witness must be required to have length ω₁. In an arbitrary model of σ the pinned set may decode a structure of countable height, and then a specialising map and a "cofinal" branch can coexist. The fix is one clause and costs nothing in the forcing model. The same unstated assumption is in #113 §5 ("a tree of height ω₁"); see Outside 1.
- **FIX B (Lemma M §3.5):** the I⁺-cc count uses "normal conditions", but normality in §3.4 is relative to a cut j. The count needs fully ground conditions (every field at every layer a ground pair); these are dense by §3.4's own bottom-up argument, run on all layers of each node.

The weak points the Lemma M note lists all hold. The projection trick (Lemmas 2.1–2.2) is correct and is the real idea: all preservation is proved for the plain product R × 𝐏 over L, where R is harmless after 𝐏 (CH, ℵ₂-cc) and 𝐏 is a ground mixed-support product analysed with GCH. Lemma 3.3 is the standard safe-model master condition for a full-support product of κ kills at one host κ⁺, and its two inputs (κ^{<κ} = κ and the same M_j in W) do follow from < θ_j-closure of the upper part. Lemma 3.4's amalgam is equal-stem side-set union, with the actual-quotient requirement met because the Up part of the amalgam is a single element of the generic. Stage 1 at length ℵ_{ω+1} uses nothing about I beyond regularity and I^ω = I; the one singular-specific feature (c already equals I at every stage of length ≥ μ, by König) is harmless.

**Why it is cheap.** I looked for the catch the steering session expected. There is none that I can find, and the cheapness has a clear source. The upper bound is a counting argument that needs no forcing: each real is certified at an ordinal below I, and two reals at one ordinal conflict on one tree. The hard part at a singular is getting I independent markers from hosts that carry only μ bits (route Prop 2.1), and the route sidesteps it by reading I trees from a μ-sized Z along countable branches (μ^ω = I). The forcing side (c = ℵ_{ω+1} with Suslin-tree switches) is already in print in Hoffelner's Thm 1.3 for every regular κ. What is new is the Π²₁ pricing, as for every finite ℵ_n.

| Item | Result | Verdict | One line |
|---|---|---|---|
| R1 | Route Prop 1.1 (positive witnesses needed) | HOLDS (sketch) | In a ccc extension of L with MA + c = ℵ_{ω+2} nothing is killed, so every marked set passes the one-sided test. |
| R2 | Route §1.3 (decoders (a)/(b); J37 Outside 2 settled) | HOLDS | Correct as a statement of what each decoder reaches; (b) is not used. |
| R3a | Route Prop 2.1 (host capacity μ) | HOLDS | State depends only on (κ, e_h⁻¹[S]) ∈ ⋃_n P(ω_n) ∩ L, size μ. |
| R3b | Route Prop 2.2 (no ℵ₁-windows in L) | HOLDS | A ↦ (n, A ∩ ω_n) is injective; Σ_n ω_n^{ℵ₁} = μ. |
| R4 | Route Lemma 3.2 (chunk lemma) | HOLDS | Γ(q) does not grow when chunks are covered; private tails set the bits; π is a projection on D. |
| M1 | Lemma M §1: P_t, 𝐏, ≤_S, Lemma 1.1, countable closure | HOLDS | ≤_S transitive; G_t is P_t-generic for t ∈ Z; descending ω-chains have lower bounds coordinatewise. |
| M2a | Lemma 2.1 (R × 𝐏 → S is a projection) | HOLDS | p″_t = p′_t off q′⁻¹(0), p_t on it; checked by hand and by the script. |
| M2b | Lemma 2.2 (t₀-free projection below q₀(t₀) = 0) | HOLDS | Same proof; (q,1) ∈ G whenever (q,p) ∈ G, so G contains a condition of the right form. |
| M2c | §2.2 transfer facts, R harmless, Corollary 2.3 | HOLDS | L ⊆ L[G] ⊆ L[H]; R is countably closed and ℵ₂-Knaster over L[G_𝐏] ⊨ CH. |
| M2d | Lemma 2.4 (Suslin products) | HOLDS | L[G_𝐏] has L's countable sets, so Lemma 3.2 runs verbatim over it. |
| M3a | §3.1 split at a cut; §3.2 upper part < θ_j-closed | HOLDS | Kills at levels ≥ j are < θ_n-closed with n ≥ j; layers at bases ≥ θ_j are < θ_j-closed. |
| M3b | Lemma 3.3 (safe models at kill host θ_j), both uses | HOLDS | Standard master condition at δ ∈ T above ⋃_{t∈F}(S_t ∩ T); κ^{<κ} = κ in W from closure. |
| M3c | §3.4 normal forms; pointwise density in Q_j | HOLDS | Each Low field's prefix is < θ_i-closed; supports stay legal. |
| M3d | Lemma 3.4 (Q_j θ_j-Knaster in W₁) | HOLDS (typo note) | Δ-system + ≤ θ_{j−1} signatures + equal-stem amalgam with Up part a ∈ G. θ_{j−2} undefined at j = 2. |
| M3e | §3.5 ω₁, μ, I, cardinals ≥ I⁺, cofinalities | FIX B | König and cofinalities fine; the I⁺-cc count must use fully ground conditions, not "normal at j". |
| M4a | Lemma M §4.1 (changes to s and Transcript) | HOLDS | Pinning uses only the two-sided tests; variable depth is #121 §5's situation; still Π²₁. |
| M4b | Stage 1 at length I = ℵ_{ω+1} (#112 template, Lemma M §4.2) | HOLDS (template) | #112 §§3–5 use only I regular, I^ω = I, ω₁-sized labels; checked line by line. |
| T | Route Theorem 4.2 (Π²₁; ZFC upper bound) | FIX A | Pinning and injection correct; "cofinal branch" must mean a branch of length ω₁. |
| C | Corollary 4.3 (consistency) | HOLDS | Given FIX A and J37 5d (the guard for ℵ_{ω+1} labels, a refereed sketch). |
| L | Literature (route §5) | HOLDS | Hoffelner's abstract confirms "κ regular"; no Π²₁ certificate for c = ℵ_{ω+1} found. |

## Item R1: Proposition 1.1, positive witnesses are needed (route §1.2)

**Verdict:** HOLDS (sketch)
**Where:** route §1.2, "Proposition 1.1. Weaken σ⁽ⁿ⁾ …"
**Finding:** MA + c = ℵ_{ω+2} over L is consistent (ℵ_{ω+2} is regular and ℵ_{ω+2}^{<ℵ_{ω+2}} = ℵ_{ω+2} under GCH). ccc forcing preserves stationary subsets of every regular host ≥ ω₂, so no ground target is killed, and every proposed marked set passes the negative-only test. The trees at block 0 can be chosen freely: chunks for distinct k at one γ share only a finite prefix, so their bits are set independently on private tails, and any normal ω₁-tree in L is the union of a descending ω₁-sequence of Jech conditions, so a special Aronszajn tree and a tree with a branch are both decodable from suitable X ∈ L. The witnesses are subsets of ω₁ in L, coded by reals under MA_{ℵ₁}. So the weakened sentence holds with c = ℵ_{ω+2}.
**Consequence:** motivates (R2) of the requirement list; nothing later depends on it formally.
**Confidence:** high for the conclusion; the note itself calls it a sketch.

## Item R2: the two decoders and J37 "Outside 2" (route §1.3)

**Verdict:** HOLDS
**Where:** route §1.3, "#121 §6(c) assumes that witnesses have size ≤ μ"
**Finding:** The corrected premise ("witnesses must be decodable from one real by a decoder the matrix can check") is the right one. Decoder (a), ground a.d. chains, reaches only subsets of μ, because an a.d. step at base μ is #121 §6(d)'s obstruction. Decoder (b), relative constructibility, would reach clubs in I but needs Jensen-type coding, which the note does not use. The requirement list (R1)–(R4) is what §§3–4 then meet.
**Consequence:** settles J37 Outside 2.
**Confidence:** high.

## Item R3a: Proposition 2.1, host capacity (route §2)

**Verdict:** HOLDS
**Where:** route §2, "Proposition 2.1 (host capacity)."
**Finding:** With cofinalities preserved, S is stationary in h iff e_h⁻¹[S] is stationary in κ = cf h, in W as in L. The regular uncountable κ < I are the ω_n, so the state is a function of an element of ⋃_n P(ω_n) ∩ L, which has size μ by GCH in L. Correct.
**Consequence:** forces the trees to be derived from a μ-sized state; motivates §3.
**Confidence:** high.

## Item R3b: Proposition 2.2, no ℵ₁-windows in L (route §2)

**Verdict:** HOLDS
**Where:** route §2, "Proposition 2.2 (no ℵ₁-windows in L)."
**Finding:** Each A ∈ F of size ℵ₁ has |A ∩ ω_n| = ℵ₁ for some n (a countable union of countable sets is countable). Two distinct members with the same n and the same trace would meet in ℵ₁ points. So A ↦ (n, A ∩ ω_n) is injective into a set of size Σ_n ω_n^{ℵ₁} = μ.
**Consequence:** rules out ℵ₁-sized windows; motivates countable chunks.
**Confidence:** high.

## Item R4: Lemma 3.2, the chunk lemma (route §3.2)

**Verdict:** HOLDS
**Where:** route §3.2, "Lemma 3.2 (chunk lemma)."
**Finding:** Every node of B^{α,k}_γ has first coordinate γ, so covering the chunks at γ ∈ Γ(q) adds no new first coordinates, and D is dense. For q ∈ D, X_i(γ) is decided for γ ∈ Γ(q) (Z ∩ B^i_γ is fully known on a covered chunk). Given u ≤ π(q), new γ have chunks disjoint from dom q; the m chunks at γ share a finite prefix and then have infinite private tails, so setting the tails to u's bits and the prefix to 0 gives q′ ∈ D with π(q′) ≤ u. π is order-preserving on D. So the X_i are Add(ω₁,1)^m-generic, and through the dense isomorphism the trees are mutually Jech-generic; finite products are Suslin (the fact J2 item 5 checked for #97).
**Consequence:** Lemma 2.4 and stage 1.
**Confidence:** high.

## Item M1: the M-design (Lemma M §1)

**Verdict:** HOLDS
**Where:** Lemma M §§1.2–1.4, through "Countable closure is immediate"
**Finding:** Checked: Kill(S_t) at level n is < θ_n-closed (a chain of length of cofinality < θ_n has a sup outside cof(θ_n) ⊇ S_t); each Ḣ_{t,i} is < θ_i-closed over its prefix, and its density argument needs only that θ_i stays regular in the prefix extension (the prefix is < θ_i-closed) and that fewer than θ_i of the B^{(i)}_η meet a fixed one boundedly; the recurrence X_{t,i+1} = {η : X_{t,i} ∩ B^{(i)}_η bounded} is absolute. ≤_S is transitive: if q″(t) ≠ 0 then q′(t) ≠ 0, so both steps apply. Lemma 1.1(ii): the set {(q,p) : q(t) = 0, or q(t) = 1 and p_t ∈ D} is dense, so for t ∈ Z the generic meets D at coordinate t. Countable closure: for t with ⋃q_m(t) ≠ 0 the coordinates form a descending chain; set the others to 1. "§1.1: the certificate needs only (a)–(c)" is right; see M4a.
**Consequence:** everything in Lemma M.
**Confidence:** high.

## Item M2a: Lemma 2.1 (Lemma M §2.1)

**Verdict:** HOLDS
**Where:** Lemma M §2.1, "Lemma 2.1."
**Finding:** Re-derived. If (q′,p′) ≤_S (q,p) then for q′(t) ≠ 0 we have p′_t ≤ p_t, so p″ (p′ off q′⁻¹(0), p on it) satisfies (q′,p″) ≤ (q,p) in the product and (q′,p″) ≤_S (q′,p′). p″ ∈ L, and it adds only countably many coordinates to each support. The script (re-run here: `nodes=2 P_t=V: failures=0`, `nodes=3 P_t=I: failures=0`) agrees on toys, and the note's remark about the mutant is right: if undecided coordinates were free, (q′,p″) need not be below (q,p) in the product.
**Consequence:** the whole reduction to Lemma M′.
**Confidence:** high.

## Item M2b: Lemma 2.2 (Lemma M §2.1)

**Verdict:** HOLDS
**Where:** Lemma M §2.1, "Lemma 2.2."
**Finding:** Same proof, with t₀ free because q′ ⊇ q₀ gives q′(t₀) = 0. §2.2's use is also right: if t₀ ∉ Z then some (q,p) ∈ G has q(t₀) = 0, and (q,p) ≤_S (q,1), so (q,1) ∈ G and G is generic below it.
**Consequence:** stationarity of S_{t₀} for t₀ ∉ Z.
**Confidence:** high.

## Item M2c: transfer facts, R harmless, Corollary 2.3 (Lemma M §2.2)

**Verdict:** HOLDS
**Where:** Lemma M §2.2, "By the projection lemma …" through "Corollary 2.3"
**Finding:** For any S-generic G there is, in a further extension, a product-generic H with G generated by π[H]; L ⊆ L[G] ⊆ L[H]. Facts 1–4 are correct in that setting (a club of L[G] disjoint from S would lie in L[H′]; an antichain of L[G] lies in L[H]; cofinalities are squeezed). Forcing 𝐏 first: 𝐏 is countably closed, so L[G_𝐏] ⊨ CH with L's countable sets, and R is the same poset there, countably closed and ℵ₂-Knaster (Δ-system on countable supports under CH). ℵ₂-cc preserves stationary subsets of every regular λ ≥ ω₂, and every host is ≥ ω₂. So Lemma M reduces to Lemma M′ as stated.
**Consequence:** reduction used by §3.
**Confidence:** high.

## Item M2d: Lemma 2.4, Suslin trees (Lemma M §2.3)

**Verdict:** HOLDS
**Where:** Lemma M §2.3, "Lemma 2.4."
**Finding:** Z is R-generic over L[G_𝐏] by the product lemma. Lemma 3.2's proof uses only R, the chunk map e ∈ L and the Add(ω₁,1)/Jech dense isomorphism, all unchanged in L[G_𝐏] (same countable sets, CH). So the trees are mutually Jech-generic over L[G_𝐏], and fact 4 brings Suslinity down to L[G]. This is shorter and safer than the route note's original plan.
**Consequence:** stage 1 input.
**Confidence:** high.

## Item M3a: the split and the upper part (Lemma M §§3.1–3.2)

**Verdict:** HOLDS
**Where:** Lemma M §3.1 table and §3.2
**Finding:** The table puts every field in exactly one of U_j, M_j and Low. 𝐏 → U_j × M_j is a projection with exact lifting, and the quotient is the set of ground p with Up restriction in the generic. U_j is < θ_j-closed in L: level-n kills (n ≥ j) close under chains of length < θ_n, layers at bases θ_i ≥ θ_j under chains of length < θ_i, supports of size < θ_i stay so under unions of fewer than θ_j of them. So W = L[G_U] adds no sequences of length < θ_j, and < θ_j-closure preserves stationary subsets of θ_j (the chain needed has length cf δ < θ_j).
**Consequence:** inputs to Lemma 3.3.
**Confidence:** high.

## Item M3b: Lemma 3.3, safe models at each kill host (Lemma M §3.3)

**Verdict:** HOLDS
**Where:** Lemma M §3.3, "Lemma 3.3." and the paragraph after it
**Finding:** The two inputs the note's §5 flags are right: M_j's conditions are κ-sequences of bounded subsets of θ_j, so W (no new < θ_j-sequences) has the same M_j, and W has GCH below θ_j, so κ^{<κ} = κ (for j = 2 this is CH in W). The proof itself, re-derived:
- M_ξ (ξ of cofinality κ) is closed under < κ-sequences, since such a sequence lies in some M_η and hence in M_{η+1}; δ_ξ = M_ξ ∩ θ_j is an ordinal because κ ⊆ M_ξ and |M_ξ| = κ; cf δ_ξ = κ; these δ_ξ form a club in cof(κ).
- ⋃_{t∈F}(S_t ∩ T) is a union of ≤ κ bounded subsets of regular θ_j, so bounded; choose δ ∈ T above it.
- Limits η < κ: the union plus its sup is a condition (the sup has cofinality < κ, so it is outside every S_t ⊆ cof(κ)) and is definable from a sequence in M.
- Stage κ: each coordinate is unbounded in δ (N_{j−1} ⊆ M, since |N_{j−1}| = κ ⊆ M), δ ∉ S_t for t ∈ F, and p* is (M, M_F)-generic. It forces δ ∈ Ċ for club names in M.
Both uses check: F = N_{j−1} with T an unused member of the ◇-family (pairwise bounded intersections with every S_t), and F = N_{j−1} ∖ {t₀} with T = S_{t₀}. One small point the note leaves implicit: the construction must start below a given condition and contain a given name, which is done by putting both in M_0. Typo-level.
**Consequence:** θ_j regular through G_M; S_{t₀} stationary.
**Confidence:** high (a textbook argument, here written correctly for a full-support product of κ kills at one host).

## Item M3c: normal forms and pointwise density (Lemma M §3.4)

**Verdict:** HOLDS
**Where:** Lemma M §3.4, "Normal forms (in L)." and "Pointwise density in Q_j"
**Finding:** The §5 weak point 4 asks whether deciding a Low field ever needs more closure than its own node's prefix has. It does not. The base-θ_i field of a node at level n ≥ i is a name for a bounded subset of θ_i plus a side set of size < θ_i, decided by a chain of length < θ_i in the prefix (Kill(S_t), < θ_n-closed with n ≥ i; layers at bases > i, < θ_{i+1}-closed). Deciding bottom-up keeps earlier decisions valid. Moving S_i into the stem one layer up is a legal end-extension by the avoidance argument given. Supports grow by fewer than θ_i nodes per layer. Pointwise density in Q_j: given a ≤ p↾Up, (a, p's Low names) ∈ 𝐏 has a normal refinement with Up part below a, and the generic meets the dense set of such Up parts.
**Consequence:** Lemma 3.4; also FIX B below.
**Confidence:** high.

## Item M3d: Lemma 3.4, the lower part is θ_j-Knaster (Lemma M §3.4)

**Verdict:** HOLDS (typo-level note)
**Where:** Lemma M §3.4, "Lemma 3.4. In W₁, Q_j is θ_j-Knaster."
**Finding:** Low supports have size < θ_{j−1} (a finite union of sets of size < θ_i, i < j). In W₁ (no new < θ_j-sequences over L) the Δ-system lemma applies to θ_j many of them, and the root signatures together with the full lower-kill function take at most θ_{j−1} values. The amalgam r is in L, has legal supports (normal forms make (t,i) ∈ supp ⇒ (t,i+1) ∈ supp, so any (t,i+1) shared by both conditions is in the root and has a common stem), every side-set union is valid (top Low layer: a ≤ both Up parts forces both side sets into X_{t,j}; lower layers: both inside the common stem or common kill field), and r ≤ p, z with no new stem points. **The actual-quotient requirement holds:** r↾Up = a, a single element of G_U × G_M below both Up parts, so r ∈ Q_j. This is exactly what #117 §1 requires and what a cheaper "compatible in 𝐏" argument would miss; the note gets it right.
Typo: the count θ_{j−1}^{θ_{j−2}} has no θ_0 at j = 2; there are no lower kills then, so the factor is 1.
**Consequence:** θ_j regular in L[G_𝐏]; S_{t₀} stationary (with M3a, M3b).
**Confidence:** high.

## Item M3e: cardinals and cofinalities (Lemma M §3.5)

**Verdict:** FIX B
**Where:** Lemma M §3.5, "Above I: normal conditions of 𝐏 number at most I in L."
**Finding:** ω₁ (countable closure), each θ_j (M3a–M3d), μ, and I by König (no new ω-sequences, so ([μ]^ω)^{L[G_𝐏]} has L-size I, and cf μ = ω) are all correct, as is the cofinality argument. The count above I is correct in substance (kill fields ∏_n θ_{n+1}^{θ_n} = I; base-θ_i supports μ^{<θ_i} ≤ I with θ_{i+1} values each; I^ω = I), but "normal" was defined in §3.4 relative to a cut j, where only Low fields are ground. A condition normal at j can have Up fields that are names, and names are not counted by this bound.
**Fix:** Replace "normal conditions of 𝐏" by: "conditions all of whose fields, at every layer of every node, are ground pairs (call them *ground conditions*). They are dense: apply the bottom-up decision of §3.4 to all layers of each node at once (each node has finitely many layers, and the prefix of the base-θ_i field is < θ_i-closed)."
**Consequence:** cardinals ≥ I⁺. Nothing else.
**Confidence:** high that the fix is needed as wording and that the fixed statement is true.

## Item M4a: changes to σ^{(ω+1)} (Lemma M §4.1)

**Verdict:** HOLDS
**Where:** Lemma M §4.1
**Finding:** The pinning step of Theorem 4.2 uses only (i) a marked node carries a decoded club missing its target, and (ii) an unmarked node's target meets every challenge club. Moving Z ∩ N_α into the existential real s does not weaken pinning, because pinning never trusts the claimed Z′_α: it forces Z′_α = N* ∩ N_α. N_α has size ℵ₁ (ω·ω₁ countable chunks), so Z ∩ N_α and ⟨Y_t : t ∈ Z ∩ N_α⟩ pack into one subset of ω₁ by a ground pairing definable from e(α,·). The transcript recurrence determines X′_{t,i+1} from X′_{t,i} uniquely, so the true transcript exists in any model with enough labels, is among the challenges K, and is the only K that satisfies Transcript; varying depth n_t is the situation of #121 §5 (J37 5c). Lemma 23 still applies to ∃s ∀(K,D).
**Consequence:** Theorem 4.2 and Corollary 4.3 for the M-design.
**Confidence:** high.

## Item M4b: stage 1 at length ℵ_{ω+1} (route §3.4, Lemma M §4.2)

**Verdict:** HOLDS (template transfers)
**Where:** route §3.4; Lemma M §4.2; #112 §§3–5
**Finding:** This is the part the steering session flagged as least checked, so I read #112 §§3–5 line by line for uses of I. They are: (1) the flattened iteration has length (ω+1)·I = I, every proper prefix shorter than I; (2) the ccc and Suslin-invariant limit argument (finite Δ-system on supports) is length-independent; (3) dense presentations of a prefix of length λ have size max(|λ|, ω₁), so each prefix has ≤ I^ω = I nice real names; (4) a schedule of pairs in I × I, each recurring unboundedly; (5) a real's countable support is bounded below I by regularity; (6) c = I at the end from I Cohen reals and the nice-name count; (7) ccc keeps kill clubs and stationary targets. Each needs only I regular, I^ω = I (Lemma M §3.5 plus GCH in L), ω₁ preserved, and the stage-0 inputs (Lemma M, Lemma 2.4). Nothing uses I = θ_{n+1} for a finite n.
One feature is specific to the singular case and should be recorded, though it is harmless: at every stage λ with |λ| = μ there are already μ Cohen reals, and c cannot be ℵ_ω (König), so c = I from stage μ onward, long before the end. #112's bookkeeping allows I names per prefix, so every real is still scheduled, and blocks are never reused. The block label is supplied by U's labels inside s (route §4.1), so #112 §5's stage-0 ordinal tag is not needed.
**Consequence:** Corollary 4.3.
**Confidence:** medium-high. This is a template check, as for J36; I did not re-referee #112 itself (J2 did).

## Item T: Theorem 4.2 (route §4.2)

**Verdict:** FIX A
**Where:** route §4.1, Payload_ω, "are cofinal branches for k ∉ Δ(x∗y)", and §4.2, "Injection."
**Finding:** Π²₁ form: every clause uses number and real quantifiers over labels; the only existential is the real s; Lemma 23 (choice over the reals) moves ∃s∀(K,D) behind a universal set-of-reals block; c ≥ ℵ_{ω+1} is the Π²₁ negation of a Σ²₁ census. Correct. Alignment with universal J makes the labels the true ℵ_n and ℵ_{ω+1} (if every ℵ_n^L is a V-cardinal then ℵ_n^V = ℵ_n^L by induction, and likewise at ω+1). Pinning is correct for every valid certificate at block α, with the true transcript among the K and a club missing S_t among the D. The injection argument has one gap. It needs that one tree T_{α,k} cannot carry both a specialising map into ω and a "cofinal branch". That holds if the branch has length ω₁. But in an arbitrary model of σ the pinned X_{α,k} = (N* ∩ chunks) is an arbitrary subset of ω₁, and its Jech decoding through a dense isomorphism ι (defined on a dense D ⊆ Add(ω₁,1)) is ⋃{ι(X↾β) : X↾β ∈ D}, which can have countable height if X↾β leaves D on a tail. A countable-height tree can have a branch through all its levels and also a specialising map. Then two reals could share block α.
**Fix:** In Payload_ω, require the branch witness to be a function b with b(ξ) on level ξ of T_{α,k} for **every ξ < ω₁** (equivalently, an uncountable chain). The forcing model's branches satisfy this, since there the trees are Suslin ω₁-trees and ω₁ is preserved (#112 §3: "the branch retains order type ω₁"). With the clause, the injection step is exactly as written. (Alternatively add "T_{α,k} has height ω₁" to Payload; the branch clause is cheaper.)
**Consequence:** the ZFC upper bound. Corollary 4.3 is unaffected.
**Confidence:** high that the clause is needed as stated in this note; medium on whether #113's formal Payload already contains it (its §5 says "a tree of height ω₁", which assumes it).

## Item C: Corollary 4.3 (route §4.3, Lemma M §4.3)

**Verdict:** HOLDS
**Where:** route §4.3; Lemma M §4.3
**Finding:** In L[G][G₁]: cardinals are L's (Lemma M + ccc), so alignment passes; valid U read L_I correctly (the J37 5d guard, a refereed sketch); every real x is scheduled at a block α whose payload codes the switch witnesses, Z ∩ N_α and the Y_t; Z is exactly the set of killed nodes (Lemma M), so pinning is met; unkilled targets stay stationary through ccc; trees switched at α carry the witnesses that Payload asks for (with FIX A, branches of length ω₁). So σ^{(ω+1)} + c = ℵ_{ω+1} holds. The route note's §4.3 text still says "r₀ decodes the true Z and kill clubs"; under the M-design it is the block payload (Outside 2).
**Consequence:** the headline: Con(ZFC) → Con(ZFC + σ^{(ω+1)} + c = ℵ_{ω+1}), σ^{(ω+1)} ∧ c ≥ ℵ_{ω+1} Π²₁.
**Confidence:** medium-high. High for stage 0 and the upper bound; medium-high for the stage-1 transfer and the inherited guard sketch.

## Item L: literature (route §5)

**Verdict:** HOLDS
**Where:** route §5
**Finding:** The arXiv abstract of Hoffelner 2506.12393 states the result "for a regular cardinal κ" (c = κ, Σ¹_n-uniformization for all n ≥ 2, a Δ¹₃ well-order), so κ = ℵ_{ω+1} is covered, as the note says. A further search found no Π²₁ (or similar) certificate pinning c = ℵ_{ω+1}. The note's point that a definable well-order alone gives only a Σ²₁ census is right. The novelty claim should stay "the Π²₁ pricing", not the forcing.
**Consequence:** none.
**Confidence:** medium (abstract and one search only, as for J36 item L).

## Outside the brief

**Outside 1. #113 §5 makes the same height-ω₁ assumption.**
**Verdict:** FIX (for the owning line, not this PR)
**Where:** `reviews/J2-COHERENT-CERTIFICATE-GUARD-NOTES.md` §5, "A cofinal branch in a tree of height ω₁ and a specializing map into ω cannot coexist"; also #117 §8a, "is a cofinal branch for k ∉ Δ(x∗y)".
**Finding:** The finite-ℵ_n upper bounds argue exactly as Theorem 4.2 does, and say "a tree of height ω₁" without the payload checking it. Whether this is a gap depends on whether those trees' decoding can produce countable height in an arbitrary model (#112 §1 speaks of "fixed node codes", which may already force height ω₁). Worth one sentence in each: require the branch witness to meet every level below ω₁.
**Confidence:** medium.

**Outside 2. Stale text in the route note.**
**Verdict:** FIX (wording)
**Where:** route §4.1 ("s codes … a marker real r₀", "Transcript … r₀ decodes a set Z′ ⊆ N") and §4.3 ("r₀ decodes the true Z and kill clubs").
**Finding:** Under the M-design there is no r₀ (Lemma M §4.1). The banner at §3.3 says §4.1 changes, but §4.1 and §4.3 themselves carry no pointer. Add a one-line banner at the head of §4.1: "Under the M-design (Lemma M §4.1) s carries Z′_α and the Y′_t in R_x, and there is no r₀."
**Confidence:** high.

**Outside 3. Lemma M §4.4 (the remark that the projection trick would shorten #117 §§2–5).** Not checked; the note says nothing depends on it. NOT CHECKED.
