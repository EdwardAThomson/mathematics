# Referee report: PR 225, ℵ_{ω·2+1} via countable layers (with its PR 220 base)

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

Reviewed 2026-12-15 by Claude (an AI referee, not a human mathematician).
This is one AI paper pass. Nothing here is machine-checked.

**Pinned revisions.**

- PR 225 note `large-numbers/OMEGA-TIMES-TWO-PLUS-ONE.md` at branch
  `codex/continuum-omega-times-two`, commit
  `6e2c743f5304f7975e06edea1c0f08000d9233a3`.
- Base F = `large-numbers/FINITE-SUCCESSORS-AFTER-OMEGA.md` (PR 220, merged)
  at main `27130ec38c7739470da022af2cd6fed5695c5217`.
- Inherited inputs read at the same main commit: Lemma M (§§1–4), the route
  note §3 (Lemma 3.2 chunk lemma), #112 stage-1 notes (§§2–5), #113 guard
  notes (§§2–4).

The earlier PR 220 referee report (project files,
`large-numbers/reviews/PR220-FINITE-SUCCESSORS-REFEREE.md`) was used only as
background. Every item below was rechecked independently.

## Verdict

**0 FAILS, 7 FIXes (all wording or precision). The limit argument holds on
paper.** The four attack targets named in the request each survived:

| Attack target | Outcome |
|---|---|
| Preservation by cuts (§§2.1, 3) | HOLDS. No counterexample to any step found. |
| Countable product projections (§§2, 3) | HOLDS. |
| Chunk quotient (§4) | HOLDS. |
| Uniform certificate (§6) | HOLDS. |
| §7 preservation lemma at K | HOLDS, FIX 7. |

The candidate theorem is Con(ZFC) → Con(ZFC + A) with ZFC ⊢ A → c = ℵ_{ω·2+1}.
I found no step whose failure would break it. The inherited internals that I
did not re-derive are listed under "NOT CHECKED" below.

## §8 checklist verdicts

| §8 item | Verdict | Notes |
|---|---|---|
| §2.1: spare target, support size ρ, omitted-target master condition after the higher tail; j = 2 first | HOLDS, FIX 1, FIX 2 | See A1. |
| §3: cut at j = 1 with the singular predecessor | HOLDS | See A2. |
| §3: adjacent lower chain condition at j = 2 and arbitrary j | HOLDS, FIX 3 | See A3. |
| §3: ν, K and cofinalities | HOLDS | See A4. |
| §3: bottom U₂ argument | HOLDS | See A5. |
| §3: transfer through the countable product of switched projections | HOLDS | See A6. |
| §4: local ranks and prefix injections | HOLDS | See A7. |
| §4: saturated quotient, passage to full bit model and switched submodel | HOLDS | See A8. |
| §5: reuse of the bits, two coding products, #112 at K | HOLDS, FIX 4 | See A9. |
| §5: inherited inputs audited separately | HOLDS as used, with NOT CHECKED parts | See B. |
| §6: two-level census | HOLDS, FIX 5 | See A10. |
| §6: single uniform matrix; malformed guesses; errors arbitrarily high | HOLDS, FIX 6 | See A11. |
| §7: extra preliminary-forcing hypothesis, square at ν, small factors after removing the closed tail | HOLDS, FIX 7 | See A12. |

## A. Item-by-item checks and falsification attempts

### A1. §2.1, the regular-predecessor host (j ≥ 2)

Setting: κ = λ_j = ρ⁺, ρ = λ_{j−1} regular, targets S_t ⊆ κ ∩ cof(ρ) from
diamond guesses, with pairwise bounded intersections, and a spare set S_spare
(ground subset of rank 0) that is never an index.

- **< ρ-closure of P_j.** A chain of length η < ρ: union the supports
  (< ρ many sets of size < κ, so size ≤ ρ < κ) and append the supremum on each
  coordinate whose maxima are unbounded. That supremum has cofinality
  cf(η) < ρ, so it is not in any target. HOLDS.
- **Distributivity and master condition.** The model 𝔐 (called B in the note)
  has size ρ, ρ ⊆ 𝔐, is closed under < ρ-sequences and has
  δ = 𝔐 ∩ κ ∈ S_spare. This needs ρ^{<ρ} = ρ and a continuous chain whose
  points of cofinality ρ are closed under < ρ-sequences (ρ regular, so a short
  sequence sits in an earlier model). Both hold in L and after a forcing that
  adds no sequences of length < κ. The chain of length ρ stays inside 𝔐 at
  proper limits, and each limit supremum has cofinality < ρ. At the end δ is
  appended. Each used t lies in 𝔐, so the bound b_t on S_t ∩ S_spare lies in
  𝔐 ∩ κ = δ. Since δ ∈ S_spare and δ > b_t, δ ∉ S_t. The final object is a
  ρ-sequence of ground conditions, so it is ground by the no-new-sequences
  hypothesis. Its support has size ≤ ρ. HOLDS.
- **Attack: does δ avoid targets outside 𝔐?** Only coordinates in the final
  support matter, and each lies in 𝔐 (supports of size ≤ ρ, ρ ⊆ 𝔐). So the
  size λ_{j+1} of the whole family is irrelevant, as the note says. No
  counterexample.
- **Attack: j = 2 (ρ = λ₁, a successor of the singular μ).** ρ is regular and
  ρ^{<ρ} = λ₁^μ = λ₁ by GCH, so nothing special happens. The singular
  predecessor only appears at j = 1, which uses F §2 unchanged. HOLDS.
- **Omitted target.** Same construction with δ ∈ S_{t₀} and club-point
  decisions cofinal in δ. HOLDS.

### A2. §3, cut at j = 1

Tail₁ = ∏_{i≥2} P_i. Each P_i (i ≥ 2) is < λ_{i−1}-closed with i − 1 ≥ 1, so
it is < λ₁-closed. A full-support countable product of < λ₁-closed posets is
< λ₁-closed (coordinatewise bounds). So Tail₁ adds no sequences of length ≤ μ
and preserves stationary subsets of λ₁. Then F §2.1 (blocks of sizes θ₂, θ₃, …
plus nonreflection) and F §2.2 (square initial segments inside a size-μ model)
run unchanged in L[Tail₁]: they use only ≤ μ-sequences, the ground square
sequence, and stationarity of the slice and of the omitted target. HOLDS.

### A3. §3, the adjacent lower chain condition

For j ≥ 2, work in L[Tail_j × P_j], which has no new sequences of length < λ_j.

- P_{j−1}: supports of size < λ_{j−1} = ρ, values closed bounded subsets of ρ,
  so ρ^{<ρ} = ρ choices per coordinate. The generalized Δ-system lemma for λ_j
  many supports needs α^{<ρ} < λ_j for α < λ_j, true because α^{<ρ} ≤ ρ. Root
  values: ρ^{<ρ} = ρ < λ_j. Two conditions with the same root values are
  compatible by union. **At j = 2** the supports of P₁ have size ≤ μ and the
  needed count is λ₁^μ = λ₁ < λ₂. HOLDS.
- The other lower factors P₁, …, P_{j−2} have ground size ≤ λ_{j−1} = ρ, so the
  product with P_{j−1} is still λ_j-cc by pigeonholing the small part. HOLDS.
- λ_j-cc preserves λ_j regular and stationary subsets of λ_j, including the
  omitted target. HOLDS.

FIX 3 is a wording point in item 1.

### A4. §3, ν, K and cofinalities

- Every λ_j survives, so ν stays the supremum with cf ν = ω.
- No new countable sequences, so ([ν]^ω) and ν^ω are computed as in L, where
  ν^ω = K. If K were collapsed to ≤ ν, then ν^ω ≤ ν in the extension,
  against König. So K = ν⁺ there, and it is regular.
- |P_j| = λ_{j+1}^{<λ_j} = λ_{j+1}, so |H| ≤ ∏ λ_{j+1} = ν^ω = K. Then H is
  K⁺-cc.
- Every L-regular cardinal stays regular, and a new short cofinal sequence in
  any ordinal would give one in its L-cofinality. HOLDS.

### A5. §3, the bottom 𝐏 and U₂

After H there are no new sequences of length ≤ μ, which is the hypothesis F §3
step 2 uses. Lemma M §§3.2–3.5 then run verbatim (re-read; see B1). U₂ is a
ground poset that is still < ω₂-closed, so F §2.2's last paragraph preserves
the omitted λ₁ target. M₂ has size θ₂ and is λ₁-cc. The actual quotient Q₂ is
θ₂-Knaster (Lemma M 3.4). 𝐏 has dense size λ₁, so it is λ₂-cc and preserves
the targets at all higher hosts. HOLDS.

### A6. §§2–3, the countable product of switched projections

- Countable closure of the switched product: union the bits, drop fields that
  are switched off along the chain, and bound the remaining field chains
  (limit suprema have cofinality ω and miss every target). HOLDS.
- The coordinatewise lift (restore old fields at new zero bits, delete the
  field of a specified zero) is Lemma M Lemmas 2.1 and 2.2, applied layer by
  layer. Each layer gains countably many coordinates, which keeps the
  within-layer support bound. Full support across layers allows any
  sequence of choices, and choice in L picks them simultaneously. HOLDS.
- The bit factor: the full-support product of countably many Add(ω₁, D_j)
  together with Add(ω₁, N) is the countable-partial-function forcing on the
  tagged disjoint union, since a countable union of countable sets is
  countable. CH holds in L[H][𝐏] (no new reals), so it is ω₂-Knaster. HOLDS.
- Transfer down: cardinals, cofinalities and stationarity pass to the switched
  submodel (Lemma M §2.2, facts 1–4). HOLDS.

### A7. §4, local ranks and prefix injections

- |∏_{i≥1} λ_{i+1}| = K: it is > Σ λ_i = ν by König and ≤ ν^ω = K.
- Each branch is an ω-sequence of ordinals below ν, so it lies in L_K, and its
  <_L-predecessors lie in a level below K. Their order type is therefore < K,
  and the total order type is K. So e(α,k) at rank ω·α + k is a bijection
  K × ω → B and is locally definable over L_K, as in route §3.1.
- p_j is a bijection from a set of size λ_{j+1} onto λ_{j+1}, so
  t_j(α,k,γ) ∈ D_j. Distinct branches share t_j exactly for j below their
  first difference, so chunks at the same γ share only a finite prefix. Chunks
  at different γ are disjoint. HOLDS.

### A8. §4, the saturated quotient

- **Projection.** For a condition q, the set Γ(q) of γ touched anywhere in the
  high bits is countable. Filling all selected chunks at those γ adds only
  bits with γ ∈ Γ(q), so this is dense. For u ≤ π(q) with new γ, the selected
  chunks at γ miss dom q entirely, so private tails can be set to u's value
  (all 0 for value 0, all 1 for value 1) and the shared finite prefix to 0.
  This is route Lemma 3.2 with nodes replaced by layer bits. HOLDS.
- **Quotient.** A descending ω-sequence of the quotient lies in the model
  before the bits (the Cohen product adds no ω-sequences). Its union is
  saturated, and its projection is a ground countable assignment agreeing
  with the generic. "Extends a or is incompatible with a" is a ground dense
  set, so a lies in the generic. HOLDS.
- **Attack: does saturation need to fill infinitely many layers?** Yes: each
  chunk has one bit per layer j ≥ 1. That is still countably many bits, and
  the bit forcing allows countable conditions on the tagged union. No
  counterexample.
- Passage to the switched model: Suslinity is downward absolute between models
  with the same ω₁. HOLDS.

### A9. §5, reuse of the bits and the coding products

- The B-family at layer j ≥ 2 uses sections Z_{j−1}(η,0,·), η < λ_j. These are
  exactly the bits at middle coordinate 0 that also carry the §4 chunks. Only
  pairwise distinctness is needed for the bounded-intersection families, and
  that holds by density. The initial strings are ground because no new
  countable sequences are added. The coding product comes after the bits and
  is countably closed, so it preserves the Suslin products regardless of the
  shared bits. HOLDS.
- Club coding product: at most ν indices; countable support; Δ-system on ω₂
  countable supports with equal stems under CH; side sets unite at equal
  stems. ω₂-Knaster, countably closed. The decoding equivalence
  η ∈ C_t ⇔ Y_t ∩ B_η bounded uses only pairwise bounded intersections.
  HOLDS.
- Real codes (finite support, Knaster at ω₁, size ≤ K) and #112 at length K:
  K is regular and K^ω = K, there are K nice names per prefix, and every
  real's countable support is bounded below K. HOLDS (see B3).

FIX 4 asks for one sentence on the double use of the bits.

### A10. §6, the two-level census

Negating c ≥ ℵ_{ω·2+1} gives c ≤ ν. By König c ≠ ν, so this is equivalent to
"c ≤ λ_j for some j", which is equivalent to a countable cover of ℝ whose j-th
piece has size ≤ λ_j. A size bound ≤ λ_j unfolds into j proper-initial-segment
steps down to ≤ μ. Then ≤ μ unfolds into a countable cover by pieces of size
≤ θ_n, each unfolding in n steps to countable enumerations. All witnesses are
sets of reals tagged by (j, n, phase, path). Well-foundedness is checked by
the absence of real-coded descending sequences, which is genuine because every
ω-sequence of reals is coded by a real. The local checks use only number and
real quantifiers. So the census is Σ²₁ and the lower bound is Π²₁. Induction
on n and then on j gives correctness. HOLDS.

FIX 5: the note should state that this negation is c ≤ ℵ_{ω·2} and cite König
for c ≠ ℵ_{ω·2}.

### A11. §6, the uniform matrix

- **Soundness in an arbitrary model of A.** Take W to be the true pattern.
  Alternative 1 fails by a club challenge. Alternative 2 would produce an
  actual club missing a stationary target. At layer 0 this uses a correct
  transcript, which exists in every ZFC model by finite recursion. So every x
  has alternative 3 for this W. Patterns from distinct x disagree at some
  slot (CH-PRICE §5k). At a shared block this would give a cofinal chain and
  an injective specialization of the same tree, which is impossible for any
  tree. No genericity or Suslinity of the W-trees is used. Alignment
  identifies the labels with ℵ_n, ℵ_ω, ℵ_{ω+j}, ℵ_{ω·2} (supremum) and
  ℵ_{ω·2+1} (the K → ν challenge). So c ≤ K. HOLDS.
- **Realization in the model.** If W is wrong somewhere, there is a least
  wrong layer, because the layers are indexed by ω. This handles
  **errors arbitrarily high**: only the least wrong layer is used, and every
  layer below it is correct. A false one has a stationary target
  (alternative 1). A false zero at layer j ≥ 2 has a real code whose B-family
  is read from layer j − 1, which is correct. At j = 1 the family is read from
  the correct bottom chunks, and at layer 0 from the bottom transcript.
  If W is correct everywhere, the top chunks read from W are the true ones,
  and the #112 witnesses work. HOLDS.
- **Malformed guesses.** Entries off the genuine index domains are ignored. A
  W whose sections at j − 1 coincide or are not almost disjoint is wrong at
  layer ≤ j − 1, so the first-error argument fires there first. An infinite
  descending pattern of errors cannot occur, because the layers form ω. Under
  the h-image convention, a nonconstructible initial string just truncates
  B_η, and the predicate stays total. HOLDS.
- **Quantifier shape.** ∀U,J,W ∀x ∃s ∀D,T, and Lemma 23 bundles the
  counterchallenges. The "infinitely many j" test is ∀n ∃j > n on integers
  inside the matrix. Π²₁. HOLDS.

FIX 6: state the K label requirement in Valid(U) explicitly (see below).

### A12. §7, the preservation lemma at K

Hypothesis: a preliminary forcing Q adds no sequences of ordinals of length
< K and keeps T ⊆ K ∩ cof(ω₁) stationary. Then Q adds no subsets of any λ_j,
so every target, spare set and closure count below K is unchanged, and §§2–3
rerun in L[Q]. The König argument for K reruns as well.

The plain product is factored as Tail₁ (< λ₁-closed, so < ω₂-closed) × (P₁ × 𝐏)
× bits.

- **Tail₁.** Take 𝔐 of size ν with ν ⊆ 𝔐 and 𝔐 ∩ K = δ ∈ T. Coherent □_ν holds
  in L, including at singular ν. otp(C_δ) ≤ ν lies in 𝔐 and has cofinality
  ω₁. Each proper initial segment of the induced ω₁-sequence is recovered from
  C_β = C_δ ∩ β at a limit point β < δ of C_δ, with β ∈ 𝔐. The recursion uses
  fixed choices and closure at countable limits and at ω₁. The final
  condition forces δ into the named club. This uses only cf δ = ω₁ and
  coherence, not membership of T in a nonreflecting slice. HOLDS.
- **P₁ × 𝐏** has dense size ≤ λ₂ < K, so it is K-cc. HOLDS.
- **Bits.** CH still holds, so the bits are ω₂-Knaster. HOLDS.
- The switched model is a submodel, so T stays stationary there too.

FIX 7 records the last two observations in the text. The note correctly
limits §7 to a preservation input. It makes no claim for ℵ_{ω·2+2}.

## B. Inherited inputs, audited separately from the limit argument

| Input | Use in PR 225 | Verdict |
|---|---|---|
| B1. Lemma M §§1.2–3.5 (projections 2.1/2.2, cut split, safe models 3.3, Q_j Knaster 3.4, §3.5 count) | bottom 𝐏 after H; U₂ argument; bottom omission | HOLDS as used. Re-read. Every argument uses only sequences of length ≤ μ and H(λ₁), which H leaves unchanged. The §3.5 count is a dense set of size I = λ₁, which is λ₂-cc at higher hosts. |
| B2. Route Lemma 3.2 (chunk lemma) and #211 | B-family at layer 1; template for §4 | HOLDS. Re-read; the §4 adaptation is checked in A8. |
| B3. #112 §§2–5 (stage-1 iteration) | the final iteration at length K | HOLDS as used. Re-read §§2–5. The proof uses K regular, K^ω = K, labels from a set of size ℵ₁, and Suslin finite products of unused slots. All four hold here. As in F, the block α < K is named in s by its ordinal label in U, so no ordinal tag inside the payload is needed. |
| B4. #113 §§2–4 (guard, Valid, Align, Lemma 23) | Valid U for L_K; alignment of the ω-sequence and K | HOLDS as adapted, FIX 6. Condensation gives H_K^L = L_K. The cardinal labels are the true L-cardinals because spurious bijections cannot exist in L_λ. Align, run by induction, gives ℵ_α^L = ℵ_α for α ≤ ω·2+1, using the supremum at ω and ω·2. |
| B5. CH-PRICE §5k injective Δ rule | soundness injection | NOT CHECKED (taken as cited; unchanged from F). |
| B6. Lemma M §4.1 universal transcript (J37 5c uniqueness) | layer-0 missing-one alternative | NOT CHECKED beyond the use. Unchanged from F. |
| B7. Jensen □ and ◇ in L, Jech's Suslin tree facts, Baumgartner specialization, "σ-closed forcing preserves Suslin trees" | throughout | Standard theorems, NOT CHECKED. |

## FIXes (wording or precision only)

1. **§2, j ≥ 2.** Name the spare set (say S^{(j)}_∗ = the diamond-guess set of
   the rank-0 ground subset). Say it is never an index, is stationary in
   cof(ρ), and has bounded intersection with every used target. Say also that
   the tail preserves its stationarity (§3 item 1 covers this, but §2.1 uses it
   first).
2. **§2.1 notation.** The elementary model is called B. §4 reuses B for
   ∏ λ_{i+1}, and F §4 uses B^i_η for the families. Rename the model (e.g. 𝔐).
3. **§3 item 1.** "< λ_j-closed in L by §2.1" should say: each P_i, i > j, is
   < λ_{i−1}-closed with λ_{i−1} ≥ λ_j by §2.1, and a full-support countable
   product of < λ_j-closed posets is < λ_j-closed.
4. **§5.** Add one sentence: the §4 chunk bits (middle coordinate 0) are the
   same bits whose sections form the B-families. The coding product only
   needs pairwise distinctness and is forced after the bits, so it does not
   interfere with the Suslin products.
5. **§6, census.** Say the negated lower bound is c ≤ ℵ_{ω·2}, that by König
   it equals c < ℵ_{ω·2}, and that this equals the cover statement.
6. **§6, Valid(U).** State that Valid requires the ordinal label for
   K = ℵ_{ω·2+1}^L (as #113 requires the fourth uncountable cardinal), that the
   represented H is L_K, and that the ω-sequence of λ_j labels is defined
   inside L_K by its first-order definition, not supplied as a parameter.
7. **§7.** Say that the Tail₁ step uses only cf δ = ω₁ and coherence of □_ν, so
   any T ⊆ K ∩ cof(ω₁) works, not only a nonreflecting slice. Say that the
   stationarity of T passes from the plain product to the switched submodel.

## What this pass does not cover

- The next successor ℵ_{ω·2+2}. The note makes no claim for it.
- The NOT CHECKED items in B5–B7.
- Any formal (Lean) verification.

No FAILS were found. Whether the FIXes are applied in PR 225 or in a
follow-up was left open; they were applied in a follow-up.
