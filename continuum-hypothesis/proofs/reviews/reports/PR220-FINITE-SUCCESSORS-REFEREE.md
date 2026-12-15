# Referee report: PR #220, finite successors after ℵ_ω

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

Reviewed 2026-12-15 by Claude (AI referee, not a human). Branch
`codex/continuum-finite-successors-after-omega`, note
`large-numbers/FINITE-SUCCESSORS-AFTER-OMEGA.md`, against main `f4a3118`
(the base the note names).

**Verdict: 0 FAILS, 4 wording FIXes. The argument holds on paper for
ℵ_{ω+2} (d = 1) and for every fixed finite d.** This is one AI referee
pass. The inherited templates (#112 stage 1, #113 Valid/Align and
Lemma 23, Lemma M internals, the #211 chunk lemma) were taken as cited,
not re-checked.

## Checklist verdicts

| Item | Verdict | Notes |
|---|---|---|
| §2 square slice, diamond targets | HOLDS | Press-down works also at ρ = μ: cf otp(C_δ) = ω₁ forces otp < μ, so μ values, λ regular. Nonreflection: along lim C_γ the order types strictly increase, so at most one point of the slice. Diamond guesses give 2^λ = λ⁺ targets, bounded pairwise intersections. |
| §2 Lemma 1 chain condition | HOLDS | Δ-system needs λ^{<λ} = λ (GCH at a successor λ). |
| §2.1 distributivity, singular μ | HOLDS | No step needs μ^{<μ} = μ. Blocks of sizes θ₂, θ₃, … use τ = θ_{n+2} > ω₁ with τ^{<τ} = τ; M closed under < τ-sequences gives cf δ = τ, so nonreflection supplies E. Interleaving puts every limit supremum in E. Countable closure joins the blocks. |
| §2.2 omitted targets | HOLDS | Square coherence gives each proper initial segment of (a_ξ) inside M via C_β = C_δ ∩ β at a later limit point β < δ. Every support B ∈ M with |B| ≤ ρ ⊆ M, so b(B) ∈ M ∩ λ = δ. The < ω₂-closed variant also holds by the same approachability. |
| §3 projections, descending host order | HOLDS, FIX 1 | Higher products add no subsets of lower hosts, so lower posets and their GCH facts are unchanged; lower products are λ_{i}-cc at higher hosts. |
| §3 bottom after high products, λ₁ via U₂, M₂, Q₂ | HOLDS | High products add no sequences of length ≤ μ, so H(λ₁) is unchanged and Lemma M reruns. U₂ is < ω₂-closed in L[G_high]; M₂ has size ω₂; Q₂ is θ₂-Knaster. |
| §§3–4 sections, Suslin, club-code product | HOLDS | Jech argument over the model with all other factors forced first; Suslin passes down to the switched submodel. Club coding: B_η ∩ B_η′ countable, the "η ∉ C_t" density works, lower bounds of ω-chains exist, ω₂-Knaster under CH. σ-closed forcing preserves Suslin tree products. |
| §5 real codes, K^ω, scheduling | HOLDS (template) | Knaster × ccc keeps the tree products ccc. Stage 1 is #112 at length K, not re-checked. |
| §6 decoders, quantifiers, malformed W | HOLDS, FIX 2, 3 | Soundness never uses the decoder or genericity: with W the true pattern, alternatives 1 and 2 fail outright, so alternative 3 holds for all x and the injection goes through. Realization: at the first wrong layer, a false one gives alternative 1, and a false zero gives alternative 2, because its decoder reads only the previous, correct layer. Several wrong layers do not matter. |
| §6 alignment, census, injection | HOLDS (template) | Same shape as route Thm 4.2. |
| Verdicts | ℵ_{ω+2}: holds on paper. Each fixed finite d: holds on paper. | |

## FIXes (wording only)

1. **§3 item 1.** "Each lower high product has the chain condition at
   every strictly higher host, so preserves its omitted stationary
   target" should read "…so preserves the omitted targets at every higher
   host". Its own omitted targets come from Lemma 1 run in the current
   model.
2. **§6.** Say that W is read only on the index domains (tags outside them
   are ignored), so "W is incorrect" is defined by comparison on indices
   alone.
3. **§6.** Name the layer order used for "first error" explicitly: bottom
   pattern Z₀ first, then layers 1, …, d.
4. **§6.** The transcript clause ∀T[correct(T) → test] relies on a correct
   transcript existing in every model of ZFC (finite recursion), not only
   in the forcing model. The note says this, but it should be stated where
   soundness is proved, since soundness fails if the implication is
   vacuous.

## What a second referee should still check

The inherited pieces: Lemma M §§2–3 after a < λ₁-distributive prefix, the
#112 stage-1 iteration at length ℵ_{ω+d+1}, and the #113 Valid/Align
guard with d + 1 extra labels.
