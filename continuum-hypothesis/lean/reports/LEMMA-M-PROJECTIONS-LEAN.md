# Lemma M projection lemmas in Lean

Lean target 4 of [LEAN-COVERAGE.md](../LEAN-COVERAGE.md) §5,
done 2026-12-14. File:
[reviews/lean/LemmaMProjections.lean](../core-lean/LemmaMProjections.lean)
(377 lines, 17 theorems, core Lean 4.32.2, no Mathlib), next to
`FiniteAlephAmalgam.lean` in the same Lake project.

## What is proved

For the stage-0 poset S = R ⋉ 𝐏 of
[LEMMA-M-ALEPH-OMEGA-PLUS-ONE.md](../../proofs/LEMMA-M-ALEPH-OMEGA-PLUS-ONE.md) §1.4:

| Note | Lean name | Content |
|---|---|---|
| §1.4 | `Setting.sle_trans`, `Setting.sle_refl` | ≤_S is a preorder |
| §1.4 remark | `Setting.off_coordinate_free` | below q(t₀) = 0, changing p_{t₀} gives an equivalent condition |
| Lemma 1.1(i) | `Setting.lemma_1_1_i` | (q, p) ↦ q is a projection S → R |
| **Lemma 2.1** | `Setting.lemma_2_1` | the identity R × 𝐏 → S is a projection |
| **Lemma 2.2** | `Setting.lemma_2_2` | for q₀(t₀) = 0, σ(q, p) = (q, p ∪ {t₀ ↦ 1}) is a projection (R↾q₀) × 𝐏^{(t₀)} → S↾(q₀, 1) |
| projection lemma, order part | `IsProjection.dense_preimage`, `IsProjection.comp` | dense sets pull back along a projection; projections compose |

"Projection" means: order preserving, top to top, and every b ≤ f(a) lies
above f(a′) for some a′ ≤ a.

## What is abstract, and the one named hypothesis

- The node set N is any type; each P_t is any preorder with a top. R's
  conditions are partial functions N → Option Bool; "countable domain" is an
  arbitrary predicate `RLegal`, and the mixed supports of 𝐏 an arbitrary
  predicate `PLegal`.
- **In the core file, `PatchLegal` is a hypothesis** (proved for the note's actual supports in the Mathlib follow-up below). It says that patching a
  legal p′ with a legal p along the 0-set of a legal q′ is legal. On paper
  this is the last sentence of the proof of Lemma 2.1 (q′⁻¹(0) is countable,
  so p″ adds countably many coordinates to each support). `TopLegal`
  (the empty q and the top of 𝐏 are legal) is also a hypothesis.
- 𝐏^{(t₀)} is modelled as functions on N ∖ {t₀} whose extension by 1 at t₀
  is legal in 𝐏.
- A concrete instance (`boolSetting`: two nodes, two-element chains, all
  conditions legal) satisfies both hypotheses, so they are not vacuous.

Not formalised: forcing, generic filters, countable closure, the supports
themselves, anything about L, Corollary 2.3, Lemma M′, Lemma 2.4 (Suslin),
§3. Lemma M as a whole stays paper (AI-refereed once, J38).

## Discharging `PatchLegal` (follow-up, 2026-12-15)

[lemma-m-lean/LemmaMSupports.lean](../lemma-m-lean/LemmaMSupports.lean) (124 lines,
6 theorems, Lean 4.32.2 + Mathlib 905b958, the same pin as `konig-lean`)
proves `PatchLegal` and `TopLegal` for concrete supports: an `R`-condition is
legal iff its domain is countable, each `P t` is a product of fields with
tops, and a `𝐏`-condition is legal iff in each field `i` its support has
cardinality `< κ i`. The only assumption is `ℵ₀ < κ i` (the note's bounds
ℵ₁, θ_i, and full support all qualify). So `LemmaMSupports.lemma_2_1` and
`LemmaMSupports.lemma_2_2` state Lemmas 2.1 and 2.2 with **no hypothesis
left** beyond that bound. The order on each `P t` stays an arbitrary
preorder with top, since legality looks only at supports. The proof is
`supp(p″) ⊆ supp(p′) ∪ dom(q′)` and `a + ℵ₀ < κ`.

Build: `lake build` in `lemma-m-lean/` (950 jobs, Mathlib from source, about
15 minutes on 4 cores; never `lake update`). Axiom audit
[lemma-m-lean/AuditLemmaM.out.txt](../lemma-m-lean/AuditLemmaM.out.txt): only
`propext`, `Classical.choice`, `Quot.sound`.

## Receipt

[2026-12-14-lemma-m/](../receipts/2026-12-14-lemma-m/):
clean `lake build` of the whole `reviews/lean` project with Lean 4.32.2 (5
jobs, both libraries, exit 0); `#print axioms` for the main theorems; and a
whole-namespace audit of 84 constants: only `propext`, `Classical.choice`,
`Quot.sound`, 0 non-standard. No `sorry`. To rebuild: in `reviews/lean`,
run `lake build` (no dependencies; never `lake update`).

This complements the brute-force script `lemma-m/projection_check.py`, which
checks the same statements on finite toy instances.
