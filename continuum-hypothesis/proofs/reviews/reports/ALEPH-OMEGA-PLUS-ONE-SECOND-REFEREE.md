# Second referee report for the ℵ_{ω+1} route and Lemma M

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

Date 2026-12-14. Codex paper review, with a separate Codex referee thread.
Reviewed main at `2a10e8cbed761de3431d3a753760d9e220dedd97`. The targets
were the [route note](../../ALEPH-OMEGA-PLUS-ONE-ROUTE.md), [Lemma M](../../LEMMA-M-ALEPH-OMEGA-PLUS-ONE.md),
and the applied fixes from [J38](J38-aleph-omega-plus-one-route.md), including
the certificate dependencies in #113 and #121 and the stage-1 template in #112.

## Summary

**Verdict on the reviewed revision: FIX.** Both J38 fixes hold. The two
new proof fixes are supplied in the revised notes. The relative-consistency
argument then gives a Π²₁ sentence that implies c = ℵ_{ω+1} over ZFC
and is consistent relative to ZFC.

| Item | Verdict | Finding |
|---|---|---|
| J38 Fix A, route §§4.1–4.2 | HOLDS | A branch meeting every ω₁ level is an uncountable chain. The specializing map is injective on that chain, so opposite switch witnesses cannot certify the same pinned tree. |
| J38 Fix B, Lemma M §3.5 | HOLDS | Fully ground fields can be decided one layer at a time within each finite node iteration. Their ground supports and values give a dense set of size at most I. |
| Route §3.1 and certificate ground data | FIX | Specify the chunk map by a first-order rank test over L_I. |
| Route Lemma 3.2 and Lemma M §2.3 | FIX | Prove that the saturated chunk quotient is countably closed and transfer Suslinity to the full extension. |
| Lemma M §§1–3, remaining preservation arguments | HOLDS | The projections, safe models, quotient amalgamation and cardinal counts give the required stage-0 inputs. |
| Stage 1 at length I, Lemma M §4.2 | HOLDS, wording correction | The switch witnesses exist after the switches. The markers and cascade data are already available from stage 0. Pack both just before the code substep. |
| Theorem 4.2 and Corollary 4.3 | HOLDS with the proof fixes | The same chunk map is used by every valid code, the certificates pin its trees, and the repaired stage 0 supplies the Suslin products for stage 1. |

## The chunk map

The proof requires the bijection e to be readable by every valid copy
of L_I. The graph of the full bijection has size I. To define its values
locally, order the ground tail branches by the canonical constructible
well-order that respects the stages. Each branch and its predecessor
order and enumeration have hereditary size below I in L, and hence
belong to L_I. Each branch therefore has a locally checkable ordinal
rank below I. There are I branches, so their order type is I. Define
e(α,k) by rank ω·α+k and use that definition in both stages of the
argument. This preserves the divergence and private-tail properties
used by the chunk projection.

## The Suslin quotient

The finite tuple of decoded subsets of ω₁ is Add(ω₁,1)^m-generic by
the chunk projection. The Jech argument gives Suslinity in the extension
by that tuple. A further argument is required in the full marker
extension. The proof works over either L or L[G_𝐏].

The projection domain consists of conditions saturated on the selected
chunks at every first coordinate already present in their domain.
Descent by extension preserves saturation under countable unions, and
the projection of that union is the union of the projected assignments.
The intermediate forcing adds no countable sequences of ordinals, so
a countable quotient sequence is a ground sequence using a ground
well-order of the domain. Its projected union is a ground countable
assignment consistent with the generic bits. The dense set of
conditions extending or conflicting with that assignment puts it in
the intermediate generic filter. The saturated union is thus a
condition in the quotient. Countably closed forcing preserves Suslin
trees, so this applies to every finite levelwise product in the full
marker extension.

## Remaining stage-0 and stage-1 checks

The identity projection restores the source fields at switched-off
coordinates. Its version below a forced zero omits the corresponding
kill poset. At each finite cut the upper part is closed below the cut.
The safe-model argument then preserves the regular host and preserves
an omitted stationary target. With the full kill support, an unused
member of the larger target family supplies the safe stationary set
for distributivity. The lower quotient proof uses a common upper part
in the generic and equal-stem amalgamation, so compatibility is in
the actual quotient. Fully ground conditions supply the I⁺-cc count.
König's theorem and the absence of new countable sequences preserve I.

For stage 1, the successor steps maintain the unused finite-product
invariant, and finite-support Δ-systems maintain it at limits. The
length I is regular and satisfies I^ω = I in stage 0. Each real name has
countable support bounded below I, the bookkeeping processes it, and
there are at most I nice names. The I Cohen substeps give the matching
lower bound on the continuum. The ccc iteration preserves the target
stationarity pattern.

The finite projection script returned zero failures in its two toy
cases. The forcing and certificate checks above are paper arguments.
The review did not re-audit the literature claim or the preliminary
marker-capacity discussion.
