# Countable hosts after J46 — targeted second pass

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

**[open] Author's adversarial AI recheck.** Same author as the candidate.
No independent human review or machine verification. Reviewed the proof at
`2d85bd4f05139c31e496a680fa4bb6fedc1bbdf9`, unchanged on main at
`5c163e4d1309816ad1927eba55336dbe2d31dab7`. Checked J46 revisions
`490b60bb33219d0b6b6be35ea6bf4eb64a6600bf` and the §5–6 clarifications
`a6e73195cc0b3d81081352402d2477a3bf3d7055`. See the [proof](../../COUNTABLE-HOST-PRESERVATION.md)
and [J46](J46-countable-host-preservation.md). This report records a
paper check of the specified interfaces only.

## 1. J46 repairs

- **HOLDS with FIX 1–2.** Larger hosts are compared as cardinals.
  The slice value is strictly below ρ by cofinality. Hence it belongs
  to the size-ρ model even without countable closure.
- **HOLDS with FIX 3, square proof.** Work in the tail extension.
  The sequence C_δ itself need not lie in M. Each proper prefix used
  in the recursion is available by coherence at a later limit point.
  The bound at χ is taken outside M. Closure of the ground Q here
  follows because a sequence of ≤ χ ground conditions has a ground
  ordinal code sequence of length < λ. The finite exceptions may
  have size above b⁺. It suffices that each has size < ρ and the
  part through b has size ≤ b⁺.
- **FAILS as justification, J46 §1.10 alternative (b).** Substitute
  μ = ρ into the proposed estimate μ^{<χ} < λ. Already ρ^ω = λ
  in L by König and GCH, and the tail preserves this. The same issue
  can occur at smaller singulars if the parameters are changed.
  This refutes the estimate used there. It leaves proof (a) intact.
- **FIX 4–8 applied.** Family length and base set distinguished,
  quotient reference made explicit, limit alignment and the stronger
  consistency hypothesis recorded, literature comparisons qualified.

## 2. Saturated chunks (§5, R §3.2)

**HOLDS on paper.** Fix a size s and finitely many distinct slots.
For singular predecessor ρ, König gives ρ = Σ_i η_i < Π_i η_i⁺
and the product is at most ρ^ω = s. Its constructible order has
type s because all predecessors of an individual branch occur by
a bounded stage below s. Thus ranks ω·ξ+k exist, including near
the upper endpoint, as these ordinals have cardinality < s.
A first disagreement persists in every longer prefix. Injectivity
of p_i and the host tag then give disjoint tails. A limit of earlier
limit indices does not change this argument.

**FIX, now explicit.** Other slots might share coordinates, even
infinitely many when taken together. Factor off only the complement
of the union of the selected chunks over every γ. For a countable
condition saturate each touched γ, adding no new γ. A stronger
output assignment at an already touched γ has no new choice there.
On each fresh γ pick constant private tails and fill shared entries
arbitrarily. Finite changes cannot alter the infinitely-often test.
The same reasoning covers the one-slot case. It does not assert
a projection onto an arbitrary infinite tuple.

A descending countable sequence in the quotient is coded in the
pre-tuple universe by distributivity of the finite Cohen product.
Its saturated union projects to the union of the images. Compatibility
alone for arbitrary conditions would be insufficient. For this ground
union the dense extend-or-conflict test puts it in the generic filter.
Consequently the quotient is countably closed. The finite product
of trees is the same in both bit models. A counterexample downstairs
would persist upstairs by preservation of ω₁. Uses the finite Jech
product input and countably closed preservation of Suslin trees.

## 3. Countable labels (§6, #113 §§3–4)

**HOLDS with clarification.** Demand well-founded extensional membership
on all real labels, exact definability in both directions at successors,
unions at limits and coverage of every label. An infinite descending
sequence of labels is coded by one real. Induction identifies the
collapse with L_θ. A single real lists the labels for the coded
indices since the domain is a subset of ω. Reject missing or duplicate
indices in the list and require the precise successor and supremum
tests. The order can have arbitrarily many limit points.

**Short-height attack.** A truncated hierarchy might miscompute its
last cardinal. First use the separate census, which gives θ ≥ c ≥ K_V.
Every skipped noncardinal below K_L has its collapsing map in L_{K_L}.
The terminal label forces strict height above K_L. A genuine code on
all reals exists by the size of L_{c+ω}. Thus validity cannot be
vacuous in the soundness argument. Individual level definitions must
use the indicated L_s, including when the ordinal s is excluded from
that level.

**Collapsed-cardinal attack.** At the first disagreement, a successor
L-cardinal strictly below the ambient successor injects into the
previous aligned cardinal. Its graph is a challenge J on labels even
when the map is new. A first disagreement at a limit is impossible by
supremum. This also handles the first uncountable cardinal. Arbitrary
relabeling simply transports the graph and all ground choices.

**Quantifier attack.** Keep the layer, slot and alternative in s before
the club challenge D. For fixed U,J,W,x a failure for every s supplies
one tagged family of counterexamples by choice. Conversely a successful
s works against its section of every family. The census uses one
tagged witness on finite paths, even for limit children. These two
conversions require no existential third-order object in the final
universal prefix. The first wrong host is chosen by cardinal order,
so every chunk queried for a missing one is already correct.

## 4. Boundary

**NOT CHECKED afresh.** The full #112 iteration and Δ coding proof,
Jensen principles, Jech equivalence, all lower coding forcings and
the entire preservation theorem outside the points above. The
pricing result stays conditional. A parameterized proof also needs
all these inputs applied internally to a variable ground code. See
the separate #235 argument. No verdict on priority.
