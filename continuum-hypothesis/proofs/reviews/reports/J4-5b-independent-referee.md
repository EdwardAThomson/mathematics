# J4 item 5b: independent referee of the cone-homogeneity proof (PR #221)

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../../README.md).

15 December 2026 · Claude (AI referee, not a human referee) · reads `main` at
`84c07d2`, which contains PR #221 (merge `81014ae`, head `375aa9f`).

**Scope.** The replacement proof in [`CH-AS-COMPRESSION.md`](../../CH-AS-COMPRESSION.md)
§7f, "Cone homogeneity (J4 5b, paper proof, 2026-12-15)", and its use in
Schilhan's Theorem 3.4. The proof was rebuilt here step by step from the
definitions. The Codex second review was not used as evidence.

**Source access.** arXiv was not reachable from this session, so Schilhan's
paper was not reopened. Its definitions are taken from the project's own
reading in §7f ("How Theorem 3.4 works") and J4 items 5a and 5c. Row 7 below
depends on that reading.

## Verdict

**0 FAILS, 2 FIX (wording), 6 HOLDS.** The proof is correct. It shows that
for every ordinal λ and every p in the countable-support Sacks iteration
P_λ, the separative quotient of P_λ is isomorphic to the cone below p. That
is more than Theorem 3.4 needs. One sentence is missing: P_λ must be tied to
Schilhan's S^{*λ} and its closed-set conditions (FIX A).

## Step table

| # | Step | Verdict | Finding |
|---|---|---|---|
| 1 | Quotient presentation | HOLDS | See §1. |
| 2 | One coordinate (H_T) | HOLDS | See §2. |
| 3 | Name translation j_α⁎ and restriction to cones | HOLDS | See §3. |
| 4 | Successor j_{α+1} and its inverse | HOLDS, FIX B (wording) | See §4. |
| 5 | Limits: coherence | HOLDS | See §5. |
| 6 | Limits: support bounds, all cofinalities | HOLDS | See §5. |
| 7 | Match with Schilhan Thm 3.4 | HOLDS, FIX A (missing sentence) | See §6. |
| 8 | Application: ground-parameter sentences go to the top | HOLDS | See §6. |

## 1. Quotient presentation — HOLDS

At a successor the conditions are pairs (r, τ). Here τ is a P_α-name and
r ⊩ "τ is a perfect tree". The order is s ≤ r and s ⊩ υ ⊆ τ. At limits the
order is restriction at every earlier stage, with countable support. That is
the usual countable-support order. The proof uses validity "under r" instead
of the usual "1 ⊩ τ ∈ Q̇". Mixing τ with the full tree on an antichain
maximal with respect to incompatibility with r turns one form into the
other, and the value below r does not change. So the two presentations have
the same separative quotient.

The proof restricts to nice names for subsets of 2^{<ω}. By induction on α
these form a set. Every condition is equivalent to one whose entries are
nice names. Mutual extension identifies (r, τ) with (r′, τ′) exactly when
r ≡ r′ and r ⊩ τ = τ′, and limits are handled coordinatewise. Generics for
P_α and for its quotient are the same thing, so nothing forced changes.

## 2. One coordinate — HOLDS

h_T is the map from 2^ω onto [T] that follows the splitting nodes. It is a
homeomorphism. For a perfect tree U, h_T[[U]] is compact, nonempty and has
no isolated points. Its tree H_T(U) is therefore a perfect subtree of T. The
inverse sends a perfect S ⊆ T to the tree of h_T⁻¹[[S]]. For pruned trees,
U ⊆ U′ exactly when [U] ⊆ [U′]. So H_T is an order isomorphism from all
perfect trees onto the perfect subtrees of T. H_T(2^{<ω}) = T, and
H_{2^{<ω}} is the identity. H_T is defined by an absolute recursion from T,
so it can be applied inside any intermediate extension.

## 3. Name translation and restriction to cones — HOLDS

*Translation.* Let j: P → P↓p be an isomorphism of quotients, and put
j⁎τ = {(j⁎ρ, j(s)) : (ρ, s) ∈ τ}. If G is P-generic, then j[G] is generic
on the cone, and rank induction gives (j⁎τ)[j[G]] = τ[G]. The upward closure
G′ of j[G] is P-generic and contains p. Since j ∈ V, G and G′ are each
definable from the other, so V[G] = V[G′]. Also s ⊩ φ(τ) iff j(s) ⊩_cone
φ(j⁎τ). For a check name, j⁎x̌ = {(j⁎y̌, p)}, which takes the value x at every
cone generic. So check parameters keep their value, as the proof states.

*Cone names as full names.* If σ is a cone name and G′ ∋ p is P-generic,
then σ[G′] = σ[G′ ∩ (P↓p)], because σ only mentions cone conditions. So for
u ≤ p, u ⊩_cone φ(σ) iff u ⊩_P φ(σ).

*Restriction of a full name.* Put res(τ) = {(res(ρ), u) : (ρ, s) ∈ τ, u ≤ s,
u ≤ p}. Suppose s ∈ G′. Since p ∈ G′ and G′ is a filter, some u ∈ G′ lies
below both s and p. Conversely u ∈ G′ with u ≤ s puts s in G′. So
res(τ)[G′ ∩ cone] = τ[G′]. The proof is right that simply *deleting* pairs
outside the cone would be wrong: a pair whose condition is weaker than p
but not below it would be lost.

## 4. Successor step — HOLDS, FIX B (wording)

Let T be the cone reading of p(α). Then j_α(r) ≤ p_α forces T to be
perfect and H_T(j_α⁎τ) ⊆ T. So j_{α+1}(r, τ) ≤ p_{α+1}.

*Order.* (s, υ) ≤ (r, τ) iff s ≤ r and s ⊩ υ ⊆ τ. By §3 this holds iff
j(s) ≤ j(r) and j(s) ⊩ j⁎υ ⊆ j⁎τ. Both trees are perfect below j(s): j⁎υ
because υ is valid under s, and j⁎τ because τ is valid under r ≥ s. Since
H_T is an order isomorphism in the extension, this holds iff j(s) ⊩
H_T(j⁎υ) ⊆ H_T(j⁎τ). So the map preserves and reflects the order. In
particular it is well defined on classes and injective.

*Inverse.* Take (s, υ) ≤ p_{α+1}. Put r = j_α⁻¹(s) and
τ = (j_α⁻¹)⁎ H_T⁻¹(res(υ)), mixed with 1 off r. Then s ⊩ υ ⊆ p(α), so
H_T⁻¹ applies below s. j_α⁎ ∘ (j_α⁻¹)⁎ preserves values at cone generics.
So j_{α+1}(r, τ) ≡ (s, υ). Restriction commutes by construction.

**FIX B.** The display j_{α+1}(r, τ) = (j_α(r), H_T(j_α⁎τ)) says that the
operation on names is "evaluated in the extension". It should state that a
nice name is chosen for it. One choice is
{(σ̌, u) : u ≤ j_α(r), u ⊩ σ ∈ H_Ṫ(j_α⁎τ)}, mixed with 1 off j_α(r). The
order argument above uses only its value below j_α(r).

## 5. Limits: coherence and support — HOLDS

*Forward.* Take q ∈ P_δ and build u one coordinate at a time. At α + 1,
append the last entry of j_{α+1}(q↾(α+1)). Its prefix j_α(q↾α) is
equivalent to u↾α by induction, so the appended name is valid under u↾α.
At a limit β ≤ δ, u↾β and j_β(q↾β) have equivalent restrictions to every
α < β. Under the limit order this makes them equivalent.

*Support.* Suppose α ∉ supp(q) ∪ supp(p). Then the new entry is
H_{1}(j_α⁎1̌), and j_α⁎1̌ has value 2^{<ω} at every cone generic. So it
equals 1 below u↾α, and writing the literal 1 there is legitimate. Hence
supp(u) ⊆ supp(q) ∪ supp(p), which is countable. When cf(δ) > ω, a
countable set is bounded below δ, so u lies in the direct limit as it
should. Coherence alone would not give this. The explicit choice of
literal 1 is what does it, as the proof says.

*Order and inverse.* q ≤ q′ iff q↾α ≤ q′↾α for all α < δ, iff
j_α(q↾α) ≤ j_α(q′↾α) for all α, iff u ≤ u′. Also u ≤ p_δ, because every
restriction lies below the matching restriction of p. The inverse is built
in the same way from j_{α+1}⁻¹, with support inside supp(v) ∪ supp(p). The
two assemblies compose to the identity on classes, stage by stage.

No step needs a choice outside V. All the j_α are sets in V, defined by
recursion on α ≤ λ, with representatives chosen by AC.

## 6. Match with Schilhan Thm 3.4, and the application — HOLDS, FIX A

*Application.* Let p ⊩_P Φ(x̌), where every parameter is a check name. By
§3, p ⊩_cone Φ(x̌). Pull back along j_λ⁻¹. Then 1 ⊩_P Φ((j_λ⁻¹)⁎x̌), and
(j_λ⁻¹)⁎x̌ also has value x. So 1 ⊩ Φ(x̌).

What Thm 3.4 needs is the closing step quoted in J4: if some condition of
S^{*ω₁} forces "there is a new real v with φ(v)", then 1 forces it. "New"
means v ∉ ℝ^V, where ℝ^V is the check name of a ground set. The
parameters of φ are ground reals. So the sentence has check parameters
only, and the application gives exactly this. The proof covers every λ, so
it also covers any other length Schilhan needs. It does not cover
sentences that name a particular generic real, and Thm 3.4 does not use
any. Prop 25 explains why those would fail for Jensen-type forcing.

**FIX A.** The proof is written for P_λ, the countable-support iteration
with names. Schilhan's conditions in Thm 3.4 are closed sets with perfect
fibres (Def 2.5), which §7f calls a *representation* of S^{*ω₁}. The
application should say in one sentence how the two are tied. Either:

- S^{*λ} is by definition the countable-support Sacks iteration (the
  notation suggests this, and §7f reads Def 2.5 / Fact 2.6 as a dense
  representation). Then the closed-set condition is a condition of P_{ω₁},
  or is equivalent to one, and the proof applies directly; or
- S^{*ω₁} is a separate poset that densely embeds into P_{ω₁}. A dense
  embedding e preserves "x forces Φ" for ground-parameter Φ in both
  directions: x ⊩ Φ iff e(x) ⊩ Φ, and 1 ↦ 1. So the conclusion transfers.

Either way the result holds. The missing sentence should be added,
together with the Def/Fact number that gives the link, once the paper is
reread.

## Notes

- This is cone homogeneity in the strong form: the whole quotient is
  isomorphic to every cone. The Codex note says this. Theorem 3.4 needs
  only the weaker form, "cones of densely many conditions are isomorphic".
- This referee has not checked a published citation for homogeneity of
  countable-support Sacks iterations. It is widely treated as folklore.
  Unlike the J4 sketch, the proof does not need one.
- Not rechecked here: the J4 rows other than 5b, Lemma 49 and fusion,
  Question F and F6′. None of them feeds into 5b.

## Counts

8 rows: **6 HOLDS, 2 FIX, 0 FAILS, 0 NOT CHECKED.** Both FIXes are wording, and both are applied to §7f in this PR.
Neither changes the mathematics. With FIX A written in, J4 item 5b can be
recorded as supplied and AI-refereed twice (Codex, then Claude), on paper
only. There is no Lean check and no human review.
