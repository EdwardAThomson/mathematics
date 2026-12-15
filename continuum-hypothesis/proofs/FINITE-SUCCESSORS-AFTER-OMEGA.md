# Continuum pricing at every finite successor beyond ℵ_ω

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](./README.md).

2026-12-14. **Candidate paper proof.** Based on main
`f4a3118988839702606d5a9ba3cc35110fc8c890` after #211.
The [route](ALEPH-OMEGA-PLUS-ONE-ROUTE.md) and
[Lemma M](LEMMA-M-ALEPH-OMEGA-PLUS-ONE.md) supply the bottom construction.
The new steps are the high stationary targets, a family of almost-disjoint
sets supplied by the preceding layer, and a universal test for erroneous
marker guesses. The checklist
isolates the proof obligations for an independent referee.

**Review update, 2026-12-15.** Claude reported one AI paper pass on
the new argument for d = 1 and every fixed finite d, with four wording
fixes and no failures. The clarifications are in §§3 and 6. The author
follow-up below checks the inherited inputs against PR #220 at
`88065817770c63e3c87a12a8473a1d358af008a0`. An independent review of
those inputs remains open.

## 1. Statement and strategy

Fix a positive **finite** d. In L put μ = ℵ_ω, λ_i = ℵ_{ω+i} for
1 ≤ i ≤ d+1, and K = λ_{d+1}. Write θ_n = ℵ_n for finite n.
The first new case d = 1 has host λ₁ and continuum λ₂.

**Candidate theorem.** For each such d there is a parameter-free Π²₁
sentence A_d with ZFC ⊢ A_d → c = ℵ_{ω+d+1}, and
Con(ZFC) → Con(ZFC + A_d). This is a scheme of sentences, one per d.

The old countable chunks on μ produce λ₁ mutually generic subsets of ω₁.
They cannot directly index λ₂ distinct ground countable chunks, since
μ^ω = λ₁ in L. Use their **initial segments** to obtain λ₁ almost-disjoint
unbounded subsets of ω₁. This lets us code a club at λ₁ into a subset of
ω₁ in one step, avoiding an almost-disjoint step based at μ. A new layer
of λ₂ independent marker bits, pinned by stationarity at λ₁, now supplies
λ₂ subsets of ω₁. Repeat finitely often.

A real coding a club at a high host needs access to the preceding marker
pattern. The sentence universally guesses all patterns together. A false
guess admits a local objection at its first error. For the true patterns
no objection works, so a real must instead supply the switch witnesses.
Section 6 verifies both directions of this quantifier argument.

## 2. High targets and the plain kill products

Work in L. At every λ = λ_i, 1 ≤ i ≤ d, write λ = ρ⁺. Use Jensen's
square at ρ and diamond on stationary subsets of λ in L. These classical
inputs are assumed. Fix a coherent square sequence C_δ with order types
at most ρ. On E^λ_{ω₁} above ρ, press down δ ↦ otp(C_δ) to obtain a
stationary constant slice S. It is nonreflecting at every ordinal of
uncountable cofinality below λ. Indeed along the limit points of C_β the
order types strictly increase by coherence, so at most one hits this
slice. This works even when ρ = μ.

Diamond on S gives λ⁺ stationary targets S_t ⊆ S with pairwise bounded
intersections. For each distinct ground subset A of λ take the points
where the diamond guess equals A ∩ δ. Two guesses separate beyond the
first disagreement. Use the canonical constructible choices throughout.
Index the targets by t = (α,k,γ) in λ⁺ × ω × ω₁. In particular the whole
indexing rule works by taking the α,k,γ-th ground subset in a fixed
L-definable enumeration. As in route §3.1, use rank in the stage-respecting
constructible well-order on P(λ) in L, with ordinal index
ω₁·(ω·α+k)+γ. Each rank and its initial segment are available in L_{λ⁺}.
Use least square and diamond witnesses and the least stationary slice
over L_{λ⁺}, which contains every constructible subset of λ and the
required sequences. Use these definitions also when interpreting them
inside the larger L_K.

Let P(F) be the ground product over any ground subfamily F, with supports
of size < λ. At t shoot a club disjoint from S_t by closed bounded sets
ordered by end-extension. Empty coordinates are top. We need the full
family and the family with one specified index omitted.

**Lemma 1.** P(F) is countably closed, < λ-distributive and λ⁺-cc.
It preserves every omitted target.

Countable closure follows because suprema of strictly increasing
ω-sequences have cofinality ω. The generalized Δ-system lemma applies
at λ⁺ since λ^{<λ} = λ in L. A coordinate has at most λ values by GCH. The full product has size
at most λ⁺ since (λ⁺)^{<λ} = λ⁺ in L.
Thin on the common root and unite the disjoint tails. This gives λ⁺-cc.

### 2.1 Distributivity, including the singular predecessor

Here is a block argument to avoid assuming μ^{<μ} = μ. For a regular
ω₁ < τ ≤ ρ with τ^{<τ} = τ, meet any τ dense open sets below any p.
Take M elementary in a sufficiently large H(χ), of size τ, closed under
sequences of length < τ, containing p, the poset, λ, the dense list and
all ordinals below τ. Put δ = sup(M ∩ λ). Regularity of λ gives δ < λ,
and closure and elementarity give cf δ = τ. Fix a club E in δ disjoint
from S by nonreflection. The club can be external to M.

Build τ descending conditions in M meeting the list. At each successor
first meet the next dense set in M. The supremum of **all** current
coordinate maxima is bounded below δ since their supremum is a definable
ordinal below λ in M. Choose a point of E above that bound and the
current term of a fixed cofinal sequence in δ. Then choose a successor
ordinal in M ∩ δ above this point and append it to every active
coordinate. This last operation is in M using only the chosen successor
and the condition. Include the previous chosen successor in the bound
even on an empty support.

At each nonzero limit take the unions and append the supremum of the
chosen successors to each active coordinate. Every active coordinate
has been active on a tail, and the interleaved E points have the same
supremum. Thus the appended point avoids S, also at the last step
where it is δ (cf δ = τ). Supports remain of size < λ. At proper limits
the sequence is in M by closure, so the recursion continues in M. The
last condition meets all the dense open sets.

For regular ρ take τ = ρ. For ρ = μ divide a list of μ dense open sets
into countably many blocks of sizes θ₂, θ₃, … . Apply the argument anew
below the preceding bound for each block, then use countable closure.
This handles every list of length < λ by reindexing and padding.

### 2.2 Omitted targets

Fix t₀ outside F, a condition p and a name for a club in λ. For a support
B ⊆ F of size < λ define b(B) < λ bounding every S_t ∩ S_{t₀}, t ∈ B.
Such a bound exists by regularity, even for supports of size ρ.

We give details of the elementary-model step since closure under all
countable sequences of a model of size μ cannot be assumed. Take an
elementary model M of size ρ containing the data, with ρ ⊆ M and
M ∩ λ = δ ∈ S_{t₀}. Such intersections contain a club by a continuous
elementary chain. Include the square sequence, a fixed choice function on the relevant sets of conditions and
ordinals, and the forcing and name parameters. Take χ large enough to
contain these sets and the choice function. There is a cofinal
sequence (a_ξ : ξ < ω₁) in δ with each proper initial segment in M.
Indeed ν = otp(C_δ) ≤ ρ has cofinality ω₁. Use a cofinal
ω₁-sequence in ν chosen in M, and take the corresponding entries of C_δ.
Each bounded portion needed is obtained from C_β = C_δ ∩ β at a later
limit point β of C_δ. Here β < δ implies β ∈ M. The sequence as a whole
need not belong to M.

Starting at p, at step ξ choose the least extension deciding some point
of the named club above a_ξ, together with that point. Append a common
successor above a_ξ and all current maxima to the supported coordinates.
Use coordinatewise union with the suprema appended at countable limits.
Use fixed definable choices throughout. Every proper initial run belongs
to M by recursion from the corresponding initial segment of the a's.
In particular all decided points, bounds on maxima and b(support) are
below δ. At the end put δ on each coordinate of the union. Each such
coordinate appeared at some earlier step, so δ avoids its target by the
bound at that step. Every coordinate union is cofinal in δ. The final
condition forces δ into the club, proving preservation. ∎

The same initial-segment argument shows that a < ω₂-closed ground
forcing preserving λ regular preserves each of these stationary targets.
Use its chosen lower bounds at all countable limits and at ω₁, omitting
the operations on maxima and supports. The argument works in intermediate
models with the same square sequence and the stationary target, using
their own choices of M and well-order.

## 3. Combining the layers

At high layer i let R_i consist of countable partial assignments of
bits to its triples. Use the switched order of Lemma M §1.4 on
R_i × P(F_i), where F_i is the full index family. An extension respects
the old club field at each index unless its new bit is explicitly zero.
The projection from the plain product restores the old club fields on
those zeros. Their number is countable. Below a forced zero the same
projection works from the product omitting that index. These are exactly
Lemma M §§2.1–2.2 with the high support bound. At a one-bit the coordinate
filter meets every ground dense set by single-coordinate refinement,
so its union is a club missing the target.

Take the finite product of these switched layers and the bottom switched
forcing of Lemma M. The bottom index set is the node set N of route §3.1.
Call its pattern Z₀ and the high patterns Z_i. The full product is countably
closed. To prove preservation project from the plain product, using the
omitted-coordinate version for the target under consideration. Work in
this order in the plain product.

1. **High kill products in descending host order.** Each earlier product
   adds no sequences of ordinals shorter than its host. At the next host
   λ there are therefore no new subsets of λ, and λ^{<λ} = λ
   still holds. More explicitly, the argument of Lemma 1 runs again:
   the poset and supports are unchanged, the square sequence and target
   stationarity remain, and the small closure exponents are unchanged.
   New lists of dense sets are handled by taking M in the current model.
   Regularity of λ⁺ is preserved by the preceding stages. Each lower
   high product has the chain condition at every strictly higher host,
   so it preserves the stationary targets left unkilled at all those
   higher hosts. At its own host Lemma 1 handles any omitted target.
   At the end all cardinals
   and cofinalities are preserved and there are no new sequences of
   ordinals of length < λ₁.
2. **Bottom plain product 𝐏 of Lemma M.** Use its dense fully ground
   presentation. Each condition is coded by at most μ ordinals via the
   node fields and supports. The high products added no such sequences.
   The forcing and the proofs at finite cuts are unchanged. More precisely,
   for the count of ground forms we still have μ^ω = λ₁ and λ₁^ω = λ₁.
   Each local finite iteration admits the same dense ground pairs,
   using exactly the old membership and end-extension tests. At a
   cut j the ground Up forcing is still < θ_j-closed, the same safe
   models can be built with θ_{j−1}^{<θ_{j−1}} = θ_{j−1}, and the
   lower quotient proof uses only the unchanged small sequences.
   Thus the proof in Lemma M §§3.1–3.5 works including for a deleted
   bottom node. In particular λ₁ stays regular. The dense size λ₁
   preserves stationary sets at every higher host λ_i, i > 1.

   **At λ₁ the size bound alone would be insufficient.** Split at j = 2
   as in Lemma M §3.1. The upper factor U₂ is < ω₂-closed and preserves
   regularity of λ₁ since it is a projection of the bottom forcing.
   Apply the final paragraph of §2.2 to the omitted target at λ₁.
   The middle ground product M₂ has size at most θ₂ in L, hence is
   λ₁-cc. The actual lower quotient is θ₂-Knaster by Lemma M §3.4.
   These last two steps preserve the target as well.
3. **All bit forcings last.** Their finite product has the same
   countable conditions and is ω₂-Knaster by CH and the Δ-system
   argument. It preserves the stationary sets in question. The
   low chunk lemma of #211 gives λ₁ pairwise distinct subsets of ω₁,
   using the slots (α,0). At high layer i the sections
   X^i_{α,k} = {γ : Z_i(α,k,γ) = 1} are independent Cohen subsets of
   ω₁ with countable conditions. Finite tuples are generic by the
   coordinate product, and unequal sections differ by density.
   Use the top sections at i = d for the Jech trees via the fixed
   constructible dense isomorphism of route §3.1. For any finite
   tuple, force all remaining bit coordinates first. There are no new
   countable sequences over L, so the Jech presentation is unchanged.
   Jech's finite-product argument gives Suslinity in the full model.

Pull preservation down through the projections. For an omitted target
work below its forced zero with that coordinate deleted. For a selected
target use its actual club. Thus at every layer the true one-bits are
exactly the nonstationary targets, and all finite products of distinct
top trees are Suslin. The bottom one-bits also have the sets Y_t ⊆ ω₁
decoding their clubs by Lemma M §1.2. The dense size of this combined
stage is at most K by GCH in L. Since no countable sequences were added,
K^ω = K and CH still holds.

## 4. Coding high clubs without a singular base

For 1 ≤ i ≤ d take λ_i distinct subsets of ω₁ from the preceding
layer, using the low chunk sections for i = 1 and the sections at
(α,0) of layer i−1 otherwise. View each as a binary sequence f_η.
Fix the ground constructible bijection h from countable binary strings
onto ω₁. Define

    B^i_η = {h(f_η ↾ ξ) : ξ < ω₁}.

All strings here are ground strings by countable closure of the combined stage. Each B^i_η
has size ω₁. Two different sequences share at most countably many
initial segments, so the intersections are bounded. The very same rule
computes the same sets later, even if new reals are added, since h is
the fixed ground map.

For every active high index t at layer i let C_t ⊆ λ_i be its club.
Code it by a subset Y_t of ω₁ using the persistent-side forcing
of Lemma M §1.2 with this B-family. Conditions have a countable
bounded stem in ω₁ and countable protected side set in C_t. End-extend
stems and enlarge side sets, avoiding the formerly protected sets on
new points. For η ∈ C_t adding η to the side is dense. For η outside
C_t, arbitrarily high points of B^i_η avoid all countably many protected
sets. Thus

    η ∈ C_t  iff  Y_t ∩ B^i_η is bounded in ω₁.

Take the countable-support product over all these indices at once.
It is countably closed by unions, and ω₂-Knaster by a Δ-system on
supports and agreement of the countable root stems (CH). Side sets
unite freely at equal stems. Thus all cardinals, cofinalities and
the stationary pattern survive. Countable closure preserves the Suslin
products. All Y_t, including those at the bottom, are now available.
The collection has at most K indices. K^ω = K still holds.

## 5. Real codes and the final iteration

First code each active Y_t by a real r_t with the fixed ground
almost-disjoint family on ω of length ω₁ from #113. Use the finite-support
product of the usual finite-stem posets. A Δ-system with equal root stems
proves Knaster at ω₁, hence preservation of ccc for the product with
each unused finite tree product. The normal splitting argument of
[#112 §2](reviews/J2-STAGE-ONE-ITERATION-NOTES.md) preserves Suslinity.
This product has size ≤ K. Nice names and K^ω = K before it give
K^ω = K afterwards, by counting names for countable sequences of
ordinals below K. The real codes remain valid in all later extensions.

Run #112 §§2–5 for K blocks using the top trees. Schedule every real,
including those added by the codes. For x add a Cohen partner y and
switch the countable slots according to Δ(x∗y), then pack the switch
witnesses by the usual almost-disjoint real code. No marker data need
be included at this substep. Each prefix has ≤ K nice real names,
every countable support is bounded below K, and recurring bookkeeping
processes every real. Normality and splitting, the product argument
for branch switches, Baumgartner specialization and the finite-support
limit argument are precisely those of #112. This gives c = K and
preserves all marker states. Every real now has switch witnesses at
some block, and every killed target has a real decoding its club given
the true preceding patterns.

## 6. The sentence and its upper bound in arbitrary models

Use [#113 §§3–4](reviews/J2-COHERENT-CERTIFICATE-GUARD-NOTES.md) and
[#121 §5](reviews/ALEPH-OMEGA-SUCCESSOR-BUNDLED-CODING-NOTES.md).
Extend the countable list of finite cardinals and their supremum by
d+1 successive cardinal labels. For a valid U, use the represented L_K
and the lower represented levels for all canonical ground choices.
Alignment universally rules out injections of each successor into
its predecessor, including λ₁ into μ. In the range c ≥ ℵ_{ω+d+1}
a genuine U exists by labelling L_{c+ω}. The constructible cardinal
labels are correct because H_K^L = L_K supplies all smaller bijections.
Alignment therefore identifies them with the ambient cardinals by
induction and supremum at ω. These arguments are the same as for
#211 with finitely many more successors.

Universally quantify a tagged tuple W of guessed one-bit sets on all
layers. Restrict W to the labelled index domain of each layer (N at
the bottom and λ_i⁺ × ω × ω₁ at layer i). Ignore all other entries,
including when comparing patterns for equality. Interpret sections,
chunks, B-families and trees from W. For arbitrary guesses use the
image of just those initial strings in the domain of h, and use the
union of the trees read from ground dense conditions contained in the
guessed section. These are total label predicates even for nongeneric
guesses. Require a branch to be a chain meeting every level below
the aligned ω₁, and specialization to be injective on comparable
distinct nodes. Only simultaneous incompatibility of these witnesses
is needed in arbitrary models.

For every real x demand a real s giving one of the following alternatives.
The alternative, layer, relevant labels and real witnesses are fields of s.

1. **Spurious one.** A designated one-bit of W has a stationary target.
   Every ambient club challenge D on its host must meet that target.
2. **Missing one.** A designated zero-bit has a real code for a club
   disjoint from its target. Decode Y_t by finite intersections. At a
   bottom node use the universal finite-cascade transcript of Lemma M
   §4.1 for this node. At a high node use the bounded-intersection
   predicate of §4 with B computed from the preceding guess. Test that
   the decoded set really is closed unbounded and misses the target.
3. **Switch witnesses.** Give a block label α < K, partner y and real
   code for the required witnesses on all top trees at α according
   to Δ(x∗y), as in #211 with the trees read from W_d.

In symbols, with J the alignment challenge and T the transcript,

    σ_d = ∀U,J,W ∀x ∃s ∀D,T
          [Valid(U) → (Align(U,J) ∧ Alternative(U,W,x,s,D,T))].

For a bottom missing-one claim use the implication from a correct
transcript to the club test. The base row and the recurrence uniquely
determine a transcript, which exists by finite recursion at that node.
Check all tags and ranges outside this implication. For a high claim
the membership predicate for the decoded club can be substituted
directly in the club test. Each string comparison uses the labels of
a ground string and real or ordinal quantifiers only. No genericity
test or existential set of reals occurs in these checks.

For fixed U,J,W,x the last two quantifiers are equivalent to
∀F ∃s with (D,T) replaced by the section F_s. If every s admits a
refutation, choice collects the refutations into one tagged set of
reals F. Move ∀F before ∀x. Thus σ_d is Π²₁. Conjoin the lower bound
c ≥ ℵ_{ω+d+1} to get A_d. Its negation is the Σ²₁ census for c ≤ ℵ_{ω+d}:
iterate the proper-initial-segment well-order census d times above
the countable-cover census for μ from #121 §5. All witnesses are
tagged by finite paths of real endpoints in one set of reals. AC gives
the witnesses in the forward direction, and induction gives the converse.

**Soundness.** In any model of A_d fix a genuine U and take W to be
exactly the ambient nonstationary targets at each layer. This tuple
is a set of reals by the labelling. Alternative 1 fails by a club
challenge. For a well-typed bottom claim in alternative 2, every ZFC
model can form the correct transcript from its decoded base row by
finite recursion along the chosen node's layers. Coding those rows on
U's labels gives a challenge T in that model, so the transcript
implication must pass on its true antecedent. At a high layer the
club test is direct. In either case success would produce an actual
club missing a stationary target, which is impossible.
Hence every real has alternative 3 for the very same W. Distinct x
produce patterns disagreeing on some slot even with different partners
by the even-bit coding of x and the injective Δ rule in
[CH-PRICE §5k](CH-PRICE-BOTH-SIDES.md).
At a shared block this would specialize an uncountable chain into ω.
Least admissible blocks inject the reals into K, as required.

**Realization.** In the model of §5, fix any valid U and any W.
If W is correct, the switch certificates work. Otherwise inspect the
bottom layer 0 first, followed by layers 1 through d in increasing
order. Choose any differing index in the first incorrect layer.
A false positive
has a stationary target, so alternative 1 works. For a false negative
the real r_t exists by §5. All earlier layers are correct, so its
decoded club is the actual club by §4 or the bottom recurrence.
This gives alternative 2. The selected witness works against all
challenges. There is no need to certify the correctness of earlier
layers inside s. First error is used only in this external argument.
This proves the candidate relative-consistency claim. ∎

## 7. Author check of the inherited inputs

- **#211, route Lemma 3.2.** At the bottom we use distinct sections
  for the family in §4. For two slots the saturated chunk projection
  meets the dense requirement of different values at a fresh γ.
  These differences persist in the switched extension since both
  sections are computed from its own Z₀. The top trees come from
  the separate coordinate factorization in §3, step 3.
- **Lemma M §§2–3.** After the high factors there are no new sequences
  of length ≤ μ of ground objects, by ground well-ordering. Hence the
  small support and field arguments still apply. In the actual lower
  quotient the common upper restriction is taken in the generic filter.
  At the root of the Δ-system, equal stems permit unions of protected
  sides without adding a forbidden point. Stationarity at λ₁ uses
  the extra U₂ argument of §3, step 2.
- **#113 §§3–4.** A valid code has a well-founded collapse since a
  descending ω-sequence of real labels would itself have a real code.
  The level and satisfaction tests recover the actual L levels by
  induction. In the range of the lower bound, the collapse has height
  at least c and contains the required cardinal labels. All smaller
  constructible bijections are available by H_K^L = L_K. Thus every
  valid code reads the same ground choices. Ambient injections are
  tested separately by J, as required even for nonconstructible graphs.
- **#112 §§2–5.** The preliminary Knaster product preserves ccc of
  each unused finite product U. At a branch switch use ccc of T × U.
  At a specialization switch, forcing with U leaves T Aronszajn by
  splitting and ccc. The finite specializing conditions are unchanged,
  so Baumgartner's theorem there gives ccc of the specializing poset
  times U. At limits, decide compatibility below a prefix past the
  finite Δ-system root and combine disjoint tails. For bookkeeping
  it suffices to well-order a set containing the possible finite
  condition labels and nice names. The count in §5 permits K names
  per prefix even when the continuum has already reached K.

## 8. Scope and independent checks requested

The new case is d = 1. Verify especially §2.1 at μ of cofinality ω,
the square initial-segment argument in §2.2, the bottom U₂ factor in
§3 and the quantifier order in §6. The finite induction also needs the
ground-product argument in §3 to work after all higher factors.
The proofs use Jensen square and diamond in L, the Jech tree facts and
the cited internal forcing templates as inputs. No novelty claim or
formal verification is made.

The next limit index ω·2 has countable cofinality. The finite argument
does not give a product or a certificate at ℵ_{ω·2+1}. In particular
the descending order of the high factors has no first factor for an
unbounded ω-list. A new preservation proof would be needed there.
