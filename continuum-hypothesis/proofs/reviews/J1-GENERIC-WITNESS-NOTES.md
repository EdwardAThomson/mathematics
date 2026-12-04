# J1 follow-up: the CH-compression chain and generic witnesses

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Started 2026-11-30. Seventh bounded J1 pass. It takes up Follow-up 2 of
`J1-INFINITE-PREFIX-NOTES.md` (PR #90, unmerged when this was written; read
from branch `claude/project-thread-uu75ea`). Frozen checklist:
`J1-GENERIC-WITNESS-CHECKLIST.md` (three passes, then this write-up). This is
an originating-agent paper argument. It is not Lean-checked and has not been
independently refereed; Codex row **J26** asks for that.

*Codex review J26 applied 2026-12-01* (report
`reports/J26-j1-generic-witness.md`, 3 HOLDS, 3 FIX, 1 NOT CHECKED,
0 FAILS). Item 2: Theorem G_λ's proof now spells out the forcing-data
capture (carried over from J24 item 1), the ordinal-cutoff algebras, the
first-opened-disagreement invariant, the finite-`λ` schedule and the
outer-model reading of `F` and `q′` (§3). Item 5: Proposition 3's
Vopěnka generic is OD from `r` and `t` together, with the membership
filter described (§4). Item 7: the residual in §6 (and the summary) no
longer claims a `Π¹₂` or "Jensen-type" shape; it states only what
Corollary V and Corollary 9 give.

Sources read: `CH-AS-COMPRESSION.md` §§6★, 7a (Theorem 8, Corollary 9),
7c (Lemma G′, Theorem 16), 7o (Theorem 41, Prop 42), 7p, 7q (Lemmas 47–49,
Theorem 50), 7r; `reviews/reports/J4-PR54-main-chain-b.md` (PR #87);
`reviews/J1-J2-DEPENDENCY-STATUS.md`; `J1-INFINITE-PREFIX-NOTES.md` on PR #90's
branch. Vopěnka's theorem and the intermediate-model theorem are cited from
the standard statements, not re-read.

## Plain-language summary

The proof route for the headline conjecture ("a `Π¹₃` axiom that implies CH
implies that some real constructs all reals") needs one thing from J1:
when a `Σ¹₂` set `Y` contains a strongly new sequence, some iteration
condition must force the Sacks generic into `Y`. PR #90 proved this when the
strongly new sequence comes from forcing (Theorem G). This pass asks
whether the rest of the chain only ever uses such forcing-built witnesses.

**Answer: not as written, but nearly.** The chain uses exactly one witness:
the strongly new sequence `z` that Theorem 41 (step 3) builds by hand inside
the universe `W`, choosing each term arbitrarily outside `L[r, earlier
terms]`. Nothing makes that choice generic. Theorem 50 and Lemmas 47–49 use
no other witness the chain depends on. They were only a proof of `M_λ`, and
J4 showed Theorem 41 needs less than `M_λ`.

But step 3 has freedom in how it picks the terms, and in two situations it
can pick them so that `z` is generic:

1. **`W` is built by forcing over some `L[x]`** (every test model in the
   project is). Then every real of `W` is generic over `L[x, r]`, by the
   intermediate-model theorem, so the hand-built `z` already is.
2. **Vopěnka's theorem.** Every real is generic over the inner model
   `HOD_r` of sets ordinal-definable from `r` (computed inside `L(ℝ)`). So if
   `L(ℝ)` always has reals that are not ordinal-definable from a given real,
   step 3 can choose terms outside `HOD_r[earlier terms]`, and `z` is generic
   and strongly new over that inner model.

In both cases Theorem G′ closes Theorem 41, once Theorem G is extended from
length `ω` to every countable length (sketched below; the fusion carries
over unchanged, and the output is directly the condition Theorem 41 needs,
with no detour through `E`, `R6` or `I_ω`).

**Consequence, conditional on that extension and on the earlier unrefereed
links.** If a `Π¹₃` sentence `σ` implies CH, then `σ` implies that some
real `s` makes every real ordinal-definable from `s` inside `L(ℝ)`. The
conjecture asks for the stronger "every real is constructible from `s`".
So the gap between what the chain now proves and the conjecture is the gap
between "ordinal-definable from `s` in `L(ℝ)`" and "constructible from `s`".

**The exact step that is still open** is Theorem 41 step 3 in a universe
`W` that satisfies `σ`, has no real constructing all reals, is not a
forcing extension of any `L[x]`, and has a real `s` with every real
ordinal-definable from `s` in `L(ℝ)`. By the note's own Corollary 9, such a
`W` has no sharps of reals. So the sharp-type sequences that PR #90 left
open cannot occur there. What would have to occur is a strongly new
sequence with infinitely many coordinates that are ordinal-definable from
their predecessors (inside `L[r, z]`) but not constructible from them, with
`ω₁` never collapsed. Nothing more specific follows: no projective bound on
those definitions and no claim about every coordinate (Codex J26 item 7).
A Jensen-type construction is one heuristic guess at such a universe. No
such universe is known; none is ruled out.

## 1. Inventory of witnesses (checklist item 1)

The route is Theorem 50 (`M_λ`) → Theorem 41 → Corollary (Lemma G′) →
Theorem 16 (+ Schilhan Cor 3.5) → conjecture. Every place a strongly-new
sequence appears:

| Place | What it does with a strongly-new sequence | Needed by the chain after J4? |
|---|---|---|
| Thm 41 step 2 | Applies `M_λ` (or J4's (P_λ)) contrapositively: no condition forces `s̄ ∈ Y`, so `Y ∩ [q]` has no strongly-new member | **Yes.** This is the only consumer. |
| Thm 41 step 3 | *Builds* a strongly-new `z ∈ [q] ∩ W` from `H`, by an arbitrary choice of `y_β ∉ L[r, z↾β]` | **Yes.** This is the only witness the chain feeds to step 2. |
| Prop 42 (finite `n`) | Applies Mansfield–Solovay to `z₀` | No. Finite case, separate (J11). |
| Prop 43, case (a) | Builds generics directly; no strongly-new input | No. Superseded by §2 below in any case (Cor 9 forbids case (a) in models of `σ`). |
| Props 44–45, Lemma 48 | Survival of a strongly-new `z` through a derivative | Only inside the proof of `M_λ`. |
| Lemma 49, Thm 50 | Fusion from a nonempty derivative | Only to prove `M_λ`. J1 found Lemma 49 false as stated. |
| Lemma G′, Thm 16, Cor 3.5 | No witnesses; sentences only | No. |

J4 (PR #87, "A weaker antecedent suffices") showed Theorem 41 consumes only

> **(P_λ)** if `Y ∩ [q]` contains a sequence strongly new over `r`, then some
> `S_λ`-condition `q′ ≤ q` in `W` forces `s̄ ∈ Y`,

and only for the single `z` of step 3. So the question "is every downstream
witness generic?" reduces to: **can step 3 choose `z` generic?** Theorem 50
and Lemmas 47–49 drop out of the chain entirely if it can.

## 2. The step-3 witness as constructed (checklist item 2)

Step 3 picks `y_β` with only one constraint, `y_β ∉ L[r, z↾β]`, and sets
`z_β = h_{z↾β}(y_β)`. Nothing prevents, say, `y₀` from being a non-generic
real over `L[r]`, and in an arbitrary `W` there need not be any real generic
over `L[r]` for any forcing that adds an ω-sequence of new reals.

Two facts from the note restrict where this matters. Theorem 16 applies
Theorem 41 to a `W ⊨ σ + H` with ZFC + `σ` ⊢ CH. By **Corollary 9** (§7a),
such a `W` satisfies, for every real `r`:

- `ω₁^{L[r]} = ω₁`, so no real has a sharp;
- there is no Cohen real, random real, or `S^{(ω)}`-generic over `L[r]`.

So the easy generic witnesses (a Cohen real split into `ω` mutually generic
pieces, which would work whenever `ω₁^{L[r]} < ω₁`) are never available in
the universes that matter. **As written, the step-3 witness is not generic,
and the cheap repair is unavailable.** The question is whether some other
choice works.

## 3. Theorem G at every countable length (checklist item 3)

PR #90's Theorem G is for `Y ⊆ X^ω` and concludes `E`, which reaches a
forcing condition through `R6`. Theorem 41 needs every countable `λ`
(J4 item 4e), and `R6`/`I_ω` are set up only for `ω`. The cleanest fix is to
read the conclusion straight off the fusion.

**Theorem G_λ** [paper]. Let `λ` be countable, `r` a real coding `λ` and an
iterated perfect set `q ⊆ (2^ω)^λ`, and `Y ⊆ (2^ω)^λ` a `Σ¹₂(r)` set. Let
`N ⊨ ZFC` be an inner model with `r ∈ N`. Suppose that in `N` there are a set
forcing `P`, a `P`-name `ż` and `p ∈ P` with

  `p ⊩ ż ∈ Y ∩ [q]` and, for every `β < λ`, `ż_β ∉ V[ż↾β]`.

Then there is `F ∈ N`, continuous on `(2^ω)^λ`, such that `q′ = F[(2^ω)^λ]`
is an iterated perfect set (closed, with perfect fibre trees), `q′ ⊆ [q]`,
and `F(b) ∈ Y` for every `b ∈ (2^ω)^λ` in every outer model of `N`. In
particular `q′`, read in any outer model `W ⊇ N`, is an `S_λ`-condition
below `q` that forces `s̄ ∈ Y`.

*Proof.* PR #90's proof extended (not merely renumbered: the `ω` result
does not by itself give an arbitrary countable order type), with
coordinates indexed by `β < λ` instead of `n < ω`. The changes:

- *Capture (Codex J26 item 2, carrying over J24 item 1).* Work in `N`. Take
  the countable elementary submodel of `H_θ^N`, `θ` regular and large,
  containing `P`, `ż`, `p`, `q`, the code of `Y`, a real code (enumerating
  function) for `λ`, so that the collapse fixes every coordinate of `λ`,
  and the forcing data of `J1-INFINITE-PREFIX-NOTES.md` §2: the sequence of
  canonical algebras `B_β`, the sets of nice `B_β`-names for reals, and the
  name for a real witness with a well-founded ranking for membership in
  `Y ∩ [q]`. Let `𝕄` be the collapse.
- `B_β` is the complete subalgebra of `RO(P)^𝕄` generated by the Boolean
  bits of every coordinate `γ < β`, fixed for every `β` independently of
  which coordinates have been opened. At limit `β` this is the complete
  algebra generated by `⋃_{γ<β} B_γ` (both generating families have the
  same complete closure), and it gives exactly the intermediate extension
  for the prefix `ż↾β`. Projections
  `π_β` satisfy `π_γ ∘ π_β = π_γ` for `γ ≤ β` and
  `π_β(b ∧ a) = π_β(b) ∧ a` for `a ∈ B_β`. These are all that #90 uses.
- The splitting Claim at coordinate `β` is word for word #90's at `n`, with
  `c* ∈ B_{β+1}` defined internally as the complement of the join of
  `⟦ż_β = σ⟧` over nice `B_β`-names `σ` (as in `J1-INFINITE-PREFIX-NOTES.md`
  §2, Step 1), `c ∈ B_β`, `a⁰, a¹ ∈ B_{β+1}`.
- Fix an enumeration `⟨β_k⟩` of `λ` in `N`. At stage `k` the open coordinates
  form a finite set `F_k = {β_0, …, β_{k−1}}`, and a node assigns a binary
  string `σ_γ` to each `γ ∈ F_k`. Nodes `σ, τ` *agree below `β`* if
  `σ_γ = τ_γ` for all `γ ∈ F_k ∩ β`. Invariant (I): if they agree below `β`
  then `π_β(p_σ) = π_β(p_τ)`. Since `π_γ ∘ π_β = π_γ`, it suffices to keep
  (I) at `δ` = the first coordinate of `F_k` (in ordinal order) where `σ`
  and `τ` differ; equality at `π_δ` projects down to every cutoff `≤ δ`,
  including cutoffs that have not been opened. When `p_σ` is strengthened
  to `p′`, meet each other node `τ` with `π_δ(p′)`, where `δ` is the first
  disagreement of `τ` with `σ`. #90's same-class and different-class
  calculations use only the order of these cutoffs, so the bookkeeping is
  #90's with the finite linear order `F_k` in place of `{0, …, k−1}`.
- Opening `β_k` inserts it into `F_k` in ordinal position. All nodes get the
  empty string there, so inserting `β` below earlier opened coordinates
  creates no new disagreement and (I) is preserved. Then split it: form
  classes by agreement through `β` on the opened coordinates and use the
  common projection to `B_{β+1}`. The two child pieces have the same
  projection to `B_β`, so children with opposite new bits agree below `β`;
  same-bit children keep any later equality by meeting their parents with
  the same `B_{β+1}`-element; a pair from different old classes already
  disagrees at or below `β`. This holds even when the next opened
  coordinate is far above `β + 1`.
- *Schedule.* Once a coordinate is opened, split it infinitely often and
  decide ever longer prefixes of its output. For finite nonzero `λ`, stop
  opening coordinates once the list is exhausted and keep splitting every
  opened coordinate while meeting the dense sets; `λ = 0` is trivial.
- Strengthening, class-wise splitting, meeting the `k`-th dense set of `𝕄`
  and deciding `ż_γ↾k` for `γ ∈ F_{k+1}` are as in #90.

Reading off: for `b ∈ (2^ω)^λ` the nodes `(b_γ↾·)_{γ ∈ F_k}` give a
decreasing sequence generating an `𝕄`-generic `G_b`; put `F(b) = ż^{G_b}`.
As in #90, `F` is continuous, nonanticipating (`F(b)_β` depends only on
`b↾(β+1)`, by (I) at `β+1`), and fibre-injective (if `b, b′` first differ at
`β`, then `F(b)_β ≠ F(b′)_β`). So `F` is injective, hence a homeomorphism
of the compact space `(2^ω)^λ` onto `q′`. Fibre injectivity uses the split
at the first differing bit of the specified coordinate, not just global
injectivity. For each `β` the map
`b↾β ↦ F(b)↾β` is a homeomorphism onto `q′↾β`, and the fibre of `q′` over
`F(b)↾β` is the injective continuous image of `x ↦ F(b↾β ⌢ x ⌢ …)_β`, a
perfect set depending continuously on `F(b)↾β` (joint continuity on the
compact input product gives continuity in the compact-set topology, hence
of its perfect-tree code, each finite cylinder being clopen). So `q′` is closed with
perfect fibre trees, which is an `S_λ`-condition by J4 item 4a (Schilhan
Def 2.5, Fact 2.6). `q′ ⊆ [q]` because `p ⊩ ż ∈ [q]` and `[q]` is closed.

Containment: in any outer model, `F` and `q′` are read through their
continuous and compact-set codes in `N`, not as the old graphs with
enlarged domains. For any `b`, `G_b` still follows the ground finite
instructions and meets the same ground list of dense sets of `𝕄`, so it is
`𝕄`-generic and `𝕄[G_b] ⊨ F(b) ∈ Y`. The captured real witness and
well-founded ranking persist to the outer model, so `F(b) ∈ Y` there;
membership in the closed body `[q]` persists by the fixed code of `q`. Applied in `W[s̄↾λ]`:
`s̄ ∈ [q′]` gives `s̄ = F(b)` for some `b`, so `s̄ ∈ Y`. ∎

G_λ needs neither `E`, `R6`, `I_ω`, nor `H`. For `λ = ω` it reproves
PR #90's Theorem G′ in the form J4 asks for.

## 4. When step 3 can choose a generic witness (checklist item 4)

Call `(N, z)` a **generic witness for `r`** in `W` if `N ⊨ ZFC` is an inner
model of `W` with `r ∈ N`, `z ∈ [q] ∩ W` is in a set-generic extension
`N[G] ⊆ W` of `N`, and `z_β ∉ N[z↾β]` for every `β < λ`.

**Lemma 1 (Theorem 41 with a generic witness)** [paper]. Let `W ⊨ ZFC`, and
let `q, f, θ, Y, r` be as in Theorem 41's proof (so `q ⊩ θ(f(ṡ))` and
`Y = {z ∈ [q] : ¬θ(f(z))}`). If `W` contains a generic witness `(N, z)` for
`r`, then `W ⊨ θ(f(z))`.

*Proof.* Suppose `z ∈ Y`. In `N[G]`, `z ∈ Y` by Shoenfield (`N[G]` contains
all ordinals), `z ∈ [q]`, and `z_β ∉ N[z↾β]`. So some `p ∈ G` forces the
hypothesis of G_λ for a name of `z`. G_λ gives `q′ ≤ q` in `N ⊆ W` forcing
`s̄ ∈ Y` over `W`, against `q ⊩ θ(f(ṡ))`. So `z ∉ Y`. ∎

So Theorem 41 holds for `λ` in every `W` that has a generic witness for every
relevant `r`. Two sufficient conditions:

**Proposition 2 (forcing-built universes)** [paper]. Suppose there are a real
`x ∈ W` and a set-generic extension `L[x][G]` of `L[x]` with
`W ⊆ L[x][G]`, and suppose `W ⊨ H`. Then for every real `r ∈ W` and every
`q`, `W` contains a generic witness `(L[x, r], z)`.

*Proof.* Run step 3 with `L[x, r, z↾β]` in place of `L[r, z↾β]` (`H` in `W`
applied to a real coding `x, r, z↾β`). Then `z_β ∉ L[x, r][z↾β]`. By the
intermediate-model theorem (Jech, Lemma 15.43 and Theorem 15.46 form),
`L[x][G]` is a set-generic extension of `L[x, r]`, and so is its
intermediate model `L[x, r][z]`. ∎

This covers every test model the note discusses: Cohen and random
extensions, the Sacks models `W_S` of length `ω₁` and `ω₂`, Jensen products,
and the countable-support Jensen iterations of §§7j–7n (all set forcing over
`L`). It also covers the Laver model left open by J1 X1 (set forcing over
`L`), as far as this step is concerned.

**Proposition 3 (Vopěnka)** [paper]. Write `HOD_s^{L(ℝ)}` for the sets
hereditarily ordinal-definable from `s` in `L(ℝ)^W`. Suppose

  **(H_OD)** for every real `s ∈ W`, `ℝ^W ⊄ HOD_s^{L(ℝ)}`.

Then for every `r` and `q`, `W` contains the generic witness
`(N, z)` with `N = HOD_r^{L(ℝ)}`.

*Proof.* `N` satisfies ZFC and contains `L[r]`. Vopěnka's theorem, applied
inside `L(ℝ)` (it is a ZF theorem about sets of ordinals) and relativised to
the parameter `r`: every set of ordinals of `L(ℝ)`, in particular every real
coding a sequence in `(2^ω)^λ`, lies in a set-generic extension of `N` by
the Vopěnka algebra, which is in `N`. Explicitly (Codex J26 item 5): in the
ZF model `L(ℝ)`, represent each nonempty `OD_r` set of subsets of `ω` by its
least ordinal-description code, ordered by inclusion; this order is
definable from `r` on ordinals, so it is in `N`. For a real `t`, the filter
of represented sets containing `t` meets every dense set of `N` (otherwise
the definable complement of the union of a dense family would be a condition
below none of its members), its bit tests recover `t`, and it is definable
from `r` and `t`. So `N[t]` exists by set forcing over the ZFC model `N`,
lies inside `L(ℝ)`, and uses no choice in `L(ℝ)`. Run step 3 in `W`, at stage `β`
choosing `y_β ∉ HOD_{r⊕t}^{L(ℝ)}`, where `t` codes `z↾β` (possible by
(H_OD)). If `z_β ∈ N[t]`, then `y_β = h_{z↾β}^{-1}(z_β) ∈ N[t]`. Every element
of `N[t]` is the value of an `OD_r` name at the Vopěnka generic determined by
`t` in this presentation, and that generic is OD from `r` and `t` together
(not from `t` alone). So every element of `N[t]`, and in particular every
real in it, is hereditarily OD from `r ⊕ t`, and
`y_β ∈ HOD_{r⊕t}^{L(ℝ)}`, a contradiction. For the whole countable sequence,
apply the same theorem to its real code, which is in `L(ℝ)`. ∎

(H_OD) implies `H`, since `L[s] ⊆ HOD_s^{L(ℝ)}`.

## 5. Consequence for the conjecture (checklist item 5)

**Theorem 4** [paper; conditional]. Suppose G_λ (§3), the J4 FIXes to
Theorem 41 and Schilhan Cor 3.5 (items 4b, 5b), and Theorem 16 as J4
reads it. Let `σ` be `Π¹₃` with ZFC + `σ` ⊢ CH. Then

  ZFC + `σ` ⊢ `∃s (ℝ ⊆ HOD_s^{L(ℝ)})`,

and ZFC + `σ` + `H` proves that `V` is not a set-generic extension of
`L[x]` for any real `x`.

*Proof.* Let `W ⊨ σ` with (H_OD). By Proposition 3 and Lemma 1, Theorem 41
holds in `W` for every countable `λ`, so `W ≺_{Σ¹₃} W[s̄↾ω₁]` (J4 item 4e).
Theorem 16 then puts `σ` into a model of ¬CH, a contradiction. So
ZFC + `σ` ⊢ ¬(H_OD). The second clause is the same argument with
Proposition 2 (Laver–Woodin ground definability makes it a first-order
statement). ∎

**Reading.** The conjecture's conclusion is `∃s (ℝ ⊆ L[s])`. Since
`L[s] ⊆ HOD_s^{L(ℝ)}`, Theorem 4's conclusion is a genuine weakening of it:
"every real is constructible from `s`" becomes "every real is
ordinal-definable from `s` in `L(ℝ)`". Equivalently, `L(ℝ)` has a wellorder
of the reals definable from `s` and ordinals. That is the precise amount by
which the chain falls short of the conjecture once J1's open case is set
aside. Literature not checked: whether this weakened statement already
follows from known `Σ¹₃`-absoluteness results was not searched for.

Sanity check against Prop 11: the model `W_S = L[G_{ω₁}]` (length-`ω₁`
Sacks iteration over `L`) is a set-generic extension of `L`, so Proposition 2
covers it, and Theorem 4 then says no `Π¹₃` sentence implying CH holds in
`W_S`. That agrees with the note: the CH-implying sentence Prop 11 finds in
`W_S` is `σ_count`, which is `Π¹₅`. Theorem 4 also predicts that its `Π¹₃`
conjunct `σ_lin` does not imply CH by itself; the note never claims it
does, so there is no conflict. (Whether `W_S` also satisfies (H_OD) was not checked; it
is not needed.)

## 6. The exact residual step (checklist item 6)

The chain now needs a non-generic witness only here:

> **Theorem 41, step 3**, in a universe `W` with
> (i) `W ⊨ σ + H` (so, by Cor 9, `ω₁^{L[r]} = ω₁` for all `r`, no sharps,
>     no Cohen, random or `S^{(ω)}`-generics over any `L[r]`);
> (ii) some real `s` with `ℝ ⊆ HOD_s^{L(ℝ)}` (else Prop 3);
> (iii) `W` not inside a set-generic extension of any `L[x]`, `x ∈ W`
>     (else Prop 2);
> (iv) more precisely, for the particular `r` of the proof, no generic
>     witness `(N, z)` over any inner model `N ∋ r`.

In such a `W`, a strongly-new `z ∈ [q]` that is not a generic witness has,
by PR #90's Corollary V, infinitely many coordinates that are
ordinal-definable from `r` and their predecessors inside `L[r, z]`, without
being constructible from them. By (i), there are no actual sharps of reals
in `W` (a sharp of any real `u` would give `ω₁^{L[u]} < ω₁`, contradicting
Cor 9), so sharps are unavailable both as coordinates and as an explanation
of the residual. So **PR #90's §4 sharp-type open case is irrelevant to the
CH chain.** That is all that follows (Codex J26 item 7): the necessary
condition on a residual witness is *infinitely many* OD-from-predecessor,
nonconstructible coordinates. Corollary V gives no uniform projective bound
on those definitions (in particular no `Π¹₂` or singleton presentation) and
does not say every coordinate is OD. *[Heuristic, not deduced:]* a
Jensen-type construction, with `ω₁` never collapsed and, unlike the
Kanovei–Lyubetsky models, the whole sequence not generic over any `L[x]`,
is one guess at what such a universe might look like.

No example of (i)–(iv) is known. Candidates would be universes `L[A]`,
`A ⊆ ω₁`, built by a `◊`-guided rigid construction that is not a forcing
over `L[x]`, or class-forcing extensions of `L` whose reals are not added by
set-sized pieces. Neither was attempted (stopping rule).

## 7. Status table

| Item | Status | Scope |
|---|---|---|
| Inventory: the chain consumes exactly one witness, Thm 41 step 3's `z`; Thm 50 and Lemmas 47–49 are only a proof of `M_λ` | **Done** | After J4's (P_λ) reading. |
| Step-3 witness generic as written? | **No** | Arbitrary choice; Cor 9 also rules out the Cohen repair in models of `σ`. |
| Theorem G_λ: G for every countable `λ`, output a condition forcing `s̄ ∈ Y` | **Proved** [paper] | Same fusion as #90 over finite sets of ordinals, with the capture and first-opened-disagreement set-up of Codex J26 item 2; no `E`, `R6`, `I_ω`, `H`. |
| Lemma 1: Thm 41 holds whenever a generic witness exists | **Proved** [paper] | Uses G_λ. |
| Prop 2: forcing-built universes over any `L[x]` have generic witnesses | **Proved** [paper] | Covers every test model in the note, and the Laver model. |
| Prop 3: (H_OD) gives generic witnesses via Vopěnka | **Proved** [paper] | Vopěnka in `L(ℝ)`, relativised; generic OD from `r` and `t` (Codex J26 item 5). |
| Thm 4: `Π¹₃` `σ` ⊢ CH ⇒ `σ` ⊢ `∃s ℝ ⊆ HOD_s^{L(ℝ)}` | **Proved, conditional** | On G_λ, J4's FIXes, Thm 16, Schilhan Cor 3.5. |
| Headline conjecture | **OPEN** | Residual: (i)–(iv) of §6; necessary condition = infinitely many OD-from-predecessor nonconstructible coordinates, no projective bound (Codex J26 item 7). |
| Sharp-type case of PR #90 §4 | **Not needed** for the CH chain | Cor 9 forbids sharps in models of `σ`. |

## Dependencies used

- PR #90: Theorem G's fusion (invariant (I), splitting Claim), Theorem G′,
  Corollary V. Not yet independently refereed (Codex J24). G_λ inherits any
  error there.
- J4 (PR #87): (P_λ) reading of Theorem 41, items 4a, 4b, 4e, 5b, 6.
- `CH-AS-COMPRESSION.md`: Theorem 41, Theorem 16, Corollary 9 (all [paper]).
- Standard: Shoenfield absoluteness; the intermediate-model theorem
  (Jech, *Set Theory*, 3rd ed., Lemma 15.43 and Theorem 15.46 context);
  Vopěnka's theorem in ZF for sets of ordinals, relativised to a real
  parameter; Laver–Woodin ground definability (only for the first-order
  phrasing of Theorem 4's second clause). Cited, not re-read.

## Follow-ups (not in the frozen checklist)

1. Independent check of G_λ (the ordinal-indexed invariant (I) when a
   coordinate is inserted below existing ones) and of Proposition 3's
   Vopěnka step (Codex J26).
2. Literature: is "`Π¹₃` `σ` ⊢ CH ⇒ `σ` ⊢ `∃s ℝ ⊆ HOD_s^{L(ℝ)}`" already a
   consequence of known `Σ¹₃`-absoluteness characterisations
   (Bagaria; Brendle–Löwe; Ikegami)?
3. The residual (§6): try to build a universe with (i)–(iv), or prove that
   (i)+(ii) already yield a generic witness over some `N` between `L[r]`
   and `HOD_s^{L(ℝ)}`. New thread if wanted.
