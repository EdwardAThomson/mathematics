# J1: perfect-tree codings as the last bad universe

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Started 2026-12-01. Ninth bounded J1 pass. It takes up Remark 8 and
Follow-ups 1–2 of `J1-RESIDUAL-UNIVERSE-NOTES.md` (PR #100). Frozen
checklist: `J1-PERFECT-TREE-CODING-CHECKLIST.md` (three passes, then this
write-up). This is an originating-agent paper argument. It is not
Lean-checked and has not been independently refereed; Codex row J29 asks for
that.

*Codex review J29 applied 2026-12-01* (report
`reports/J29-j1-perfect-tree-coding.md`: 4 HOLDS, 3 FIX, 0 FAILS). Item 3:
Proposition 2.1's equality `L[⟨p_α⟩] = W` now assumes a uniform decoder;
without it, single use still puts every real into the apparatus model, so
(b) of a good base fails anyway. Item 6: the "bit-twist" example
(overwriting a fixed bit) is not a bijection and is replaced by invertible
coordinate maps; Proposition 3.3 states its iteration hypotheses and the
scope of its rigidity claim. Item 7: Question R is a necessary obstruction
for `ω`-flatness in the stated family only, and Remark 3.4's first sentence
is replaced. Items 1 and 2 HOLD; item 1 upgrades the two [expected] tags
of Pass 1 for the literal §1 forcing (also Codex J31 item 8). Edits are
marked "(Codex J29 item n)".

Sources read: `J1-RESIDUAL-UNIVERSE-NOTES.md` (all); `CH-AS-COMPRESSION.md`
§7a (Theorem 8, Corollary 9). Literature: S. Friedman, *Minimal coding*,
APAL 41 (1989) 233–297, first part (the fetched text was cut at about half;
theorem statements and the introduction were read verbatim, the proofs were
not); S. Friedman, *The Π¹₂-singleton conjecture*, JAMS 1990, introduction
only. Statements below that rest on parts not read are marked
**[not in the text read]**.

Notation as in PRs #95 and #100. `σ` is `Π¹₃` with ZFC + `σ` ⊢ CH; `H` is
`∀x (ℝ ⊄ L[x])`; `r`, `λ < ω₁`, `q` are from Theorem 41 step 3. A **generic
witness** for `(r, λ, q)` is `(N, z)` with `N ∋ r` an inner model of `W`,
`z ∈ [q]` in a set-generic extension `N[G] ⊆ W`, and `z_γ ∉ N[z↾γ]` for all
`γ < λ`. A **good base** is an inner model `N ∋ r` with (a) every real of `W`
in a set-generic extension of `N` inside `W`, and (b) for every real `t`
some real `y ∉ N[t]` (PR #100, Theorem 5).

## Plain-language summary

PR #100 left one candidate for a universe where the proof route breaks: an
`ω₁`-long chain of "perfect-tree codings", each step coding the previous
ones into a new real, with each coding apparatus used once. The question was
whether the model built from all the apparatuses is a "good base", which
would kill the candidate.

**What came out.**

1. **Perfect-tree coding is the right tool, and one step adds no Cohen or
   random real over its own ground.** Friedman's minimal coding (1989) codes
   a universe `L[A]` into a real `R` that is *minimal* over `L[A]`: every set
   of ordinals added either is old or rebuilds `R`. Minimality alone rules
   out Cohen and random reals over `L[A]` (Lemma 1.2). For `A ⊆ ω₁`, the §1
   coding forcing is a set forcing of size `ℵ₁` with the Sacks property
   (Codex J29 item 1, J31 item 8). Ruling out Cohen and random reals over
   `L`, which is what `σ` actually demands, still needs separate control of
   the initial base and of limit stages in any construction.
2. **The literal base in Remark 8 contains every real.** If each apparatus
   already contains the earlier reals ("single use"), then the model built
   from all apparatuses contains every real, so it fails (b) of a good base.
   It equals `W` if, in addition, the apparatus sequence carries a uniform
   decoder for the prefixes (Codex J29 item 3). It is a useless base, but
   that is not a counterexample either. Theorem 5 only
   gives a sufficient condition.
3. **The right bases are the initial stages `W_β = L[a↾β]`, and there is an
   exact test.** `W_β` is a good base exactly when every later countable
   stage is a forcing extension of it (Prop 2.5). More usefully, one
   forcing-built block of length `λ` above `r` already gives a witness
   (Theorem 2.3). Finite blocks are always forcing-built. So a bad universe
   needs a "break" (a non-forcing-built limit) within `λ` steps after
   **every** stage, and for `λ = ω` after every block of length `ω`
   (Corollary 2.6).
4. **Two ways to make breaks both fail.** If every countable stage is a
   forcing extension of `L` (or of one `L[x]`), there is a witness, whatever
   the whole universe looks like (Corollary 2.7). If breaks are made in the
   usual way, by twisting generic reals with an absorbed non-generic real
   such as Friedman's "minimal but not set-generic" real, there is a witness
   over a larger base, at the block's own length (Prop 3.2).
5. **What is left is one sharp question.** In the `ω`-flat configuration,
   the candidate survives only if the codings are *rigid* (each step has
   exactly one generic real, as in Jensen's construction) and the limit of
   each `ω`-block of unique generics fails to be generic for the `ω`-step
   iteration (Question R). This is a necessary obstruction for `ω`-flatness
   in this stage family only; it does not classify flatness at longer `λ`
   or other blocks (Codex J29 item 7). Nothing found here decides
   Question R.

**Verdict.** The candidate as stated in Remark 8 fails as a good base, but
for a trivial reason, and the failure is not a counterexample to the route.
After the repair (initial-stage bases), the candidate's `ω`-flat versions die
except the rigid one; flatness at longer `λ` is not addressed by these
`ω`-block observations (Codex J29 item 7). Neither outcome of the headline question was reached;
the residual is now Question R.

## Pass 1 (items 1–2): what perfect-tree coding is

**Source facts** [Friedman 1989, verbatim statements].

- *Main theorem.* If `V = L[A]`, `A ⊆ ORD`, and GCH holds, there is a
  cofinality- and cardinal-preserving forcing producing a real `R` with
  `V[R] = L[R]` and `A` definable in `L[R]` from `R`. Moreover `R` is
  **minimal over `V`**: if `x` is a set of ordinals in `V[R]`, then `x ∈ V`
  or `R ∈ V[x]`.
- *Method.* Jensen's coding with the bottom building blocks replaced by
  forcings built from perfect trees (Sacks-style, "canonical coding": `α ∈ A`
  is read off which way `R` goes through canonical perfect trees `T^R_α`).
  There is **no almost-disjoint coding** at the real level.
- *Corollary.* There is an `L`-definable forcing producing a real `R` that is
  minimal over `L` and **not set-generic over `L`** (a Cohen subclass of
  `ORD`, then the main forcing).
- The case `A ⊆ ω₁` is treated first (§1).

The size of the forcing in the case `A ⊆ ω₁`, and whether `R` is set-generic
over the `ω₁`-level apparatus, are **[not in the text read]**. Below I use
only: for `A ⊆ ω₁`, the coding is a set forcing over `L[A]` **[expected]**.

*Upgraded after Codex J29 item 1 (HOLDS; also J31 item 8).* In §1, `R*` is a
set of perfect trees in `L[A]` of cardinality `≤ ℵ₁` under its CH, and
Extendibility (p. 238) makes the ranks cofinal in `ω₁`, so the size is
exactly `ℵ₁`: the coding of `A ⊆ ω₁` **is a set forcing of size `ℵ₁`**
[lit + Codex]. Friedman's Fusion (p. 239), with the restriction and
finite-union rules (*) and (**) of pp. 235–236, decides a name for an
element of `ω^ω` on the finitely many first-`n`-split cones and gives the
**Sacks property** for this §1 set forcing [lit + Codex]. Neither upgrade
says anything about higher coding stages or an `ω₁`-length limit.

**Lemma 1.1 (one step, one rung, over the apparatus)** [paper, from the
minimality clause]. Let `R` be minimal over `V`. If `y₀, y₁` are reals of
`V[R]` with `y₀ ∉ V`, then `y₁ ∈ V[y₀]`. So over `V` a single coding step
supports a strongly-new chain of length exactly 1.

*Proof.* `y₀ ∉ V` gives `R ∈ V[y₀]`, so `V[y₀] = V[R] ∋ y₁`. ∎

**Lemma 1.2 (minimal ⇒ no Cohen, no random over the ground)** [paper]. If
`R` is minimal over `V`, then no real of `V[R]` is Cohen or random over `V`.

*Proof.* Let `c` be Cohen over `V` and split it into its even and odd halves
`c_e, c_o`; these are mutually Cohen over `V`, so `c_o ∉ V[c_e]` and
`c_e ∉ V`. Minimality gives `R ∈ V[c_e]`, hence `c_o ∈ V[c_e]`. This is a
contradiction. For random reals, use the measure-preserving isomorphism
`2^ω ≅ 2^ω × 2^ω`: the halves of a random real are mutually random (product
lemma for measure algebras), and the same argument applies. ∎

**What Prop 6 of PR #100 needs is more.** `σ` forbids reals that are Cohen
or random over `L`. Lemma 1.2 gives this only over the minimality ground
`V`. A real Cohen over `L` but not over `V` is not excluded by minimality.
The usual sufficient condition is the **Sacks property** of `V[R]` over `V`,
which is transitive along finite iterations and implies "no Cohen, no random
over `L`" once it holds over `L` at each step. Friedman's text read here
does not mention the Sacks property. So: **Follow-up 2 of PR #100 answered
in part.** Perfect-tree coding adds no Cohen or random reals over its own
ground (proved from minimality). The §1 coding forcing has the Sacks
property (Codex J29 item 1, upgrading the earlier [expected] tag), but a
construction must still control the initial base and the limit stages,
where nothing in the coding helps. If the minimality ground is larger than
`L`, a real generic over `L` need not be generic over it, so minimality by
itself cannot give the stronger exclusion (Codex J29 item 2).

**One step in the iteration.** To get an `ω₁`-chain one must code something
new at each step (coding `L[x]` with `x` a real is trivial). The natural step,
following Friedman's corollary, is: over `W_α = L[a↾α]`, add a Cohen subset
`C_α ⊆ ω₁` (countably closed, no new reals), then minimally code
`L[a↾α, C_α]` into `a_α`. The apparatus is `p_α` (a subset of `ω₁` coding
`a↾α` and `C_α`); `a_α` is minimal over `L[p_α] = W_α[C_α]`. By Lemma 1.1,
the step adds one rung over `L[p_α]`. Over `W_α` itself, minimality says only
that a new real together with `C_α` rebuilds `a_α`.

## Pass 2 (items 3–4): question (a)

**Setting (IT).** `W` is a residual universe (PR #100 Thm 7 items 1–5)
presented as `W = L[⟨a_α : α < ω₁⟩]`, with `W_γ := L[a↾γ]` and:

- (IT1) every real of `W` lies in some `W_γ`, `γ < ω₁` (true by
  condensation when `A ∩ γ` and `a↾γ` are interdefinable on a club);
- (IT2) each `W_{α+1}` is a set-generic extension of `W_α` (for a perfect-tree
  step, [expected] as above);
- (IT3) `a_α ∉ W_α`.

Each `a↾γ` (`γ < ω₁`) is coded by a real, so each `W_γ` is `L[x]` for a
real `x`. **Single use (SU)**: `a↾α ∈ L[p_α]` for every `α`.

**Proposition 2.1 (the literal base)** [paper; **corrected after Codex J29
item 3**]. Under (SU) and (IT1), `L[⟨p_α⟩_α]` contains every real of `W`,
so Theorem 5(b) fails for `t = 0`. If in addition (UD) one rule available
in `L[⟨p_α⟩]` recovers `a↾α` from `(α, p_α)` (for example because the
apparatus has an explicit tagged prefix field), then `L[⟨p_α⟩_α] = W` and
Theorem 5(a) holds trivially.

*Proof.* By (SU) each `a↾γ` lies in `L[p_γ] ⊆ L[⟨p_α⟩]`, so each
`W_γ ⊆ L[⟨p_α⟩]`, and (IT1) gives every real. Under (UD), Replacement in
`L[⟨p_α⟩]` recovers the whole sequence `⟨a_α⟩`; conversely `⟨p_α⟩ ∈ W`. ∎

*Withdrawn inference (Codex J29 item 3).* The earlier proof went from
"`a_α ∈ L[p_{α+1}]` for every `α`" straight to `⟨a_α⟩ ∈ L[⟨p_α⟩]`.
Pointwise membership in a transitive ZFC model does not in general put the
indexed sequence in it: a countably closed generic subset of `ω₁` can have
all proper initial segments in the ground while itself being new. (This is
a countertest to the inference, not an (IT) counterexample satisfying
`σ`.)

So Remark 8's base cannot decide anything: Theorem 5 is a sufficient
condition, and this base fails (b) whether or not it equals `W` (and, under
(UD), satisfies (a) for free). Question (a) for this base is "yes, trivially"; question (b) is "no,
trivially". Neither is a counterexample to the route. The bases to test are
the initial stages.

**Lemma 2.2 (composition)** [standard]. If `β ≤ β′ ≤ γ` and `W_γ` is
set-generic over `W_β`, then `W_γ` is set-generic over `W_{β′}`; if `W_{β′}`
is set-generic over `W_β` and `W_γ` over `W_{β′}`, then `W_γ` is over `W_β`.
In particular every finite block `W_{β+n}` is set-generic over `W_β`.

*Proof.* The first is the intermediate-model theorem (`W_{β′} = W_β[a↾[β,β′)]`
is generated by a set). The second is the two-step iteration theorem. The
last is (IT2) and induction. ∎

**Theorem 2.3 (block criterion)** [paper]. Under (IT), let `r ∈ W_β`. If
`W_{β+λ}` is a set-generic extension of `W_β`, then there is a generic
witness for `(r, λ, q)`, for every `q`. No use of `H` is needed.

*Proof.* Put `N = W_β` and `y_γ = a_{β+γ}` for `γ < λ`. Build `z` by step 3
of Theorem 41, `z_γ = h_{z↾γ}(y_γ)` (as in PR #100 Prop 3). Then `z↾γ` and
`y↾γ` compute each other from `r ∈ N`, so `N[z↾γ] = N[y↾γ] = W_{β+γ}`, which
does not contain `a_{β+γ}` (IT3), hence not `z_γ`. And
`z ∈ W_{β+λ} = N[G] ⊆ W`. ∎

The witness is for the block's own `λ`; nothing here passes from one short
block to every countable `λ` (Codex J29 item 4).

**Definition.** For `β < ω₁`, let `ν(β)` be the least `γ > β` such that
`W_γ` is not set-generic over `W_β` (`ν(β) = ω₁` if there is none). Call
`ν(β)` the **break** after `β`.

**Lemma 2.4** [paper]. `ν(β)` is a limit ordinal (or `ω₁`), and
`β ≤ β′ < ν(β)` implies `ν(β′) = ν(β)`. So the breaks form a set `D` of
countable limit ordinals, and the intervals between consecutive breaks are
"generic blocks".

*Proof.* Successors: if `W_γ` is set-generic over `W_β`, so is `W_{γ+1}`
(Lemma 2.2). For `β′ < ν(β)`: every `W_γ` with `γ < ν(β)` is set-generic
over `W_{β′}` (Lemma 2.2, first part), so `ν(β′) ≥ ν(β)`; and if
`W_{ν(β)}` were set-generic over `W_{β′}`, composing with `W_{β′}` over
`W_β` would contradict the choice of `ν(β)`. ∎

**Proposition 2.5 (exact answer to (a) for initial stages)** [paper]. Under
(IT) and `H`, `W_β` (with `r ∈ W_β`) is a good base iff `ν(β) = ω₁`.

*Proof.* (b) holds for `W_β = L[x]` by `H`. If `ν(β) = ω₁`, every real lies
in some `W_γ`, set-generic over `W_β`: (a) holds. If `ν(β) = δ < ω₁`, let `x`
code `a↾δ`. Were `x` in a set-generic `W_β[G]`, the intermediate-model
theorem would make `W_δ = L[x]` set-generic over `W_β`. ∎

**Corollary 2.6 (what a bad universe must do)** [paper]. If a universe
presented as (IT) has no generic witness for `(r, λ, q)`, then for every `β`
with `r ∈ W_β`, `ν(β) ≤ β + λ`. For `λ = ω`: for every break `δ ∈ D` above
`r`, `ν(δ) = δ + ω`. Every `ω`-block after the first break is itself a
break.

*Proof.* Theorem 2.3 and Lemma 2.4 (`ν(δ)` is a limit `> δ`). ∎

**Corollary 2.7 (locally generic universes have witnesses)** [paper]. If
every `W_γ` (`γ < ω₁`) is a set-generic extension of `L[x]` for one fixed
real `x`, then there is a generic witness for every `(r, λ, q)`.

*Proof.* Pick `β` with `r, x ∈ W_β`. `W_β` and `W_{β+λ}` are both
set-generic over `L[x]`, so `W_{β+λ}` is set-generic over `W_β`
(intermediate-model theorem). Apply Theorem 2.3. ∎

This covers, for instance, an `ω₁`-sequence whose every countable initial
segment is generic over `L` for a countable-support iteration in `L`, even if
the whole `ω₁`-sequence is not generic for the full iteration. PR #95 Prop 2
needed `W` itself inside a set-generic extension of `L[x]`. Whether
Corollary 2.7 is strictly more general is **[expected]**: the full
`ω₁`-iteration is only `ℵ₂`-c.c., so its antichains of size `ℵ₁` need not be
bounded, and genericity at every countable stage need not give genericity of
the whole. I did not build an example.

## Pass 3 (items 5–6): question (b), and the breaks

**Question (b) for the candidate bases.** For `L[⟨p_α⟩] = W`: no, every
real captures everything (Prop 2.1). For `W_β`: yes, by `H`. For a single
apparatus model `L[p_α] = W_α[C_α]`: it has the same reals as `W_α`; whether
some real `t` has `ℝ^W ⊆ L[p_α][t]` was not settled, and it is not needed,
because Theorem 2.3 does not use (b).

**Proposition 3.1 (anatomy of a break under `σ`)** [paper]. Let `δ = ν(β)`
in a universe as in Corollary 2.6, and let `x_δ` code `a↾δ`. Then:

1. every finite block is generic, so the non-genericity is entirely at the
   limit `δ`;
2. no real of `W_δ` is Cohen or random over `L` (PR #100 Prop 6), so the
   limit may not absorb a real from finite-stem almost-disjoint coding with
   the canonical initial-segment family (other presentations: see the
   qualification in PR #100 Prop 6, after Codex J28 item 6);
3. `x_δ` is not set-generic over `W_β`, so `L[x_δ]` is not a forcing
   extension of `L[x]` for any real `x ∈ W_β`.

*Proof.* Lemma 2.2, Prop 6, definition of `ν`. ∎

The standard way to make an `ω`-limit of successive generics non-generic is
to **twist** it: pick the block generically, then apply to the `n`-th real
a map chosen by the `n`-th bit of a non-generic real `R`. *Corrected after
Codex J29 item 6:* the earlier example, overwriting the first bit of the
`n`-th real with `R(n)`, is not invertible on all reals, so it is not an
example of the assumption in Prop 3.2. Use instead a coordinate-indexed
family of maps from the enlarged base with inverses on their ranges, such
as flipping a fixed bit exactly when `R(n) = 1`. For Sacks-type trees a bit
flip is an automorphism of the forcing, so each twisted real is still
generic over its predecessor stage. If the example must encode `R` on the
face of the result, choose disjoint body cones at each stage, as in the
actual forcing argument. Friedman's corollary supplies a suitable `R` (minimal over `L`, not
set-generic over `L`, and adding no Cohen or random reals over `L` by
Lemma 1.2 applied with `V = L`).

**Proposition 3.2 (twisted breaks are repairable)** [paper]. Suppose
`N ∋ r` is an inner model of `W`, `N[h] ⊆ W` is a set-generic extension
containing a real `R`, and `b = ⟨b_n : n < λ⟩` is set-generic over `N[h]`
with `b_n ∉ N[h][b↾n]`. Let `a_n = τ_n(b_n)`, where `⟨τ_n⟩` is a
coordinate-indexed family of maps of reals in `N[h]` (so computable from `R`
and the base), each with an inverse on its range (for example a fixed-bit
flip applied when `R(n) = 1`; Codex J29 item 6). Then there is a generic
witness for `(r, λ, q)`, at this `λ`, provided the enlarged generic
extension `N[h][b]` is inside `W`.

*Proof.* Base `N′ = N[h]`. `a ∈ N′[b]`, which is set-generic over `N′`.
Since the maps and their inverses are in `N′`, each term and its prefix are
mutually recoverable, so `N′[a↾n] = N′[b↾n] ∌ b_n`, and `b_n` is computable
from `a_n`, so `a_n ∉ N′[a↾n]`. Run Theorem 41 step 3 on `y = a` as in
Theorem 2.3. ∎

So a break made by absorbing a non-generic real into an otherwise generic
block never blocks the route at that block's length (Codex J29 item 6: this
is a criterion at the block's length and assumes the enlarged generic
extension is inside `W`). This includes absorbing Friedman's minimal
non-generic real, as long as `R` is set-generic over some inner model of
`W` containing `r`. By Remark 8 of PR #100, that holds in every class coding
we know, over the apparatus model **[not in the text read for minimal
coding]**. For the bad universe, the non-genericity must instead be spread
through the choice of the generics themselves.

**Proposition 3.3 (rigid blocks)** [paper; hypotheses made explicit after
Codex J29 item 6]. Suppose the steps are **rigid and uniform**: there is a
formula giving, from `a↾α`, a forcing `P_α ∈ W_α`, and `a_α` is the **only**
`P_α`-generic real over `W_α` in `W` (as for Jensen's real over `L`). Assume
also that the iterands are given by total uniform names under arbitrary
prefixes, that `Q_β ∈ W_β` is the `ω`-step countable-support iteration of
the `P_{β+n}` in the usual ground iteration representation, with
real-generated factors, and that `r` codes the countable length. Then:

1. no twist is possible, in this sense: changing a genuine stage generic to
   another generic for the same forcing over the same predecessor is
   impossible, since it would give a second generic at that stage (the
   rigidity claim is restricted to this; Codex J29 item 6);
2. the block `⟨a_{β+n}⟩` is `Q_β`-generic over `W_β` iff `W` contains any
   `Q_β`-generic over `W_β` (its projections are the unique stage
   generics);
3. each `a_{β+n}` is definable in `W_{β+ω}` from `a↾(β+n)` (Shoenfield),
   **only under** a uniform `Π¹₂` characterization of "unique generic" with
   correctly coded parameters and scope (as for Jensen's real; the scope is
   checked in Codex J31 item 3). Then the local HOD base
   `HOD^{W_{β+ω}}_{r, a↾(β+n)}` contains `a_{β+n}` and is useless, as in
   PR #100 Cor 3a.

*Proof.* (1) At the first genuinely changed coordinate, with unchanged
earlier prefix, the new real is a different generic for the same forcing.
(2) A `Q_β`-generic's `n`-th coordinate is `P_{β+n}`-generic over the stage
below, hence equal to `a_{β+n}` by uniqueness and induction, using the
well-defined iteration of names and real-generated factors. (3) Uniqueness
makes `a_{β+n}` the unique real satisfying a `Π¹₂(a↾(β+n))` property. ∎

So the rigid case has no freedom: the block is what it is, and the only way
it can be a break is that the `ω`-step iteration `Q_β` has **no** generic in
`W` over `W_β`, while each finite part does.

**Question R (the residual).** Is there, consistently with ZFC + `σ` + `H`,
a rigid uniform `ω₁`-iteration of perfect-tree codings (Prop 3.3) such that
for every `β` with `r ∈ W_β` the block `⟨a_{β+n}⟩_n` is not `Q_β`-generic
over `W_β`? *Scope (corrected after Codex J29 item 7).* An actual
`Q_β`-generic block above a base containing `r` gives an `ω`-witness, so
Question R is a **necessary obstruction for `ω`-flatness in this stage
family**, at all relevant `β`. It does not exclude flatness at a longer
`λ`, and failure to be generic for the prescribed `Q_β` says nothing by
itself about other forcings over `W_β` or larger bases. Noncanonical or
longer blocks are a separate matter. A "no" excludes only the `ω`-flat
configuration of this family.

**Remark 3.4 (why Question R is hard, not settled here)** [heuristic]. In
the rigid case, `Q_β` is determined by the prefix, but whether the block is
generic is an additional assertion (Codex J29 item 7). In every
rigid construction I know (Jensen's real; the countable-support products and
iterations of Jensen's forcing studied by Kanovei and Lyubetsky, recalled,
not re-read), the whole sequence is built as a generic for an iteration
defined in `L`, so the blocks are generic and Corollary 2.7 applies. A "yes"
to Question R would need a rigid iteration that is not itself a generic for
any iteration in a fixed `L[x]`, which is the same kind of object that
Friedman's class forcings produce for single reals, now required at every
`ω`-block. I found no argument either way. This rests on a limited
literature sample and does not classify all rigid constructions.

## Status table

| Item | Status | Where |
|---|---|---|
| 1. Perfect-tree coding; Cohen/random over the apparatus model | **No Cohen or random over the minimality ground** [paper, from Friedman's minimality; Codex J29 item 2 HOLDS]; the §1 forcing has the **Sacks property** (Codex J29 item 1, J31 item 8); over `L` a construction still needs control of the base and limits | Lemma 1.2 |
| 2. One step: generic over apparatus? degrees added? | **One rung over the apparatus model** [paper]; §1 coding is a **set forcing of size `ℵ₁`** (Codex J29 item 1) | Lemma 1.1 |
| 3. Literal Remark 8 base `L[⟨p_α⟩]` | **Contains every real under single use**, so (b) fails; **equals `W`** only with a uniform decoder (Codex J29 item 3); not a counterexample | Prop 2.1 |
| 4. Right bases; criterion | **Proved** [paper]: block criterion; `W_β` good iff `ν(β) = ω₁`; locally generic universes have witnesses | Thm 2.3, Prop 2.5, Cor 2.7 |
| 5. Breaks | **Necessary condition proved** (break within `λ` after every stage); **twisted breaks repairable** at the block's length, with invertible coordinate maps (Codex J29 item 6) [paper]; rigid case reduced to Question R | Cor 2.6, Props 3.1–3.3 |
| 6. Verdict | `ω`-flat versions of the candidate die except rigid uniform iterations with non-generic `ω`-blocks; **Question R OPEN** and only a necessary `ω`-obstruction (Codex J29 item 7) | Pass 3 |
| Headline conjecture | **OPEN** | residual = Question R (for this family) and PR #100 Thm 7 item 6 (in general) |

## Dependencies used

- PR #100: Theorem 5, Prop 3, Prop 6, Theorem 7, Remark 8 ([paper]; Codex
  J28 applied, Prop 3 now a sufficient condition, Prop 6's AD consequence
  restricted). PR #95: Lemma 1, Theorem G_λ (Codex J26, applied).
- Independent review: Codex J29 (`reports/J29-j1-perfect-tree-coding.md`),
  applied 2026-12-01. Every
  "witness exists" here ends in Theorem 41 step 3 via G_λ.
- `CH-AS-COMPRESSION.md`: Corollary 9, Theorem 41.
- Friedman 1989: main theorem (minimality over `V`) and the corollary
  (minimal, not set-generic over `L`), statements read verbatim.
- Standard: intermediate-model theorem, two-step iteration, product lemma for
  Cohen and random, Shoenfield.

## Follow-ups (not in the frozen checklist)

1. **Question R** (new thread). Concrete first step: take Jensen's forcing
   relativised uniformly to `L[a↾α]` and decide whether an `ω`-sequence of
   unique stage generics can fail to be generic for the `ω`-step
   countable-support iteration. Kanovei–Lyubetsky's work on iterated
   Jensen forcing is the place to read first.
2. *Done by Codex J29 item 1 and J31 item 8:* the coding of `A ⊆ ω₁` is a
   set forcing of size `ℵ₁` over `L[A]` with the Sacks property.
3. Example for Corollary 2.7: an `ω₁`-sequence generic at every countable
   stage of a countable-support iteration in `L` but not generic for the
   whole iteration.
