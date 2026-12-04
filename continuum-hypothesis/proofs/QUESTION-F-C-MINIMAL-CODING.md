# Question F_c: is a block of minimal codings set-generic over some base?

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-12-04. Line 2 of `CH-MASTER-STATUS.md` (CH as compression,
J1). Follows `QUESTION-F-FLATNESS.md` (PR 143), §2 and §6. Frozen
checklist: `QUESTION-F-C-MINIMAL-CODING-CHECKLIST.md` (two passes, both
used). Tags as in PR 143: **[paper]** proved here, not refereed (Codex row
J41); **[lit]** cited; **[conditional]** names what it rests on.

**Outcome in one paragraph.** Question F_c gets a **conditional no**, and
the minimal-coding family is **not dead**. Every way of making a block of
coding reals set-generic with infinitely many new terms has to go through
a base of one special kind, which this note calls a *real-free twin*: a
set `p` that adds no real to `L[R_δ]` but still lets one define, on an
unbounded class of ordinals, the Cohen class that `R_{δ+1}` codes
(Theorems C2, C3). The two standard sources of bases are ruled out. Bases
inside a single coding step are ruled out by Friedman's minimality
(Lemma C0). HOD-type bases (Vopěnka's theorem) are ruled out because every
coding real turns out to be ordinal-definable from its predecessor, both in
its own model and in `W` (Proposition C1, Corollary C6). So if the
iteration has no real-free twins (hypothesis NRT), F_c is **no**
(Corollary C5), and the iteration is the first candidate flat universe
with `H`. Whether NRT holds, and whether the iteration exists at all, is
not settled. Neither is the follow-up that matters for Question F: a
`Π¹₃` sentence true there that proves CH (§6).

## 0. The family, made precise

Notation as in `QUESTION-F-FLATNESS.md` §0. Throughout, `W` is a model of
ZFC of the form `L[⟨R_α : α < ω₁⟩]` with `ω₁^L = ω₁`, and:

- **(W1) Linear chain of degrees.** `R_0 ∈ L`; `R_α ∈ L[R_β]` and
  `R_β ∉ L[R_α]` for `α < β`; every real of `W` is `≡_L` some `R_α`.
- **(W2) Friedman steps.** For each `α`, there is a class `A_{α+1} ⊆ ON`
  that is Cohen-generic over `L[R_α]` (conditions `s : γ → 2` in
  `L[R_α]`, genericity for `L[R_α]`-definable dense classes), and
  `R_{α+1}` is a real produced by Friedman's minimal coding of
  `(L[R_α], A_{α+1})` (Pass 1). In particular `A_{α+1}` is definable in
  `L[R_{α+1}]` from `R_{α+1}` by one formula `φ_A`.

This is exactly Corollary 1 of *Minimal coding*, relativised to `L[R_α]`
and repeated `ω₁` times. (W1) is the linear-degrees hypothesis of
Proposition F4 in PR 143. Limit stages are left open: §5 says where they
matter. **Existence of such a `W` is not claimed.** Building it is part of
the open question in §6.

**Question F_c** (PR 143 §2). Is there a set of ordinals `p ∈ W`, a real
`r ∈ L[p]`, and a `β`, such that the block `y = ⟨R_{β+n} : n < ω⟩` is
set-generic over `L[p]` (inside `W`) and infinitely many `R_{β+n}` are new
over `L[p][y↾n]`? A yes gives an ω-witness (PR 107 Thm 2.2), so `W` would
not be ω-flat at `r`.

Since the `R`'s form a constructibility chain, `L[p][y↾n] = L[p, R_{β+n−1}]`
for `n ≥ 1`. Call `n ≥ 1` a **new position** if
`R_{β+n} ∉ L[p, R_{β+n−1}]`.

## 1. Pass 1: Friedman, *Minimal coding* (APAL 41, 1989, 233–297)

**Source.** The author's PDF,
`https://www.logic.univie.ac.at/~dsyfriedman/papers/minimal.coding.pdf`,
read through a fetch tool. It returned the text up to §3, Case 5 of the
construction (p. 258). **§4 was not reached.** PR 107 had read to mid §3.

**What was read [lit].**

- *Main Theorem* (p. 233), as transcribed (the OCR garbles `⊆` and `∈`):
  "Suppose V = L[A] where A ⊆ ORD and GCH holds. Then there is a
  cofinality and cardinal preserving forcing for producing a real R such
  that V[R] = L[R], A is L[R]-definable from R, and if x ⊆ ORD belongs to
  V[R], then either x ∈ V or R ∈ V[x]."
  The minimality clause is for **all sets of ordinals**, not only reals.
- *Corollary 1* (p. 233): "There is an L-definable forcing for producing a
  real R which is minimal over L but not set-generic over L." Proof: let
  `Q` add a Cohen subclass `A` of ORD with constructible conditions
  `p : γ → 2`, and apply the Theorem to `(L, A)`. If `L[R] = L[G]` with
  `G` set-generic, the Truth Lemma gives one condition in `G` that decides
  class-many instances of "`ξ ∈ A`", which makes `A` L-definable, a
  contradiction.
- A second corollary (p. 234): if `0#` exists there is a real minimal over
  `L` and not set-generic over `L`. Not used: under σ no real has a sharp.
- §1 (coding `A ⊆ ω₁`, the set forcing `R*` of PR 107), §2 (coding
  `A ⊆ ω₂` through a subset of `ω₁`; Corollary 2.15: cardinals and
  cofinalities preserved; Corollary 2.16: the real is minimal over `V`),
  §3 (coding `A ⊆ ω_{n+1}` with generalised `ω_n`-trees; `ω_ω` is coded
  "basically like Jensen's", through a scale).

**Reconstruction.** §4, the coding of a class, was not read, so the exact
conditions at inaccessibles and singular limits are **not** given here.
They are not needed. Everything below uses only three properties, all
stated on p. 233:

- (MC1) cardinals and cofinalities are preserved;
- (MC2) `A` is definable in `L[R]` from `R`;
- (MC3) set-minimality over `V = L[A]`, quoted above.

**What this changes in PR 143.** PR 143 §2 said, following PR 107, that
"each single `R_{α+1}` is set-generic over some `L[b_{α+1}]`", with
`b_{α+1} ⊆ ω₁` the code produced by the class part of the coding. That is
true of the §1 forcing, where the set `A ⊆ ω₁` is already in the ground.
It is **false inside `L[R_{α+1}]`** for the class coding: by (MC3), any new
set `b` there already constructs `R_{α+1}` from `R_α` (Lemma C0). Minimal
coding has no intermediate set. So the base the F_c question asks for can
never be found inside a single step. This is the main reason F_c leans to
"no".

## 2. Pass 2, part 1: what a base must look like

**Lemma C0 (set-minimality over `L[R_α]`)** [paper, from (MC3)]. For every
set of ordinals `x ∈ L[R_{α+1}]`, either `x ∈ L[R_α]` or
`R_{α+1} ∈ L[R_α, x]`.

*Proof.* Apply the Main Theorem with `V = L[R_α][A_{α+1}]`. GCH holds in
`L[R_α]`. The Cohen class forcing is `<κ`-closed for every `κ`, so it adds
no sets, and `V` has the same sets of ordinals as `L[R_α]`. If
`x ∉ L[R_α]`, (MC3) gives `R_{α+1} ∈ V[x] = L[R_α, A_{α+1}, x]`. A real of
that model appears at some level `L_θ[R_α, A_{α+1}, x]`, and that level
uses only `A_{α+1} ∩ θ`, which is in `L[R_α]`. So
`R_{α+1} ∈ L[R_α, x]`. ∎

**Theorem C3 (Cohen-class transfer)** [paper; Friedman's Corollary 1
argument over an arbitrary base]. Let `N₀ ⊇ L[R_δ]` be an inner model of
`W` and `N₀[h] ⊆ W` a set-generic extension by `Q ∈ N₀` with
`R_{δ+1} ∈ N₀[h]`. Then there is a partial class function `E : ON ⇀ 2`,
definable over `N₀` from parameters in `N₀`, whose domain is unbounded and
which agrees with `A_{δ+1}` on its whole domain.

*Proof.* Write `A = A_{δ+1}` and `R_{δ+1} = τ^h` with `τ ∈ N₀`. By (MC2),
`ξ ∈ A` iff `N₀[h] ⊨ Φ(ξ, τ^h)`, where `Φ(ξ, x)` says
"`L[x] ⊨ φ_A(ξ, x)`". For `q ∈ Q` put
`D_q^+ = {ξ : q ⊩ Φ(ξ, τ)}` and `D_q^- = {ξ : q ⊩ ¬Φ(ξ, τ)}`. For a set
forcing and a fixed formula these classes are definable over `N₀`. By the
truth lemma, `ON = ⋃_{q∈h} (D_q^+ ∪ D_q^-)`. Since `h` is a set, some
`q ∈ h` has `D_q^+ ∪ D_q^-` unbounded. Let `E` be `1` on `D_q^+` and `0`
on `D_q^-`. Because `q ∈ h`, `E` agrees with `A` on its domain. ∎

*Corollary* (the non-generic step, i.e. Friedman's Corollary 1
relativised). `L[R_{δ+1}]` is not a set-generic extension of `L[R_δ]`.
Take `N₀ = L[R_δ]`. The class
`{s : ∃ξ ∈ dom E ∩ dom s (s(ξ) ≠ E(ξ))}` is dense and
`L[R_δ]`-definable, so `A` meets it and disagrees with `E` somewhere on
`dom E`. That contradicts the theorem. So (W2) implies the
non-set-genericity that the family asks for.

**Theorem C2 (shape of a yes-base)** [paper]. Suppose `p, β` witness a yes
to F_c. Then:

(a) `p ∉ L[R_{β+m}]` for every `m < ω`. In fact, if `p ∈ L[R_γ]` for
some `γ < β + ω`, the block is not set-generic over `L[p]` at all.

(b) For every `m`, `L[p, R_{β+m}]` lies in no set-generic extension of
`L[R_{β+m}]` inside `W`.

(c) At every new position `n`, with `δ = β + n − 1`:
`ℝ ∩ L[p, R_δ] = ℝ ∩ L[R_δ]` (**real-free**); the sets of ordinals in
`L[p, R_δ] ∩ L[R_{δ+1}]` are exactly those of `L[R_δ]` (**orthogonal**);
and `L[p, R_{δ+1}]` is a set-generic extension of `L[p, R_δ]`.

*Proof.* By the intermediate-model theorem, each `L[p][y↾(n+1)]` is a
set-generic extension of `L[p][y↾n]`, and `L[p][y]` is a set-generic
extension of each `L[p][y↾n]`. (a) If `p ∈ L[R_γ]` and `β + n − 1 ≥ γ`,
then `L[p][y↾n] = L[R_{β+n−1}]`, and the step to `L[R_{β+n}]` would be
set-generic, against the Corollary to C3. (b) If
`L[p, R_{β+m}] ⊆ L[R_{β+m}][g] ⊆ W`, then `L[p, R_{β+m}]` is set-generic
over `L[R_{β+m}]`. `L[p][y]` is set-generic over `L[p, R_{β+m}]`, so it is
set-generic over `L[R_{β+m}]`. Then the intermediate model `L[R_{β+m+1}]`
would be too. (c) Real-free: `R_{δ+1} ∉ L[p, R_δ]`, and by (W1) any real
of degree at least `R_{δ+1}` would construct it. Orthogonal: by
Lemma C0, any set of ordinals in both models that is not in `L[R_δ]` would
put `R_{δ+1}` into `L[p, R_δ]`. The last clause holds because
`L[p, R_{δ+1}] = L[p][y↾(n+1)]`. ∎

**Definition.** A **real-free twin** of `A_{δ+1}` is a set of ordinals
`b ∈ W` with `R_δ ∈ L[b]` and `R_{δ+1} ∉ L[b]` (equivalently, by (W1),
`ℝ ∩ L[b] = ℝ ∩ L[R_δ]`) such that some partial class function definable
over `L[b]` has unbounded domain and agrees with `A_{δ+1}` on it.
**(NRT_δ)** says that `W` has no real-free twin of `A_{δ+1}`.

**Corollary C4 (a yes needs twins)** [paper]. If `p, β` witness a yes,
then at every new position `n`, `p ⊕ R_{β+n−1}` is a real-free twin of
`A_{β+n}`. So a yes needs real-free twins at infinitely many positions of
one block, all given by the same `p`.

*Proof.* Theorem C2(c) and Theorem C3 with `N₀ = L[p, R_{β+n−1}]`. ∎

**Where twins cannot come from** [paper].

- *Not from inside one step.* If `b ∈ L[R_{δ+1}]` and
  `R_{δ+1} ∉ L[R_δ, b]`, then `b ∈ L[R_δ]` by Lemma C0, so `E` would be
  `L[R_δ]`-definable. The density argument of the Corollary to C3 rules
  that out. So a twin of `A_{δ+1}` first appears at stage `δ + 2` or
  later, or at no stage below `ω₁`.
- *Not from a set-generic extension of the chain.* This is C2(b).
- *Not from HOD.* This is Corollary C6 below.

## 3. Pass 2, part 2: the coding reals are ordinal-definable

PR 143's table needed, for F2′ (local rigidity), that each `R_{α+1}` be OD
from `R_α`. It called this "plausible for Π¹₂-singleton codings, not
checked". For minimal codings it is automatic.

**Proposition C1 (minimal and not set-generic implies OD)** [paper]. Let
`x` be a real and `R` a real such that every set of ordinals of `L[R]`
lies in `L[x]` or constructs `R` together with `x`, and such that `L[R]`
is not a set-generic extension of `L[x]`. Then `R ∈ HOD^{L[R]}_x`.

*Proof.* `M = HOD^{L[R]}_x` is an inner model of ZFC with
`L[x] ⊆ M ⊆ L[R]`. If every set of ordinals of `M` were in `L[x]`, then
`M = L[x]`. By Vopěnka's theorem relative to `x` **[lit, standard]**,
`R` is set-generic over `HOD^{L[R]}_x = L[x]`, which is impossible. So `M`
has a set of ordinals `z ∉ L[x]`, and then `R ∈ L[x, z] ⊆ M`. ∎

Lemma C0 and the Corollary to C3 give the hypotheses for
`x = R_α, R = R_{α+1}`.

**Corollary C6 (OD in `W`; Vopěnka bases give nothing)** [paper]. Under
(W1) and (W2), each `R_{α+1}` is OD from `R_α` in `W`. So
`R_{β+n} ∈ HOD^W_{R_β}` for all `n`. In particular `HOD^W_{R_β}`, the base
that Vopěnka's theorem offers for the block, has no new terms, and the
R-chain is locally rigid in `W` in the sense of F2′.

*Proof.* By C1, in `L[R_{α+1}]` the real `R_{α+1}` is the unique `z`
with `φ(z, R_α, θ)` for some formula `φ` and ordinal `θ`. Let `ψ(z)` say:
`R_α ∈ L[z]`, `z ∉ L[R_α]`, `L[z] ⊨ φ(z, R_α, θ)`, and every real of
`L[z]` not in `L[R_α]` constructs `z`. Then `ψ` defines an
`OD_{R_α}` set `S` of reals in `W`, and `R_{α+1} ∈ S` by Lemma C0. If
`z ∈ S`, then `z ≡_L R_η` for some `η ≥ α + 1` by (W1). Since
`R_{α+1} ∈ L[z]` and `R_{α+1} ∉ L[R_α]`, the real `R_{α+1}` constructs
`z`, so `η = α + 1`, `L[z] = L[R_{α+1}]`, and uniqueness gives
`z = R_{α+1}`. ∎

So minimal coding behaves like a `Π¹₂`-singleton construction:
non-genericity forces rigidity. This matches the link to Friedman's 1990
`Π¹₂` singleton noted in PR 107.

## 4. The conditional answer

**Corollary C5 (F_c is no under NRT)** [paper, conditional on NRT].

(a) If, in every block `[β, β + ω)`, `NRT_δ` holds for all but finitely
many `δ`, then F_c has answer **no**.

(b) If `NRT_δ` holds for every `δ`, then every generic witness `(N, y)` in
`W`, of any length `λ ≥ 1` and over any inner model `N`, has its first
new real at a **limit** stage. That is, if `ζ` is least with `R_ζ ∉ N`,
then `ζ` is a limit.

*Proof.* (a) is Corollary C4. (b) Let `y` be set-generic over `N` by
`Q ∈ N`, with `y_0 ∉ N`. Let `b ∈ N` be a set of ordinals coding `r`, `Q`
and a name for `y`. Then `y` is set-generic over `L[b] ⊆ N` and is still
new there, so we may assume `N = L[b]`. Reals of `N` form an initial
segment of the chain, so `y_0 ≡_L R_η` with `η ≥ ζ`, and
`R_ζ ∈ L[y_0] ⊆ N[h]`. If `ζ = δ + 1`, then `R_δ ∈ N` and
`R_{δ+1} ∉ N`. Theorem C3 with `N₀ = N` makes `b` a real-free twin of
`A_{δ+1}`, against `NRT_δ`. ∎

So under NRT, together with a limit-stage version of it, `W` has **no**
generic witness at any `(r, λ)`. It is flat in the strongest sense. In
particular it has no Cohen or random real over any `L[x]`, which is the
σ-shadow of Corollary 9 of `CH-AS-COMPRESSION.md`.

**Verdict on F_c.** It is a **conditional no**. Everything that could
produce a yes is excluded except real-free twins, and none is known. In
the terms of the brief, a no means the family survives:

| Test from PR 143 | Status for the minimal-coding iteration |
|---|---|
| F1 (ω₁ not inaccessible to reals; no sharps) | passes (`ω₁^L = ω₁`; cardinals preserved by (MC1)) |
| F2′ (local rigidity) | **now proved** for the R-chain (Corollary C6) |
| F3 (heredity) | passes (Proposition F4) |
| C1 (not set forcing) | passes (Corollary to C3) |
| Vopěnka / HOD witnesses | excluded (Corollary C6) |
| Witnesses inside one step | excluded (Lemma C0) |
| F_c (block witnesses) | **no, conditional on NRT** (Corollary C5) |
| Limit-stage witnesses | open (C5(b)) |

So the minimal-coding iteration is the **first candidate flat
`H`-universe**, conditional on three things: (i) an iteration satisfying
(W1) and (W2) exists, (ii) NRT holds, (iii) a limit-stage version of
NRT holds. `H` holds there because no real constructs all reals (the
degrees have length `ω₁`). CH holds because there are `ℵ₁` degrees with
`ℵ₁` reals each (`ω₁^{L[R_α]} = ω₁`).

**Why NRT is believable, and why it is not proved.** A twin of `A_{δ+1}`
must copy an unbounded part of a class, generic over `L[R_δ]`, into a
single set, without copying `R_{δ+1}`. In `W` all information about
`A_{δ+1}` enters through `R_{δ+1}`. Every later stage codes its whole
ground model, `R_{δ+1}` included, and by C0 nothing new inside a stage
avoids that stage's real. But set-minimality is a statement about one step
over its own ground. It does not say that a set from stage `δ + 2` or
later fails to construct `R_{δ+1}` over `L[R_δ]` while still carrying
`A_{δ+1}` on an unbounded class. Closing that gap needs a fact about the
whole iteration: a minimality theorem for the ω₁-iteration as a single
class forcing, of the form "every set of ordinals of `W` not in `L[R_δ]`
constructs `R_{δ+1}` from `R_δ`". That fact implies NRT at once. Nothing
in Friedman's paper, as far as read, states it, and it was not proved
here.

## 5. What is proved, in one list

| # | Statement | Tag |
|---|---|---|
| Pass 1 | Main Theorem and Corollary 1 of *Minimal coding* read and quoted; §4 not reached; only (MC1)–(MC3) used | [lit] |
| C0 | set-minimality over `L[R_α]` (all sets of ordinals) | [paper] |
| C3 | a set-generic extension of any base containing `R_{δ+1}` makes `A_{δ+1}` partially definable over the base; corollary: each step is not set-generic | [paper] |
| C2 | a yes-base is above every stage of the block, is never in a set-generic extension of the chain, and is real-free and orthogonal at every new position | [paper] |
| C4 | a yes needs a real-free twin at infinitely many positions | [paper] |
| C1 | minimal and not set-generic implies OD (`R ∈ HOD^{L[R]}_x`) | [paper] |
| C6 | each `R_{α+1}` is OD from `R_α` in `W`; HOD bases give no witness; F2′ holds for the chain | [paper] |
| C5 | NRT ⇒ F_c no; full NRT ⇒ any witness starts at a limit stage | [paper, conditional on NRT] |
| Correction | PR 143 §2's "each `R_{α+1}` set-generic over some `L[b_{α+1}]`" fails inside `L[R_{α+1}]` for class coding | [paper] |

Not proved: NRT; the limit-stage case; existence of an iteration with
(W1) and (W2); any `Π¹₃` axiom true in it.

## 6. Next: the F6 follow-up, and what F_c leaves

This is the stopping point for this thread. The next questions, in the
order they should be attacked:

1. **Question F6′ (the follow-up the brief asks for).** Assuming an
   iteration with (W1), (W2) and NRT exists, find a `Π¹₃` sentence σ that
   is true in it and has ZFC + σ ⊢ CH. Proposition F6 rules out the
   obvious candidate, "a `Σ¹₂` chain of reals, linearly ordered by `≤_T`,
   constructs every real". That sentence collapses to `ℝ ⊆ L`. The
   definitions in Corollary C6 are not projective: they quantify over
   `L[z]` with an ordinal parameter. So F6 does not apply to them
   directly, and they do not give a σ either. A σ for this `W` must pin
   down CH without describing the chain. If no σ exists, the candidate
   fails Question F even if it is flat.
2. **Question F_c^tw (NRT).** Is there an ω₁-iteration of minimal
   codings satisfying (W1) and (W2) in which every set of ordinals not in
   `L[R_δ]` constructs `R_{δ+1}` from `R_δ`? This is an iteration form of
   Friedman's minimality, and it implies NRT. A twin in every such
   iteration would kill the family, by Corollary C4 and Theorem 2.2 of
   PR 107.
3. **Limit stages.** State and prove NRT at limits, where the new real
   codes `⟨R_α : α < ζ⟩`, all of whose terms are already in the base.
4. **Existence** of an iteration with linear degrees. This is the
   ω₁-length analogue of Friedman's single real, and it has not been
   checked against §4 of the paper or against the Sacks-iteration
   literature on degrees of constructibility.

Question F₀ (σ-free flatness) is answered **yes** if items 2–4 hold. It
then reduces Question F to item 1.
