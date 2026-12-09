# Question F: what a forcing-flat universe must look like

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-12-03. Line 2 of `CH-MASTER-STATUS.md` (CH as compression,
J1). Frozen checklist: `QUESTION-F-FLATNESS-CHECKLIST.md` (3 passes, all
used).

**Outcome in one paragraph.** Question F is **not answered**. Three passes
give four new results that narrow it. (1) A universe in which `ω₁` is
inaccessible to reals is never forcing-flat (Theorem F1, no σ needed), so
non-flatness is not just "built by set forcing": iterated-sharp and mouse
universes are not flat either. (2) An OD-chain inside *any* inner model,
not only inside `W`, gives a generic witness (Theorem F2). At `λ = ω` this
says that a flat universe is *locally rigid*: in every inner model, all but
finitely many terms of any ω-sequence of reals are ordinal-definable from
the earlier terms. (3) Conditionally on Theorem A, flatness is hereditary:
under σ, every inner model that satisfies `H` is itself flat (Theorem F3).
So the exclusions C1–C6 of PR 119 apply to every inner model, not only to
`V`. (4) The obvious way for a `Π¹₃` axiom to say "the reals come in an
ω₁-chain" proves `ℝ ⊆ L` (Proposition F6). What is left is one
candidate family (ω₁-iterations of minimal non-set-generic codings) and
one σ-free question (Question F₀ in §6) whose "no" would settle Question F.

## 0. Setup and conventions

Notation is that of `J1-STATUS-AND-CONDITIONAL-THEOREM.md` §1. `σ` is
`Π¹₃` with ZFC + `σ` ⊢ CH; `H` is `∀x (ℝ ⊄ L[x])`. A **generic witness**
for `(r, λ)` in `W` is a pair `(N, y)`: `N` an inner model of `W` with
`r ∈ N`, and `y` a λ-sequence of reals strongly new over `N`
(`y_γ ∉ N[y↾γ]`) lying in a set-generic extension `N[G] ⊆ W`. `W` is
λ-flat at `r` if it has no witness for `(r, λ)`; flat if λ-flat at some
`(r, λ)`, `λ < ω₁`. Monotonicity (PR 119 §1): flatness at `(r, λ)` gives
flatness at `(r′, λ′)` whenever `r ∈ L[r′]` and `λ ≤ λ′`. So to show `W`
is not flat one needs witnesses at `(r, λ)` for every real `r` and
cofinally many `λ < ω₁`.

**Question F** (PR 119 §7, as corrected by J35). Is ZFC + `σ` + `H` +
"V is flat" consistent for some such `σ`? Yes refutes the conjecture
outright; no proves it, conditionally on Theorem A (whose only open link
is J4 FIX 5b).

Tags as in the PR 119 note: **[paper]** proved here, not refereed (Codex
row J39); **[lit]** cited; **[conditional]** names what it rests on.

Facts used from earlier notes: Corollary 9 of `CH-AS-COMPRESSION.md`
(under σ, for every real `r`: `ω₁^{L[r]} = ω₁`, no Cohen, random or
`S^{(ω)}`-generic over `L[r]`); PR 100 Prop 6 (under σ, no real is Cohen or
random over any inner model); "Π¹₃ goes down to inner models"
(`CH-AS-COMPRESSION.md` §7a); C1 (PR 95 Prop 2, refereed J26); the
surviving Vopěnka inclusion `N[t] ⊆ HOD_{u,t}` (PR 100 Lemma 2 as
corrected by J28).

## 1. Pass 1: the "no" direction

The plan was to prove that flatness + σ forces `ℝ ⊆ L[r]`, starting at
`λ = ω`. That was not achieved. The three results below are what the
attempt produced; §1.4 says exactly where it stops.

### 1.1 Small `ω₁` gives Cohen witnesses

**Theorem F1** [paper]. Let `N` be an inner model of `W` with `r ∈ N`, let
`λ < ω₁^W`, and suppose the set of dense subsets of `Add(ω, λ)` lying in
`N` is countable in `W` (for example, `N ⊨ GCH` and `(|λ|^+)^N < ω₁^W`).
Then `W` has a generic witness for `(r, λ)`. In particular, if `ω₁` is
inaccessible to reals in `W` (`ω₁^{L[x]} < ω₁` for every real `x`), then
`W` has generic witnesses at **every** `(r, λ)`, so `W` is not flat.

*Proof.* `Add(ω, λ)` is the finite-support product of `λ` Cohen forcings,
computed in `N`. Its dense sets in `N` form a countable family in `W`, so
by Rasiowa–Sikorski there is a filter `G ∈ W` meeting all of them. `G` is
generic over `N`, and `N[G] ⊆ W` because `G ∈ W` and `N ⊆ W`. Put
`y_γ = ⋃{p(γ, ·) : p ∈ G}`. By the product lemma `y_γ` is Cohen over
`N[y↾γ]`, so `y_γ ∉ N[y↾γ]`. For the second clause take `N = L[r]`.
If `ω₁` is inaccessible to reals then `ω₁^W` is inaccessible in `L[r]`
(standard: if `ω₁^W = κ^{+L[r]}` with `κ < ω₁`, a real coding `κ` and `r`
constructs a model with the true `ω₁`). So `(|λ|^+)^{L[r]} < ω₁^W`, and
`L[r] ⊨ GCH`. ∎

**Remarks.**

1. *Flatness alone gives Corollary 9 item 4.* If `W` is flat at `(r, λ)`,
   then for every real `x` with `r ∈ L[x]`, `ω₁^W` is a successor cardinal
   in `L[x]`, and a real `x′ ≥_L x` has `ω₁^{L[x′]} = ω₁`. Under σ this is
   already Corollary 9(4); F1 shows it is a property of flatness itself.
2. *Flatness length versus `L[r]`.* If `ω₁^W = κ^{+L[r]}` then F1 gives
   witnesses at `(r, λ)` for every `λ` with `|λ|^{L[r]} < κ`. So a flatness
   length at `r` is at least `κ`. In particular **ω-flatness at `r`
   requires `ω₁^{L[r]} = ω₁`**.
3. *Non-flat without set forcing.* `L[⟨0^{#α} : α < ω₁⟩]` (when the
   iterated sharps exist), `L[U]`, and the canonical mice `M_n` satisfy `H`
   and are not set-generic extensions of any `L[x]` (a sharp is never
   set-generic). Every real in them has a sharp there, so `ω₁` is
   inaccessible to reals, and by F1 they are **not flat**. So C1 does not
   describe all non-flat universes: flatness is strictly stronger than
   "not a set-forcing universe".
4. Under σ, F1 never fires inside `W` (Corollary 9(4), Prop 6). Its role
   is structural (Remarks 1–3) and in Question F₀ (§6), where σ is absent.

### 1.2 OD-chains in inner models: local rigidity

PR 100 Prop 3 showed that an OD-chain in `W` gives a witness over
`HOD_r^W`. The same argument works inside any inner model, which is what
makes it bite.

**Theorem F2** [paper]. Let `M` be an inner model of `W` (a class of `W`
satisfying ZFC), `r ∈ M`, `λ < ω₁^M`, and let `y ∈ M` be a λ-sequence of
reals with `y_γ ∉ HOD^M_{r, y↾γ}` for every `γ < λ` (an *OD-chain of length
`λ` in `M`*). Then `(HOD^M_r, y)` is a generic witness for `(r, λ)` in `W`.

*Proof.* `N = HOD^M_r` is an inner model of `M`, hence of `W`, and
contains `r`. Since `λ` is countable in `M`, `y` is coded by a real of `M`.
By Vopěnka's theorem in `M` relativised to `r`, `y` lies in an extension
`N[G_y] ⊆ M ⊆ W` by the Vopěnka algebra of `OD_r^M` sets, which is a set
forcing in `N`. Strong newness: `N[y↾γ] ⊆ HOD^M_{r, y↾γ}` (this is the
surviving inclusion of PR 100 Lemma 2: the right side is a ZFC model
containing `N` and the real coding `y↾γ`), and `y_γ` is not in the right
side. ∎

**Trimming** [paper]. If only a set `S ⊆ λ` of indices satisfies
`y_γ ∉ HOD^M_{r, y↾γ}`, and `S` has order type `≥ μ`, then `M` has an
OD-chain of length `μ`: enumerate `S` increasingly as `γ_ξ` and put
`z_ξ = y_{γ_ξ}`. `S ∩ γ` is `OD^M` from `r, y↾γ` (it is defined from them
by the displayed condition), so `z↾ξ ∈ HOD^M_{r, y↾γ_ξ}`, hence
`HOD^M_{r, z↾ξ} ⊆ HOD^M_{r, y↾γ_ξ} ∌ z_ξ`.

**Corollary F2′ (local rigidity)** [paper]. Suppose `W` is λ-flat at `r`.
Then for every inner model `M ∋ r` with `λ < ω₁^M` and every countable
sequence of reals `y ∈ M`, the *novelty set*
`S^M_y = {γ : y_γ ∉ HOD^M_{r, y↾γ}}` has order type `< λ`. For `λ = ω`:
`S^M_y` is finite, and there is `n₀` such that **every** term `y_m` is
`OD^M` from `r` and `y↾n₀`.

*Proof of the last clause.* If `y_n ∈ HOD^M_{r, y↾n}` then any set `OD^M`
from `r, y↾(n+1)` is `OD^M` from `r, y↾n` (substitute the definition of
`y_n`). Induct from `n₀ = max S + 1`. ∎

Read with `M = L[r, y]` this is a strong demand: in an ω-flat universe,
inside the constructible closure of any ω-sequence of reals, the sequence
is eventually definable from a finite piece of itself. Weakly homogeneous
generic sequences fail it at once (that is C1 again). Jensen-type blocks
pass it (PR 107 Lemma 1.2: each term is a `Π¹₂` singleton over its
predecessors). So F2′ explains, without reference to any particular
construction, why the PR 103/107 search was confined to rigid,
Jensen-type reals: **every flat universe is rigid in this local sense.**

### 1.3 Heredity under σ

**Theorem F3** [conditional on Theorem A]. Let `W ⊨ ZFC + σ`. Then every
inner model `M` of `W` satisfies `¬H ∨ "M is flat"`. In particular every
inner model `M ⊨ H` of `W` is flat in its own sense, and hence is not a
set-generic extension of any `L[x]` with `x ∈ M` (C1 in `M`), not locally
generic (C4 in `M`), has no good base (C3 in `M`), and so on through C1–C6.

*Proof.* `σ` is `Π¹₃`, so it holds in `M` (Shoenfield). Theorem A is a
theorem of ZFC + `σ` in first-order form (PR 119 Join 9, coding form of
PR 100 Lemma 4), so it holds in `M`. ∎

What F3 adds over Theorem A is the quantifier over inner models. PR 119's
"Consequence of C1" says only that `V` itself is not a set-forcing
universe; flatness of `W` at its parameter `r` says nothing about inner
models that do not contain `r`. F3 does.

**Corollary F3a** [conditional on Theorem A]. If `W ⊨ σ`, then no strongly
new ω₁-chain of reals `x = ⟨x_α : α < ω₁⟩` in `W` (`x_α ∉ L[x↾α]`)
generates a set-generic extension `L[x]` of any `L[t]`, `t ∈ L[x]`.

*Proof.* `ω₁^{L[x_0]} = ω₁` (Corollary 9), so `ω₁^{L[x]} = ω₁` and, by
condensation, every real of `L[x]` lies in `L[x↾β]` for some `β < ω₁`. Then
`x_β ∉ L[x↾β]`, so `L[x] ⊨ H`. If `L[x] = L[t][G]` were set-generic, C1
inside `L[x]` makes it non-flat, against F3. ∎

Under `H`, `W` has strongly new ω₁-chains (choose `x_α ∉ L[x↾α]`). So a
model of σ + `H` has ω₁-chains, **none** of which is set-generic as a whole
over any `L[t]`, whatever the parameter. The unconditional part: if `W` is
flat at `r`, then no inner model of `W` that contains `r` and satisfies
`H` is a set-forcing universe (C1 inside it gives witnesses at `(r, λ)` for
all `λ`, and witnesses of an inner model are witnesses of `W`).

### 1.4 Where the "no" attempt stops

The natural route was: from `H` choose an ω-block `y` of reals with
increasing degrees above `r`, and find some `N ∋ r` over which `y` is
set-generic with infinitely many new terms. F2′ and F3 show what this
needs: an inner model `M` in which `y` is **not** eventually OD from a
finite piece, or an `H`-inner model that is a set-forcing universe. Neither
follows from σ + `H` by any argument found here. The tools of
Corollary 9 and Theorem 8 only *destroy* generics (they show that generics
of various forcings over `L[r]` cannot exist); they never produce one. And
Vopěnka produces generics only over HOD-type bases, where F2′ shows a
flat universe has no novelty. So the "no" direction needs a genuinely new
source of generic objects, or a proof that `H` with no sharps already
forces one (Question F₀, §6).

## 2. Pass 2: the "yes" direction

A "yes" needs a model `W ⊨ σ + H` that is flat. By §1 and PR 119 §4 it
must satisfy: no sharps for reals and `ω₁ = ω₁^{L[x]}` for every `x`
(Corollary 9, F1); local rigidity in every inner model (F2′); every
`H`-inner model is flat (F3); `ℝ ⊆ HOD_s` for some `s` (C2); no Cohen or
random real over any inner model (Prop 6).

| Family | Verdict | Reason |
|---|---|---|
| Set forcing over some `L[x]` (Cohen, random, Sacks, Jensen, Laver iterations of length ω₁) | **out** | C1; by F3 also out *as inner models* of a σ-model |
| Sharps and mice (`L[⟨0^{#α}⟩_{α<ω₁}]`, `L[U]`, `M_n`) | **out** | F1 (not flat); also Corollary 9(4) under σ |
| Jensen coding with the canonical finite-stem a.d. bottom step | **out at parameters in the a.d. base** | the coding real is set-generic over `L[b]`, `b ⊆ ω₁` decodable from it, by a.d. coding, which adds a Cohen real (J28 item 6); a Cohen real gives `Add(ω, ω)`-generics, so ω-witnesses over `L[b]`; under σ already excluded by Prop 6. Other presentations of a.d. coding not checked (as in PR 100). |
| ω₁-iterations of Friedman-type **minimal non-set-generic** codings: `W = L[⟨R_α⟩_{α<ω₁}]`, each `R_{α+1}` of minimal degree over `L[R_α]` and not set-generic over it | **open** (the one live family) | passes F1 (cardinals preserved, no sharps); passes F3 (Prop F4); F2′ holds if each `R_{α+1}` is OD from `R_α` in `L[R_{α+1}]` (plausible for Π¹₂-singleton codings, not checked); crux is Question F_c |
| R\*-type rigid (IT) blocks (PR 107) | **open, subsumed** | a special case of the row above at `λ = ω` |

**Proposition F4** [paper]. In a family of the open row, suppose
`ω₁^L = ω₁` and the constructibility degrees of reals of `W` are exactly the
`[R_α]`, `α < ω₁` (so they are linearly ordered). Then no inner model of `W`
satisfying `H` is a set-generic extension of any `L[t]`.

*Proof.* Let `M ⊨ H` be an inner model. `ω₁^M = ω₁`, and `H` in `M` gives an
ω₁^M-chain of reals of strictly increasing degree, so `M` has reals of
uncountably many degrees. Only countably many degrees lie below any
`[R_α]`, so `M` has reals of cofinally many degrees, and since each `R_β` is
constructible from any real of higher degree, `ℝ^M = ℝ^W`.
If `M = L[t][G]` with `G` set-generic, pick `α` with `t ∈ L[R_α]`. Then
`L[t] ⊆ L[R_α] ⊆ L[R_{α+1}] ⊆ L[t][G]`, and by the intermediate-model
theorem `L[R_{α+1}]` is a set-generic extension of `L[R_α]`, against the
choice of `R_{α+1}`. ∎

So the heredity test F3, which kills every set-forcing construction,
cannot kill this family. The open question about it is not heredity but
the base `N`:

**Question F_c (coding decomposition).** In such an iteration, is there a
set of ordinals `p ∈ W` and an `α` such that infinitely many `R_{α+n}` are
new over `L[r, p][R↾(α+n)]` while the block `⟨R_{α+n}⟩_n` is set-generic
over `L[r, p]`? A yes makes `W` not ω-flat (PR 107 Thm 2.2, C5). PR 107
reports that Friedman's coding of a subset of ω₁ into a real is itself a
set forcing over the model containing that subset (Sacks-like expected), so
each single `R_{α+1}` is set-generic over some `L[b_{α+1}]`. The question is
whether the `b`'s can be chosen so that they do not already compute the
block: in Jensen-style codings each `b_{α+n+1}` codes the universe at stage
`α+n`, so the naive choice `p = ⟨b_{α+n}⟩` contains every `R_{α+n}` and gives
no new terms.

*Update 2026-12-04 (`QUESTION-F-C-MINIMAL-CODING.md`).* The sentence
"each single `R_{α+1}` is set-generic over some `L[b_{α+1}]`" holds for
the §1 forcing, where the coded set is in the ground. It fails inside
`L[R_{α+1}]` for the class coding: by Friedman's set-minimality, every new
set there constructs `R_{α+1}` from `R_α` (Lemma C0 there). F_c now has a
conditional no: a yes needs a "real-free twin" (Corollary C4 there), and
the F2′ condition of the table row above is proved (Corollary C6 there).

### 2.1 What σ would have to look like

Even a flat `W` of the open row needs a `Π¹₃` sentence true in it that
proves CH. The natural candidate fails:

**Proposition F6 (chain-shaped Π¹₃ axioms are compression)** [paper]. Let
`G` be a lightface `Σ¹₂` set of reals, and let

```
σ_G = [∀g, g′ ∈ G (g ≤_T g′ ∨ g′ ≤_T g)] ∧ [∀x ∃g (g ∈ G ∧ x ∈ L[g])].
```

Then `σ_G` is `Π¹₃`, ZFC + `σ_G` ⊢ CH, and in fact ZFC + `σ_G` ⊢ `ℝ ⊆ L`.

*Proof.* Complexity: the first conjunct is `Π¹₂`, the second is
`∀x Σ¹₂`. CH: `G` is linearly preordered by `≤_T` with countable initial
segments, so `|G| ≤ ℵ₁`, and each `L[g]` has at most `ℵ₁` reals
(`L[g] ⊨ CH`, `ω₁^{L[g]} ≤ ω₁`). For `ℝ ⊆ L`: if `G ⊄ L`, then by
Mansfield–Solovay **[lit]** `G` contains a perfect set `[T]`, with a
homeomorphism `h : 2^ω → [T]` coded by a real `c`. Take `a, b` mutually
1-generic relative to `c` (these exist in ZFC, arithmetically in `c`), so
`a ≰_T b ⊕ c` and `b ≰_T a ⊕ c`. If `h(a) ≤_T h(b)` then
`a ≤_T h(a) ⊕ c ≤_T h(b) ⊕ c ≤_T b ⊕ c`, a contradiction; symmetrically.
So `h(a), h(b) ∈ G` are `≤_T`-incomparable and the first conjunct fails.
Hence `G ⊆ L`, and the second conjunct gives `ℝ ⊆ L`. ∎

The same proof with a real parameter in `G` gives `ℝ ⊆ L[r]`. With `G`
`Π¹₂` (for example, the Π¹₂-singleton codes of a Jensen-type iteration) the
second conjunct is `Π¹₄`, which is where Kanovei–Lyubetsky-type and
PR 54 Prop 11-type separations live. So **an ω₁-chain of rigid reals can
be described at `Π¹₄`, but a `Π¹₃` description of a chain collapses to
compression**: Mansfield–Solovay is the obstruction. A "yes" to Question F
would need a `Π¹₃` sentence that pins down CH without describing the
chain, and none is known.

## 3. Pass 3: literature

- S. Friedman, *The Genericity Conjecture*, JSL 59 (1994), arXiv
  [math/9211203](https://arxiv.org/abs/math/9211203) **[lit; abstract and
  main statements read]**. Theorem A refutes the Beller–Jensen–Welch
  Genericity Conjecture ("if `0# ∉ L[R]` then `R` is generic over `L`")
  with a real `R ∈ L[0#]`, `0 <_L R <_L 0#`, not generic for any
  L-amenable class forcing. **It assumes `0#` exists.** A weaker version
  is stated as still open. No ω₁-iteration of such reals is given. Under σ
  no real has a sharp, so this real cannot live in a σ-model; it is
  relevant only to Question F₀ without σ.
- M. Stanley, *Outer models and genericity*, JSL 68 (2003) 389–418
  **[lit; not read, only cited via Friedman]**: in a universe of the
  height of the minimal transitive model, a non-constructible real can lie
  in every inner model over which it is generic. That is an exact
  length-1 analogue of flatness for one real, in a non-ZFC-height setting.
- S. Friedman, *Minimal coding*, APAL 41 (1989): already in PR 107, the
  source of minimal non-set-generic reals over `L` (class forcing, no `0#`
  needed).
- No published notion matching "forcing-flat" ("no set-generic strongly
  new sequences over any inner model") was found. Searches: genericity
  conjecture; non-generic reals over inner models; Vopěnka generics over
  inner models. Treat as a negative search, not a proof of novelty.

## 4. What is proved, in one list

| # | Statement | Tag |
|---|---|---|
| F1 | ω₁ inaccessible to reals ⇒ witnesses at every `(r, λ)`; flatness at `r` ⇒ `ω₁` a successor in every `L[x]`, `x ≥_L r`; ω-flatness at `r` ⇒ `ω₁^{L[r]} = ω₁`; sharp/mouse universes are not flat | [paper] |
| F2 | OD-chain of length `λ` in any inner `M ∋ r` ⇒ witness at `(r, λ)`; trimming | [paper] |
| F2′ | λ-flat at `r` ⇒ every novelty set has type `< λ`; ω-flat ⇒ every ω-sequence is eventually OD from a finite piece of itself, in every inner model | [paper] |
| F3 | under σ, every `H`-inner model is flat; C1–C6 apply to inner models | [conditional on Theorem A] |
| F3a | under σ, no strongly new ω₁-chain is set-generic over any `L[t]` | [conditional on Theorem A] |
| F4 | minimal non-set-generic coding iterations with linear degrees pass the heredity test | [paper] |
| F6 | chain-shaped `Π¹₃` axioms prove `ℝ ⊆ L` | [paper] |

Not proved: either answer to Question F; Question F_c; whether any
ZFC model of `H` + flatness exists (Question F₀).

## 5. Effect on the status of line 2

Question F stays **open**. The candidate space for a counterexample shrinks
to one family (minimal non-set-generic coding iterations, with Question F_c
as its crux), and Proposition F6 shows that such a model would still need a
`Π¹₃` axiom of a kind nobody has written down. The evidence leans
towards "no", but that is a heuristic, not a proof.

## 6. Next concrete attack

**Question F₀ (σ-free flatness).** Is ZFC + `H` + "V is flat" consistent?
Equivalently: does every universe in which no real constructs all reals
contain, for every real `r` and cofinally many countable `λ`, a strongly
new λ-sequence set-generic over an inner model containing `r`?

A **no** to F₀ answers Question F **no** at once (conditionally on
Theorem A), with σ used only through Theorem A. By F1, F₀ lives in
universes where `ω₁ = ω₁^{L[x]}` for some `x`; by F2′ they are locally
rigid. The single attack to run next is on F_c for Friedman's minimal
coding: read *Minimal coding* §§3–4 for the exact forcing at the ω₁ level,
and decide whether the block `⟨R_{α+n}⟩` is set-generic over a base
`L[p]` that does not compute it. A yes there kills the last family; a no
makes the minimal-coding iteration the first candidate flat `H`-universe,
and then the question becomes Proposition F6's: find any `Π¹₃` sentence
true in it that proves CH.
