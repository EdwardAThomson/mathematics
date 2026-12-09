# J1: iterated Jensen forcing as a bad universe (Question R)

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](../README.md).

Started 2026-12-01. Tenth bounded J1 pass. It takes up Question R and
Follow-ups 1–2 of `J1-PERFECT-TREE-CODING-NOTES.md` (PR #103). Frozen
checklist: `J1-RIGID-JENSEN-BLOCKS-CHECKLIST.md` (three passes, then this
write-up). This is an originating-agent paper argument. It is not
Lean-checked and has not been independently refereed; Codex row J31 asks for
that.

*Codex review J31 applied 2026-12-01* (report
`reports/J31-j1-rigid-jensen-blocks.md`: 2 HOLDS, 6 FIX, 0 FAILS). Item 1:
the literature claims are scoped (Friedman 1990's real is built by class
forcing; its non-set-genericity is left unverified; the search covered only
the cited references). Item 2: Lemma 1.1 assumes `|P_α| ≤ ℵ₁` in `W_α`
and uses disjoint-body cones. Item 3: Lemma 1.2's level predicate is pinned
to Kanovei–Lyubetsky §§6–7 and the level test is checked in `W′`. Item 5:
Theorem 2.1 uses a disjoint-body split and internally computed names.
Item 6: Theorem 2.2 forms `B` inside `N[G]`, and Corollary 2.3 states
`N[G] ⊆ W`. Item 7: Proposition 3.1's unconditional part stops at
finite-prefix stabilization and pointwise membership. Items 4 and 8 HOLD;
item 8 upgrades the Sacks property of the §1 minimal-coding forcing to
proved. Edits are marked "(Codex J31 item n)".

Notation as in PRs #95, #100, #103. `σ` is `Π¹₃` with ZFC + `σ` ⊢ CH; `H` is
`∀x (ℝ ⊄ L[x])`; `r`, `λ < ω₁`, `q` come from Theorem 41 step 3 of
`CH-AS-COMPRESSION.md`. A **generic witness** for `(r, λ, q)` is `(N, z)`
with `N ∋ r` an inner model of `W`, `z ∈ [q]` in a set-generic extension
`N[G] ⊆ W`, and `z_γ ∉ N[z↾γ]` for all `γ < λ`. Setting (IT) and the rigid
uniform case are as in PR #103 §2 and Prop 3.3: `W = L[⟨a_α : α < ω₁⟩]`,
`W_α = L[a↾α]`, `P_α ∈ W_α` given by one formula from `a↾α`, `a_α` the only
`P_α`-generic over `W_α` in `W`, and `Q_β` the `ω`-step countable-support
iteration of the `P_{β+n}`. Throughout, `x` is a real coding `a↾β`, so
`W_β = L[x]`, and `y = ⟨y_n⟩ = ⟨a_{β+n}⟩` is the block above `β`.

## Plain-language summary

PR #103 boiled the last candidate bad universe down to one question
(Question R): in a chain of "rigid" Jensen-type reals, where each new real is
the *only* generic of its kind over the earlier ones, can an `ω`-block of the
chain fail to be generic over the start of the block? A "yes" was supposed
to keep the candidate alive and a "no" to kill it.

**What came out.**

1. **The references checked have no example and no theorem.** Every rigid
   Jensen-type construction found (Jensen; Abraham's 1984 iteration; Kanovei
   and Lyubetsky's products) is built as a set forcing over `L`, so every
   block in such a model is set-generic, and PR #103 Corollary 2.7 gives a
   witness there when its iteration and base hypotheses hold. Friedman's
   1990 `Π¹₂` singleton is built by class forcing, but the pages checked do
   not establish that it lies in no set-generic extension of `L`; the 1989
   *Minimal coding* corollary gives a real whose non-set-genericity is
   explicit. Both are single reals, not chains. The search was limited to
   these references (Codex J31 item 1).
2. **Rigidity forces two things by itself.** Each stage keeps `ω₁`
   (Lemma 1.1), which is what `σ` wants anyway. And the block is the unique
   solution of a `Π¹₂(x)` property (Lemma 1.2), so a "yes" to Question R is
   a relativised non-generic `Π¹₂` singleton of a special shape.
3. **Without rigidity the answer is plainly yes** (Theorem 2.1). Take any
   real `R` that is not set-generic over `L[x]` and choose each stage's
   generic on the left or right half of a fixed split according to the bits
   of `R`. Each real is still generic over the earlier ones, but the block
   computes `R`, so it is not generic over `L[x]`.
4. **But a "yes" of that kind does not give a bad universe** (Theorem 2.2
   and Corollary 2.3). The block above is generic over the bigger base
   `L[x, R]`, and each real is still new there, so the proof route goes
   through over that base, at length `ω`, when that extension is inside
   the universe. More generally, a witness exists as soon as the
   block sits in a forcing extension of *any* inner model containing `r` and
   infinitely many of its reals are new over that model. So Question R was a
   necessary condition, not the real dividing line.
5. **The sharpened residual (Question R\*)** asks for a rigid block that
   every such inner model "swallows": over any inner model that sees it as
   generic, all but finitely many of its reals are already there. It is a
   necessary test for `ω`-witnesses from the stated blocks only; it does not
   exhaust all `ω`-witnesses or test other countable lengths (Codex J31
   item 7). The set-forcing constructions considered here that supply an
   admissible `ω`-block with infinitely many new terms cannot make it.
6. **Follow-up 2, answered.** Friedman's coding of `A ⊆ ω₁` is a set
   forcing of size exactly `ℵ₁` (a set of perfect trees, the union of `ω₁`
   levels), and its finite-cone fusion proves the Sacks property (Codex J31
   item 8, J29 item 1). This concerns the §1 forcing only.

**Verdict.** Question R itself is answered for the non-rigid version (yes,
Theorem 2.1) and left open for the rigid version. Neither answer settles the
family, because every "yes" built by forcing over a larger base is
repairable at `λ = ω` (Theorem 2.2). For the `ω`-flat configuration, the
family is dead for the set-forcing constructions that supply an admissible
`ω`-block with infinitely many new terms. It survives as Question R\*,
which is a necessary `ω`-test only (Codex J31 item 7). The headline
conjecture is still **OPEN**.

## Pass 1 (items 1–2): literature, and what rigidity gives

**Sources read** (via fetch; long PDFs were cut, unread parts marked).

- U. Abraham, *A minimal model for ¬CH: iteration of Jensen's reals*, Trans.
  AMS 281 (1984), first ~75% verbatim (to Lemma 2.3). Countable-support
  iteration of length `< ω₂` of perfect posets built in `L` with the
  canonical ◇; iterands satisfy the countable antichain condition in the
  intermediate model (Lemma 2.3); the iteration is proper and `ℵ₂`-a.c.
  (Shelah). The introduction says the generic object over the Jensen poset
  is unique. The uniqueness lemmas themselves and any discussion of `ω`-limit
  stages are **[not in the text read]**.
- Kanovei–Lyubetsky: arXiv 1408.3901 (finite-support `ω`-product of Jensen
  forcing; the set of generic reals is countable, `Π¹₂`, no OD element),
  1702.03566 (`ω₁ × ω` clones, finite support), 1905.11241 (`ω₁` clones;
  outline: `x_η` is the only real in the whole extension that is
  `P_η`-generic over `L`). Read up to the start of the key-sequence
  chapters. V. Gitman, slides on the same ω-product (read in full): Theorem
  4.5 (Kanovei–Lyubetsky), "if `r ∈ L[H]` is `L`-generic for `P`, then
  `r = x_k` for some `k`"; Lemma 3.2, `r` is `P`-generic over `L` iff for
  every `α < ω₁` it is a branch through some tree of the `α`-th sealed
  level `U_α`.
- S. Friedman, *The Π¹₂-singleton conjecture*, JAMS 3 (1990), first ~70%
  verbatim, and the Logic Colloquium '88 introduction in full: an
  `L`-definable **class** forcing (Jensen coding, backwards Easton, a set
  forcing "via a trick of Solovay") yields a "Jensen-generic" `Π¹₂`
  singleton `R` with `0 <_L R <_L 0#`; `𝒫` preserves cofinalities
  (Corollary 13). That `R` is not set-generic over `L` is how the
  introduction describes `L[R]` ("lies outside the real universe"); a formal
  statement is **[not in the text read]**.
- S. Friedman, *Minimal coding*, APAL 41 (1989), now read to mid §3 (see
  Pass 3, item 6).

**Finding 1.1 (no construction in the references checked is a candidate)**
[literature; scoped after Codex J31 item 1]. Abraham's iteration is a
countable-support set iteration over `L`, with uniqueness in the immediate
successor extension (his Lemma 2.4); the Kanovei–Lyubetsky forcings are
finite-support set products over `L`, including products of cloned factors.
So, by the intermediate-model theorem, every prefix model `W_γ` of such an
ambient set extension is a set-generic extension of `L`, and PR #103
Corollary 2.7 gives a witness, provided its stated iteration and base
hypotheses hold. None of the sources studies a sequence that is generic
stage by stage but not as a whole, or rigidity of Jensen's forcing over an
outer model of `L` that is not a set-generic extension. Friedman (1990)
constructs a `Π¹₂` singleton of degree strictly below `0#` by **class
forcing**; the pages checked do not establish that this particular real
belongs to no set-generic extension of `L`, so its non-set-genericity is
**unverified** here. The 1989 *Minimal coding* corollary gives a real whose
non-set-genericity is explicit. Both are single reals. The search for rigid
blocks was limited to these references and does not establish an
exhaustive claim.

**Lemma 1.1 (rigidity keeps `ω₁`)** [paper; hypothesis added after Codex
J31 item 2]. Suppose `P_α` is a ccc tree forcing in `W_α` with
`|P_α|^{W_α} ≤ ℵ₁^{W_α}` (for the tree forcing in (IT) the conditions are
coded by reals, so CH gives this), `W_α ⊨ CH`, and below every condition
there are two conditions with disjoint bodies. If `a_α` is the only
`P_α`-generic over `W_α` in `W`, then `ω₁^{W_α} = ω₁`.

*Proof.* Generic over `W_α` means meeting every maximal antichain of `P_α` in
`W_α`. These are countable in `W_α`, and by the size bound there are at
most `|[P_α]^{≤ω}|^{W_α} = ℵ₁^{W_α}` of them. (CH and ccc alone do not bound
their number without bounding the poset; Codex J31 item 2.) If
`ω₁^{W_α} < ω₁`, that family is countable in `W`. Fix `p₀, p₁` with disjoint
bodies. Rasiowa–Sikorski in `W` gives a generic through each, and the two
generic reals differ. ∎

So rigidity, which the candidate needs, gives `ω₁^{L[x]} = ω₁` at every
stage. This matches the `σ` requirement (Corollary 9) and costs nothing.

**Lemma 1.2 (the block is a `Π¹₂(x)` singleton)** [paper, from Lemma 3.2 of
the Jensen slides, relativised]. Let `P_α` be Jensen's forcing as defined in
`W_α` from its canonical ◇. Put

`S(x) = { z ∈ (2^ω)^ω : ∀n, z_n is P(x, z↾n)-generic over L[x, z↾n] }`,

where `P(x, u)` is Jensen's forcing of `L[x, u]`. Then `S(x)` is `Π¹₂(x)`,
and in every `W′` with `W_{β+ω} ⊆ W′ ⊆ W`, `S(x) ∩ W′ = {y}`.

*Proof.* By Lemma 3.2 of the slides, relativised: `z_n` is generic iff for
every countable `α` it is a branch through a tree of the `α`-th sealed level
of `P(x, z↾n)`. The levels are computed in `L_{ω₁}[x, z↾n]`, so "for every
countable `L[x, z↾n]`-level" is `Π¹₂(x, z↾n)` (quantify over reals coding
well-founded levels). The countable conjunction over `n` is `Π¹₂(x)`. If
`z ∈ S(x) ∩ W`, then `z_0 = a_β` by rigidity at `β`. By induction
`z↾n = y↾n`, so `z_n` is `P_{β+n}`-generic over `W_{β+n}`, hence
`z_n = a_{β+n}`. ∎

*Pinned after Codex J31 item 3.* The construction is the standard one of
Kanovei–Lyubetsky (arXiv 1408.3901), §§6–7: the `Δ₁` definition of the level
sequence over `HC` (their Proposition 6.2) and the sealed-level branch test
(Lemma 7.1, Corollary 7.2). The relativized definition is to be uniform in
`(x, u)`: real indexes and membership in a level are checked using real
codes for countable well-founded initial segments carrying the canonical
construction certified there, and the branch test then has the `Π¹₂` form
"every valid coded initial segment has a tree in its certified level
through the candidate". *Same levels in `W′`.* At the actual prefix,
Lemma 1.1 gives `ω₁^{L[x, y↾n]} = ω₁^W`, and every intermediate `W′ ⊇
W_{β+ω}` has the same `ω₁`, so the test at that prefix uses the same
canonical levels in `W′`; the induction at a first differing term then
reduces uniqueness to rigidity over the actual prefix. The full uniform
`HC` formula after relativization is **not written out** here; Codex rates
the transcription of the chosen canonical definition at medium confidence.

**Consequence.** If Question R has a rigid "yes", then `y` is a `Π¹₂(x)`
singleton (in `L[x, y]`) that is not set-generic over `L[x]`. That is a
relativised counterexample to "non-constructible `Π¹₂` singletons below the
sharp are set-generic", of the special shape "successive Jensen generics".
Friedman (1990) shows the unrelativised, unshaped statement can fail (class
forcing). So rigidity does not obviously rule out a "yes", and it does not
obviously supply one.

**Remark 1.3 (Bukovský form)** [standard: Bukovský 1973]. `W_{β+ω}` is a
set-generic extension of `W_β` iff for some `κ`, `W_β` uniformly
`κ`-covers `W_{β+ω}`: every function `f ∈ W_{β+ω}` with domain in `W_β`
and values in `W_β` is covered pointwise by some `F ∈ W_β` with
`|F(i)|^{W_β} < κ`. Every finite stage is a ccc extension (finite iteration
of ccc), so it is `ℵ₁`-covered. A non-generic block is therefore a failure of
covering that appears only at the `ω`-limit. Covering alone cannot give a
"no": Friedman's minimal non-generic real preserves cardinals, which shows
that cardinal preservation plus "no sharp" is not enough for genericity.

## Pass 2 (item 3): successive genericity without rigidity

**Theorem 2.1 (encoding: successive generic, block not generic)** [paper].
Let `R` be a real in some outer model of `L[x]` that is not in any
set-generic extension of `L[x]`. For each `n` let `(T⁰_n, T¹_n)` be the
`<_{L[x, y↾n]}`-least pair of conditions of `P(x, y↾n)` with **disjoint
bodies** (for example the restrictions to the two successors of a
splitting node; mere incompatibility in a subposet of perfect trees need
not give disjoint branch sets, Codex J31 item 5); this is a `Q_β`-name in
`L[x]`. Let `Q′ ∈ L[x, R]` be the countable-support iteration, computed in
`L[x, R]`, of the iterands `P(x, ẏ↾n)`, where at each finite prefix the
name for the poset is computed internally in `L[x, ẏ↾n]` (specified
recursively in the larger base, for instance by translating the old names
through the fact that each finite new generic induces the old finite
generic), and let `c_R = ⟨T^{R(n)}_n⟩_n ∈ Q′`. Force with `Q′` below
`c_R` over `L[x, R]` to get `y`. Then:

1. for every `n`, `y_n` is `P(x, y↾n)`-generic over `L[x, R, y↾n]`, hence
   over `L[x, y↾n]`;
2. `R ∈ L[x, y]`, so `y` is not `Q_β`-generic over `L[x]` and `L[x, y]` is
   not a set-generic extension of `L[x]`.

*Proof.* (1) For any iteration of length `ω`, `Q′ ≅ Q′_n * Q′_{[n,ω)}`, and
the `n`-th coordinate of a generic is generic for the `n`-th iterand over the
model generated by the first `n`. This uses no properness. (2)
`R(n) = i` iff `y_n ∈ [T^i_n]` (the bodies are disjoint), and the pair
`(T⁰_n, T¹_n)` is computable in `L[x, y↾n]`; the standard dense branch
recovery for tree posets closed under node restriction identifies each
finite extension with the branch model. If `L[x, y]` were set-generic over `L[x]`, then the
intermediate model `L[x, R]` would be too, by the intermediate-model theorem,
contradicting the choice of `R`. ∎

*Inputs.* For `x = 0` Friedman's minimal non-generic real works (Minimal
coding, corollary, verbatim). Lemma 1.2 of PR #103 with `V = L` shows `L[R]`
has no Cohen or random real over `L`. In fact it has no set-generic real at
all: any new real `t` has `L[t] = L[R]` by minimality.

*`σ`-shadows of the model `L[R][y]`* [conditional]. `ω₁` and "no Cohen or
random over `L`" survive the `Q′` step if (‡) each Jensen iterand stays ccc
(or proper with the Sacks property) over `L[R, y↾n]`. Nothing in the
sources speaks to Jensen's forcing over a non-generic outer model (Finding
1.1), so (‡) is **[open]**. `H` fails in `L[R][y]` (one real captures all),
so this is a local test only. Item 5 is moot in any case, by the next
theorem.

**Theorem 2.2 (infinitely many new terms suffice)** [paper]. Let `N ∋ r` be
an inner model of `W`, `N[G] ⊆ W` a set-generic extension, and
`y = ⟨y_n : n < ω⟩ ∈ N[G]` a sequence of reals. If
`B = {n : y_n ∉ N[y↾n]}` is infinite, then for every `q` there is a generic
witness for `(r, ω, q)`.

*Proof.* *`B` is a set in `N[G]` (added after Codex J31 item 6).* The proof
needs `B ∈ N[G]`, not an externally selected subsequence. By ground
definability, `N` is definable in `N[G]` from a ground parameter, and
membership in `N[y↾n]` is uniformly definable from that ground and the
finite prefix (by the standard real-generated intermediate-extension
construction from the complete Boolean algebra and a name for `y`).
Separation in `N[G]` gives `B`. List `B` as `n_0 < n_1 < …` and put `y′_k = y_{n_k}`. For `n ∉ B`,
`N[y↾(n+1)] = N[y↾n]`; by induction on `n`, `N[y↾n_k] = N[y′↾k]`. Hence
`y′_k ∉ N[y′↾k]` for all `k`. Run step 3 of Theorem 41 on `y′` as in PR #103
Theorem 2.3: `z_k = h_{z↾k}(y′_k)`. Then `N[z↾k] = N[y′↾k]` (using `r ∈ N`),
`y′_k` is computable from `z_k` and `z↾k`, so `z_k ∉ N[z↾k]`, and
`z ∈ N[G]`. ∎

The increasing enumeration of `B` has order type `ω`, so the equalities
used before a retained term take only finitely many steps; the recoding by
`r` and the finite history is in `N[G]` and preserves newness. For
countable `λ > ω` the argument would need uniform reconstruction through an
earlier infinite limit: at limits, `N[y↾γ]` must equal `N[y′↾k(γ)]` as a
model, not term by term. That extension is **conditional** on such a
uniform reconstruction hypothesis and is not claimed (Codex J31 item 6);
only `λ = ω` is used below.

**Corollary 2.3 (encoded blocks are repairable)** [paper]. In the model of
Theorem 2.1, placed inside any (IT) universe `W` with `R ∈ W`,
`r ∈ L[x, R]`, and the witnessing set extension `L[x, R][y]` itself inside
`W` (Codex J31 item 6), there is a generic witness for `(r, ω, q)`,
provided the nontrivial iterands really add their branch. More generally,
in any (IT) universe, rigid or not, if some block `y` above `β` lies in a
set-generic extension `N[G] ⊆ W` of an inner model `N ∋ r` and infinitely
many `y_n` are new over `N[y↾n]`, the route goes through at `λ = ω`.

*Proof.* Take `N = L[x, R]`. `y` is `Q′`-generic over `N`, and each `y_n` is
generic over `N[y↾n]`, so it is not in it: `B = ω`. Apply Theorem 2.2. ∎

**What this says about Question R.** A "yes" to Question R is necessary for a
bad universe of this family (PR #103), but it is **not sufficient**. The block
must be non-generic not only over `W_β` but over every inner model through
which its reals stay new. Taking `N = W_β` in Theorem 2.2 gives back Question R
(if `y` were set-generic over `W_β`, all `y_n` would be new by (IT3)). So the
correct residual is:

**Question R\*.** Is there, consistently with ZFC + `σ` + `H`, a rigid
uniform `ω₁`-iteration as in PR #103 Prop 3.3 such that for every `β` above
`r`, every inner model `N ∋ r` of `W`, and every set-generic `N[G] ⊆ W`
containing the block `y` above `β`, all but finitely many `y_n` lie in
`N[y↾n]`?

## Pass 3 (items 4–6): rigidity at the limit, `σ`, Minimal coding

**Item 4: what rigidity can and cannot do at the limit.**

**Proposition 3.1 (Question R\* versus set forcing)** [paper; **cut back
after Codex J31 item 7**]. Suppose `W` is an (IT) universe, `p ∈ W` is a set
of ordinals with `r, x ∈ L[p]`, and the block `y` above `β` is set-generic
over `L[p]` inside `W`. If Question R\* holds at `β`, then there is `m`
with `L[p][y↾n] = L[p][y↾m]` for every `n ≥ m`, so every term `y_n` lies in
`L[p][y↾m]` (pointwise absorption). If in addition (UR) there is a uniform
definition of all the terms in `L[p][y↾m]`, then `y ∈ L[p][y↾m]` and
`W_{β+ω} ⊆ L[p, a↾(β+m)]`.

*Proof.* Theorem 2.2 with `N = L[p]`: `B` is finite. Let `m > max B`; every
`y_n` with `n ≥ m` lies in `L[p][y↾n]`, and by induction `L[p][y↾n] =
L[p][y↾m]`. Under (UR) the whole sequence is in that model, and since
`x ∈ L[p]`, `W_{β+ω} = L[x, y] ⊆ L[p, y↾m]`. ∎

*Withdrawn inference (Codex J31 item 7).* The original statement went from
finite-prefix stabilization to `y ∈ L[p][y↾m]` without (UR). Codex's
countertest to that inference: let `c` be Cohen over `N` and use `c(n)` to
choose between two fixed distinct `N`-reals for `y_n`. Then `B` is empty
and every `N[y↾n]` equals `N`, while `y` computes `c` and is not in `N`.
(This tests the inference, not the existence of an (IT) model with R\*.)

So in a Question R\* universe, each term of a block lies in a finite-prefix
extension of any inner model over which the block is set-generic, and the
whole block does under (UR). R\* is a **necessary** exclusion test for
`ω`-witnesses obtainable from the stated blocks over the relevant bases; it
neither exhausts all possible `ω`-witnesses nor tests the other countable
lengths of Question F. The set-generic constructions of Finding 1.1 and
Theorem 2.1 that actually supply an admissible `ω`-block with infinitely
many new terms cannot give Question R\*. Rigidity plays no role in Theorem 2.2 or Prop 3.1. Where it
helps the bad side is in Lemma 1.2: the block is a `Π¹₂(x)` singleton, and
so each block of a Question R\* universe is (relativised to `x`) a
Friedman-type object. It is a `Π¹₂` singleton that is not set-generic over its
ground, and over an inner model that sees it as set-generic, its terms are
absorbed pointwise after finitely many steps.

**Rigidity and the encoding of Theorem 2.1.** Whether `y_n` stays the only
`P(x, y↾n)`-generic over `L[x, y↾n]` inside `L[x, R, y]` is **[open]**.
Jensen's sealing argument handles names in the model over which `P` is
built. Names in `L[x, R]` are not caught by `L[x]`'s ◇, and no source read
proves rigidity over a non-generic outer model (Finding 1.1). This is the
rigid half of Question R. By Corollary 2.3 it does not matter for J1. Rigid
or not, the encoded model is repairable.

**Item 5 (`σ` test).** The only "yes" model built here is Theorem 2.1's.
Its `σ`-shadows were checked above: `ω₁^{L[x]} = ω₁` and "no Cohen or random
over `L`" hold conditionally on (‡), and `H` fails. Corollary 2.3 kills it
as a bad universe regardless. So the `σ` test does not need to be finished
for this family: no surviving model has been built to test.

**Item 6 (Follow-up 2: Minimal coding §1).** Now read verbatim through
§§1–2 and into §3 (to p. 257 of 297). The forcing for `A ⊆ ω₁` is
`R* = ⋃_{α<ω₁} R*_α`, a set of perfect trees on `ω` in `L[A]`, ordered by
inclusion, with canonical trees `T^R_α` and the "thin" property ("if `R` is a
branch through some condition `T`, `rank(T) = α`, then `T = T^R_α` is
uniquely determined"). Friedman: "Fusion can be used to show that `ω₁` is
preserved by `R*` and that `R*` is minimal"; larger cardinals are preserved.

- **Set forcing: upgraded to [read].** `R*` is a set of perfect trees in
  `L[A]`, so it has size at most `2^ℵ₀ = ℵ₁` there (GCH in `L[A]`); by
  Extendibility the size is exactly `ℵ₁` (Codex J31 item 8). No chain
  condition is stated.
- **Sacks property: proved for the §1 forcing (Codex J31 item 8, HOLDS;
  also J29 item 1).** The perfect trees are reals of `L[A]`, so CH gives the
  size bound, and rank extension gives exactly `ℵ₁` many conditions. Node
  restrictions and finite unions (rules (*) and (**)) allow simultaneous
  refinements below the finitely many splitting cones while keeping the
  fusion levels (Fusion, p. 239). For a width tending to infinity, group
  the input coordinates into finite intervals of width at least the number
  of cones at that stage, decide the name on the whole interval in each
  cone, and fuse: the finitely many values per position give the ground
  slalom. The earlier worry that thinness blocks the amalgamation is
  answered by this. Nothing here concerns higher coding stages.
- **Uniqueness.** The text claims only that `T^R_α` and `A ∩ α` are recovered
  uniformly from `R` in `L[R]`. It does not claim that `R` is a
  `Π¹₂(A)` singleton, so minimal coding is not rigid in the sense of
  Prop 3.3 as far as read.
- Section 3 codes subsets of `ω_{n+1}` with generalised trees. Nothing about
  iterating the coding was found.

## Status table

| Item | Status | Where |
|---|---|---|
| 1. Literature | **No rigid construction in the references checked is a candidate**: all are set forcings over `L` (Cor 2.7 of #103 applies under its hypotheses). Friedman 1990 builds a single Jensen-type `Π¹₂` singleton by class forcing; its non-set-genericity is **unverified** here (Codex J31 item 1) | Finding 1.1 |
| 2. What rigidity forces | **`ω₁^{W_α} = ω₁`** (Lemma 1.1, with `|P_α| ≤ ℵ₁`) and **the block is a `Π¹₂(x)` singleton** (Lemma 1.2, level predicate pinned to Kanovei–Lyubetsky §§6–7; transcription medium confidence) [paper; Codex J31 items 2, 3]; Bukovský form (Remark 1.3, Codex J31 item 4 HOLDS) | Pass 1 |
| 3. Successive genericity without rigidity | **Yes, non-generic blocks exist** whenever some real is not set-generic over `L[x]` [paper]; `σ`-shadows conditional on (‡) | Thm 2.1 |
| 4. Rigidity at the limit | Rigid half of Question R **[open]**; **irrelevant for J1 at `λ = ω`**: infinitely many new terms over any inner model give an `ω`-witness (Thm 2.2, `B ∈ N[G]`); encoded blocks repairable when the extension is inside `W` (Cor 2.3); residual sharpened to **Question R\***, a necessary `ω`-test; Prop 3.1 gives pointwise absorption only, full-block absorption under (UR) (Codex J31 items 6, 7) | Pass 2–3 |
| 5. `σ` test | Moot: the only "yes" model is repairable; shadows `ω₁`, no Cohen/random hold conditionally, `H` fails | Pass 3 |
| 6. Minimal coding §1 | **Set forcing [read]**, size exactly `ℵ₁`; **Sacks property proved** (Codex J31 item 8, J29 item 1); no rigidity claim | Pass 3 |
| 7. Verdict | Question R does not divide the family; in the `ω`-flat configuration the family is dead for set-forcing constructions that supply an admissible `ω`-block with infinitely many new terms; survives as **Question R\***, a necessary `ω`-test only (Codex J31 item 7) | Summary |
| Headline conjecture | **OPEN** | residual = Question R\* (this family), PR #100 Thm 7 item 6 (in general) |

## Dependencies used

- PR #103: Theorem 2.3, Corollary 2.7, Prop 3.3, Lemma 1.2 ([paper], Codex
  J29 applied). PR #100: Prop 3, Prop 6 (J28 applied: Prop 3 is now a
  sufficient condition; Prop 6's AD consequence is restricted). PR #95:
  Theorem G_λ (J26 applied).
- Independent review: Codex J31 (`reports/J31-j1-rigid-jensen-blocks.md`),
  applied 2026-12-01. Every "witness exists" ends in Theorem 41 step 3.
- `CH-AS-COMPRESSION.md`: Corollary 9, Theorem 41.
- Standard: factor lemma for iterations, intermediate-model theorem,
  Rasiowa–Sikorski, Bukovský's covering characterisation (1973).
- Literature as listed in Pass 1; unread parts marked in place.

## Follow-ups (not in the frozen checklist)

1. **Question R\*** (new thread, if wanted). First test: relativise
   Friedman's 1990 class forcing to `L[x]` and ask whether its `Π¹₂(x)`
   singleton can be split as `ω` successive Jensen generics over `L[x]`
   while staying "absorbed" in the sense of Prop 3.1. If no single block can
   be made, the family is dead outright.
2. Rigidity over outer models: is Jensen's forcing of `L` still ccc and
   rigid over `L[R]` for Friedman's minimal real `R`? This is the rigid half
   of Question R and (‡). Not needed for J1.
3. Remaining *Minimal coding* text (pp. 257–297). (The Sacks property of
   the §1 forcing `R*` is done: Codex J31 item 8.)
4. Theorem 2.2 for countable `λ > ω` (uniform absorption at limits).
