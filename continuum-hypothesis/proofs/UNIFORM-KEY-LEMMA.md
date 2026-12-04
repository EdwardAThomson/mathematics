# Towards a uniform proof of the key lemma

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-12-01. Follow-up to `RIGID-GLOBAL-NAMES.md` (PR #105,
Conjecture 3.5) and `KEY-LEMMA-ALL-NAMES.md` (PR #99). Checklist:
`UNIFORM-KEY-LEMMA-CHECKLIST.md` (frozen, three passes). Script:
`uniform-key-lemma/collapse_repair_check.py`. Codex row: J32 (PR #108).

## Plain-language summary

The splitting question asks whether a nameable (`Δ¹₂`) ultrafilter forces
the splitting number down to `ℵ₁`, as it forces the left half of Cichoń's
diagram down (PRs #66, #67, #70). PR #85 reduced it to a game. An attacker
picks a "name", a rule that turns the generic real of Shelah's splitting
forcing into a new set. A defender must find a thinner tree of conditions
and a large old set on which the new set is decided, up to a small error.
This is the key lemma (KL). PRs #92, #99 and #105 found a defence for each
kind of name they tried, but each defence was a separate argument. This
thread looked for **one** argument for all names.

1. **No ready-made theorem.** The Halpern–Läuchli and Milliken partition
   theorems produce *strong subtrees*, which are thin except at chosen
   levels. Splitting trees must be thick on all but finitely many blocks,
   so strong subtrees are never splitting trees (Lemma 1.1). The creature
   forcing property called *bigness* does hold for the natural creatures
   (Lemma 1.2), but it handles one colouring at a time, while KL needs
   infinitely many points, each with its own colouring of the whole past
   (Remark 1.3). The papers on splitting trees (Schilhan;
   Laguzzi–Mildenberger–Stuber-Rousselle) prove properness, reading of
   names, Sacks-type properties and partition results for *pairs* of
   branches. None of them is about deciding new sets modulo an ideal.
2. **One theorem for the defences** (Theorem U). Every defence so far
   fits one shape. The defender keeps a set of "admissible pasts", closed
   under two moves: following a default, and repairing a change. It then
   needs the future points to be decided over the admissible pasts often
   enough, for a random default. Averaging (PR #99 Thm B), local names
   (Thm A), compensation (Thm D), group names (PR #105 Thm 3.2) and the
   veto (PR #105 Props 2.4–2.5) are all cases. PR #105's Conjecture 3.5
   becomes one sharp statement (Conjecture U).
3. **Names with bounded memory lose** (Theorem F). From the points'
   behaviour we extract a limit automaton. Its *minimal rank* is the
   fewest states that some word (a run of block values) can squeeze all
   pasts into. If this number stays bounded, the defender wins. The
   default is made of squeezing words, so every change is forgotten up to
   a permutation of the few remaining states. The permutations are then
   undone as in the group-name proof. This proves the finite-state case
   that PR #105 left as a sketch (Prop 3.3(b)).
4. **What is left: nothing, if the steering proof holds.** While this
   was being written, the parallel killer-hunt thread found a short proof
   of KL for **every** name and **every** condition, not only `T↾s`. The
   defender gives each node its own default continuation and sorts the
   points by how they read those defaults. That is a finite piece of data,
   so a large group of points reads them the same way. Then every node is
   steered to a place where this group reads the right value. §4 is an
   independent write-up and check of that argument. We found no hole. It
   contains Theorems U and F as special cases, and it makes Lemma P
   unnecessary.

**Verdict.** The uniform proof exists. It is the steering argument of the
killer-hunt thread (Theorem S, §4), checked here independently. Our own
contributions are (i) the literature map: no published theorem gives it,
and Halpern–Läuchli-type theorems cannot (Lemma 1.1); (ii) Theorem U, a
single framework for the earlier defences; (iii) Theorem F, names of
bounded rank, which Theorem S now also covers. Everything is
**[paper]**, checked by its authors only, and needs the Codex referee.

**What it means for the CH-like picture.** If Theorem S survives
refereeing, then with PR #85 Theorem 1.2 the splitting test has a
definite answer for the local test (PR #85 Remark 1.3): **the CH-like
effect (left Cichoń at `ℵ₁`, proved) stops short of splitting.** After
splitting forcing over `L`, `L[x]` has a nameable (`Δ¹₂`) ultrafilter
although `x` splits every set of `L`. This is no longer only
evidence. It is a proof on paper that depends on two things: Theorem S,
and the idealized-forcing step of PR #85 Theorem 1.2, which was taken
from the literature.

Tags: **proved** (self-checked only), **sketch** (argument outlined, a
step not written out), **source** (statement read in the cited source),
**open**.

## 0. Set-up

As in PR #99 §0 and PR #105 §0. Blocks `I_j`, `X_j = I_j ∪ {∗}`,
`|X_j| ≥ 4`. Below `T↾s` (stem ending at a block boundary, `σ = σ(s)`) the
generic real is `ζ ∈ {s} × ∏_{j≥σ} X_j`, and the splitting subtrees are
the full-projection trees: above every node, **all but finitely many**
blocks take every value (PR #85 Lemma 1.1). `w(B) = Σ_{n∈B} 1/n`,
`I = {B : w(B) < ∞}`. A name is a continuous `f : [T↾s] → 2^ω` coded in
`L`, and `ℓ(n)` is the least `k` with `f(y)(n)` depending only on `y↾k`.
`H_K` is the set of histories at level `K`.

From PR #99: KL(p, f, A₀); (R1), (R2); `ρ^i(Q, n) = P_h[f(c⌢h)(n) = i for
all c ∈ Q]`; Theorems A, B, D; Prop 5.1. From PR #105: Theorem 2.6
(staged repair), Lemma 3.1 (König limit type), Theorem 3.2 (group names),
Props 2.4–2.5 (veto), Prop 3.3, Conjecture 3.5. Classes are runs of
`(i′+1)²` consecutive stages, `δ_{i′} = (i′+1)^{−2}`.

**Theorem 2.6′. [proved]** PR #105 Theorem 2.6 holds for any subtree
`q′ ⊆ q` of its tree `q` such that, above every node of `q′`, all but
finitely many blocks in stages of classes the node has not used take
every value in `q′`. *Proof.* The cost bound only uses `q′ ⊆ q`, and
full projection only needs cofinitely many blocks above each node. ∎

## 1. Pass 1: the literature

### 1.1 Halpern–Läuchli and Milliken

The Halpern–Läuchli theorem **[source: as stated in Lambie-Hanson–Zucker,
arXiv:2209.04859, Thm 2.2]**: for finitely many finitely branching trees
`T_0, …, T_{d−1}` of height `ω` and a colouring of the level products
`⊗T` into `r < ω` colours, there are an infinite `a ⊆ ω` and `a`-strong
subtrees `S_i ⊆ T_i` with `⊗S` monochromatic. Milliken's theorem extends
it to colourings of strong subtrees of finite height. Dobrinen–Hathaway
(arXiv:1706.08174, Def 2.9, "tail-cone" HL^tc) allow a sequence of
colourings, but for trees of inaccessible height `κ` **[source]**.

A strong subtree with level set `a` splits fully at levels in `a` and has
one successor per node elsewhere.

**Lemma 1.1. [proved]** Let `∏_m Y_m` be a grouped product (each `Y_m` a
product of the `X_j` over a finite group of blocks), and `S` an `a`-strong
subtree. If `S` is a splitting tree then `a` is cofinite. In particular HL
and Milliken cannot produce splitting subtrees unless they keep almost
every level, which is no thinning at all.

*Proof.* If `m ∉ a` and `m` is above the stem, every node of `S` at level
`m` has one successor, so above any such node the blocks of group `m` take
one value. A splitting tree allows this for only finitely many blocks
above each node, so only finitely many `m` lie outside `a`. ∎

So the HL picture, "thin everywhere except at chosen levels", is the
opposite of a splitting tree, which is "thick in every block, thin in
combinations" (the one-departure trees of PRs #92 and #99). The partition
theorem we want is about *projections*, not about splitting levels.

### 1.2 Creature forcing: bigness and halving

Kellner–Shelah (arXiv:1003.3425, Def 1.11) **[source]**: a creature is
`(B, x)`-big if every colouring of its possibilities into `B` colours is
constant, modulo a subcreature of norm at least `nor − x`, on the part
that depends on the current block. Halving (Def 1.14) lets one first halve
the norm and later restore it. Lemma 1.17 and Cor 1.18 there: sufficient
bigness and halving give properness, `ω^ω`-bounding and continuous reading
of names. They are used for slalom bounds (Lemma 2.10 there), not to
decide names up to a small error. Rosłanowski–Shelah, *Norms on
possibilities I* (arXiv:math/9807172), §2.2 (bigness and halving) and §6.3
(preserving Ramsey ultrafilters) were **not read**: only the table of
contents was available to us.

The natural creature here is a set `Z` of patterns on a finite group `G`
of blocks, with norm `nor(Z) = #{j ∈ G : Z projects onto X_j}`.

**Lemma 1.2 (projection bigness). [proved]** Let `χ : ∏_{j∈G} X_j → k`.
Some colour class projects onto all but at most `k − 1` blocks of `G`. So
bigness holds for this norm, with norm loss `k − 1`.

*Proof.* Induction on the number of colours present. If one colour is
present, its class is the whole product. If every colour present projects
onto every block, we are done. Otherwise some colour `c` misses a value
`v₀` at some block `j₀`. The slice `{ζ_{j₀} = v₀}` is a product over
`G ∖ {j₀}` and uses at most `k − 1` colours (not `c`). By induction some
colour class within the slice projects onto all but `k − 2` blocks of
`G ∖ {j₀}`, so it misses at most `k − 1` blocks of `G`. ∎

**Remark 1.2′. [proved]** The stronger "product" form of bigness, a
monochromatic set `{u} × ∏_{G∖F} X_j` with `F` small, is false. For the
parity colouring `Σ_j [ζ_j odd] mod 2`, every slice that leaves a block
free contains both colours. A first draft of this note claimed the
product form; it is withdrawn. The monochromatic set in Lemma 1.2 is a
colour class, not a product.

**Remark 1.3 (why bigness does not reach KL). [proved]** Projection
bigness controls one colouring of one creature. In KL each point `n` gives
its own colouring of the whole tree up to `ℓ(n)`, and the colour of a
pattern on stage `r` depends on the history before it. Applying bigness
point by point loses one block per point, and a stage carries unboundedly
many points. Pigeonholing points by their colouring fails too: the number
of colourings of a stage grows doubly exponentially in its length, while
its weight grows only linearly. The König limit type of PR #105 Lemma 3.1
is the right replacement: it classifies points by how they see the *past*
(finitely many types at each level), not the stage.

### 1.3 Splitting trees

- Schilhan, *Some combinatorial properties of splitting trees*,
  arXiv:2106.07511 **[source, partial read]**: Def 1.2 (splitting tree:
  `T↾t` covers a cofinite set for every `t`). Cited there: Shelah, `𝕊ℙ` is
  proper and `ω^ω`-bounding; Spinas, continuous reading of names and
  Theorem 1.3 (an analytic set is `ω`-splitting iff it contains the
  branches of a splitting tree). Partition results for **pairs of
  branches**: `2^{<ω} →_Baire (𝕊ℙ)²_j`, but there is a dense set of
  splitting trees `T` with `T ↛_cont (𝕊ℙ)²_2`. Main theorem: splitting
  forcing has no weak Sacks property below any condition.
- Laguzzi–Mildenberger–Stuber-Rousselle, *On splitting trees*,
  arXiv:2004.10840 **[source, partial read]**: Defs 1.2–1.3 (splitting and
  fat splitting trees), Prop 1.5, fat splitting forcing has strong Axiom
  A, every absolute amoeba adds a dominating real, evasion of ground-model
  slaloms.

**Relevance.** (a) The ideal characterisation (Spinas) is what PR #85
Theorem 1.2(b) already uses. (b) Schilhan's negative pair result below a
*dense* set of conditions is a warning for Lemma P (parallel thread):
statements that hold below the full tree can fail below other conditions.
KL is a one-branch statement (each branch has an error), so the pair
result does not transfer directly; we flag it for that thread. (c) We
found no result on preserving positive sets or ultrafilters modulo an
ideal (summable or density zero) under splitting forcing.

### 1.4 What was not read

Rosłanowski–Shelah §§2.2, 6.3; Schilhan §§3–4 and Remark 4.4 (a Sacks
property argument via Zapletal); Laguzzi–Mildenberger–Stuber-Rousselle
§§2–7. Zapletal's work on preserving P-points in definable forcing was not
searched. These are the places a known form of KL would most likely be.

## 2. Pass 2: one theorem for all the defences

### 2.1 Repair systems

**Definition.** A **repair system** for `(T↾s, f, A₁)` is a recursion in
`L` that produces stage boundaries `K_0 = σ < K_1 < …` (grouped into
classes), and at stage `r`:

- a finite non-empty **default set** `D_r ⊆ S_r = ∏_{j∈[K_r,K_{r+1})} X_j`;
- for each base history `b` reached so far, an **admissible set**
  `𝒬_r(b) ⊆ H_{K_r}` with `b ∈ 𝒬_r(b)`;
- for each `b`, `c ∈ 𝒬_r(b)`, `z ∈ D_r`, block `j` of the stage and
  `v ∈ X_j`, a **repair** `M^c_{j,v}(z) ∈ S_r` with value `v` at `j`;

such that

- (U1) *defaults keep admissibility:* `c ∈ 𝒬_r(b)`, `z ∈ D_r` ⇒
  `c⌢z ∈ 𝒬_{r+1}(b⌢z)`;
- (U2) *repairs keep admissibility:* `c⌢M^c_{j,v}(z) ∈ 𝒬_{r+1}(b⌢z)`;
- (U3) *averaging over admissible pasts:* writing
  `ρ^i_r(b, n) = P_{z∈D_r}[f(c⌢z)(n) = i for every c ∈ 𝒬_r(b)]` (with `z`
  uniform on `D_r` and cut at `ℓ(n)`), for every reached `b`

      Σ { (ρ⁰_r + ρ¹_r)(b, n)/n : n ∈ A₁, ℓ(n) ∈ (K_r, K_{r+1}], 1/n ≤ δ_{i′} } ≥ 2δ_{i′}

  where `i′` is the class of stage `r`.

**Theorem U. [proved]** If `(T↾s, f, A₁)` has a repair system for some
positive `A₁ ⊆ A₀`, then KL(T↾s, f, A₀) holds.

*Proof.* Build the default `g` stage by stage, with the base `b_r = g↾K_r`
(`b_0 = s`). At stage `r`, (U3) and linearity give a `z ∈ D_r` such that the
points `n ∈ A₁` of the stage with `f(c⌢z)(n)` the same for all
`c ∈ 𝒬_r(b_r)` weigh at least `2δ_{i′}`. Let `g↾[K_r, K_{r+1}) = z` (the
`<_L`-least such). Split these points by their common value, keep the
heavier half, trim it to weight in `[δ_{i′}, 2δ_{i′}]`, and call it `A^{(r)}`
with value `i_r`. Let `Z_r(c) = {z} ∪ {M^c_{j,v}(z) : j, v}`. It contains
`g↾stage` and projects onto every block of the stage.

Let `q` be the tree of PR #105 Theorem 2.6 built from these `Z_r(c)`, and
`Q_r` its histories at `K_r`. *Invariant:* `Q_r ⊆ 𝒬_r(b_r)`. It holds at
`r = 0`; if it holds at `r`, then each `c⌢z′` with `c ∈ Q_r` and
`z′ ∈ Z_r(c)` lies in `𝒬_{r+1}(b_{r+1})` by (U1) (for `z′ = z`) or (U2).
*(Prot):* for `n ∈ A^{(r)}` and `c ∈ Q_r ⊆ 𝒬_r(b_r)`,
`f(c⌢g↾[K_r, ℓ(n)))(n) = i_r` by the choice of `z`. Theorem 2.6 applies,
with `i` chosen so that `Σ_{i_r = i} w(A^{(r)}) = ∞`. ∎

Theorem U is close to a restatement of KL. Its use is that it separates
the two things a defence must do: *keep the admissible pasts closed under
defaults and repairs* (U1–U2), and *make the future points agree over the
admissible pasts often enough* (U3). The defences found so far differ only
in how they balance the two.

### 2.2 The known defences as repair systems

**Corollary U1 (averaging; PR #99 Thm B, slightly extended). [proved]**
`𝒬_r(b) = H_{K_r}` (everything), `D_r = S_r`, `M^c_{j,v}(z) = z` with block
`j` set to `v`. (U1), (U2) are trivial. (U3) holds for suitable stages iff
for every `K`, `Σ_{n∈A₁, ℓ(n)>K} (ρ⁰ + ρ¹)(H_K, n)/n = ∞`. This is
Theorem B with `ρ⁰ + ρ¹` in place of a fixed `ρ^i`, i.e. PR #105
Lemma 1.1(b) folded in.

**Corollary U2 (local names; PR #99 Thm A). [proved]** Thin `A₁` as in
Theorem A. A point `n` outside `Infl_j` for all `j < K` has `f(c⌢h)(n)`
independent of `c ∈ H_K` (change blocks one at a time), so
`(ρ⁰ + ρ¹)(H_K, n) = 1`, and Corollary U1 applies. So Theorem A is a case
of averaging, not a separate mechanism.

**Corollary U3 (exact repair; PR #99 Thm D, PR #105 Thm 3.2). [proved]**
Take the König limit type of PR #105 Lemma 3.1 with type
`τ_K(n) = E_n^K`. This gives relations `E_K` and positive sets
`B(K) ⊆ A₁`. Let `𝒬_r(b)` be the `E_{K_r}`-class of `b`, and `D_r` a single
default. Then (U1) holds because `E` is a right congruence (Lemma 3.1
below). (U3) holds with `ρ⁰ + ρ¹ = 1` on `B(K_r)`, so the sum is the weight
of `B(K_r)` in the stage, which (R2) makes large. (U2) is exactly "every
change can be repaired back into the default's class", which Theorem D
gets from compensating groups and Theorem 3.2 from recurring letters.

**Corollary U4 (veto; PR #105 Props 2.4–2.5). [proved]** Null default,
`𝒬_r(b) = {c : Q^{𝒢_∞}_{K_r}(c) = Q^{𝒢_∞}_{K_r}(b)}`, and history-dependent
repairs `M^c` (the veto pattern, which reads the parities `L_j(c)`). (U1):
null blocks add 0. (U2): Prop 2.5's full-projection argument. (U3): on
`B(K_r)` the value is `o_n ⊕ Q(c)`, the same for all admissible `c`.

The averaging and exact-repair systems are the two extremes: `𝒬`
everything (no repair needed, agreement must come from averaging), and
`𝒬` one class (agreement is free, repair must be exact). Remark 3.3 of
PR #99 and Remark 2.7 of PR #105 are the mixtures.

**Conjecture U (= PR #105 Conjecture 3.5, sharpened). [open]** For every
continuous `f` and positive `A₀` there are a stem `t ⊇ s` and a positive
`A₁ ⊆ A₀` such that `(T↾t, f, A₁)` has a repair system.

By Theorem U, Conjecture U implies KL at every `T↾s`. Conversely, a kill
at `T↾s` must defeat every repair system below every stem.

## 3. Pass 3: collapse words and names of bounded rank

### 3.1 The limit automaton

Fix positive `A₁ ⊆ A₀` satisfying (R1). Apply PR #105 Lemma 3.1 with
`τ_K(n) = E_n^K`, the relation on `H_K`

    c E_n^K c′  iff  f(c⌢h)(n) = f(c′⌢h)(n) for every h ∈ ∏_{[K, ℓ(n))} X_j.

`E_n^K` is determined by `E_n^{K+1}`: `c E_n^K c′` iff `c⌢x E_n^{K+1} c′⌢x`
for every `x ∈ X_K`. So the types are compatible, and we get relations
`E_K` (the limit type) and positive sets `B(K) = {n ∈ A₁ : ℓ(n) > K,
E_n^K = E_K}`, decreasing in `K`.

**Lemma 3.1 (limit automaton). [proved]** `c E_K c′` iff
`c⌢x E_{K+1} c′⌢x` for every `x`. Hence `S_K = H_K / E_K` with
`τ_K([c], x) = [c⌢x]` is a well-defined layered automaton, and for
`n ∈ B(K)` and `c, c′ ∈ H_K` in the same state, `f(c⌢h)(n) = f(c′⌢h)(n)`
for every `h`.

*Proof.* The first sentence holds for each `E_n^K`, and `E_K = E_n^K`,
`E_{K+1} = E_n^{K+1}` for any `n ∈ B(K+1) ⊆ B(K)`. The rest follows. ∎

For a word `w ∈ ∏_{[K, K′)} X_j` write `τ_w : S_K → S_{K′}`. The **rank**
of `w` is `|τ_w(S_K)|`, and the **minimal rank** at `K` is
`mr(K) = min { |τ_w(S_K)| : K′ > K, w ∈ ∏_{[K,K′)} X_j }`.

**Lemma 3.2. [proved]** `mr` is non-decreasing. If it is bounded, it is
eventually constant, say `m`, from some level `K*` on. Then for every
`K ≥ K*` there is a word `w` from `K` of rank `m` (a **collapse word**),
and every word `u` from a level `K′ ≥ K*` is injective on any set
`τ_w(S_K)` of size `m` with `w` from `K ≥ K*` ending at `K′`.

*Proof.* A word `x⌢u` from `K` has `|τ_{x⌢u}(S_K)| = |τ_u(τ_x(S_K))| ≤
|τ_u(S_{K+1})|`, so `mr(K) ≤ mr(K+1)`. Ranks only drop along a word, so
the minimum is attained at some finite `K′`. For injectivity:
`τ_u(τ_w(S_K)) = τ_{w⌢u}(S_K)` has size `≥ mr(K) = m = |τ_w(S_K)|`. ∎

### 3.2 The theorem

**Theorem F (bounded minimal rank). [proved]** If for some positive
`A₁ ⊆ A₀` (with (R1)) the limit automaton has bounded minimal rank, then
KL(T↾s, f, A₀) holds.

*Proof.* Let `m` and `K*` be as in Lemma 3.2.

*Cells and default.* Build the default `g` beyond `K*` as a concatenation
of collapse words `w_0, w_1, …`, where `w_a` starts at `p_a` and ends at
`p_{a+1}`. Cell `a` is `[p_a, p_{a+1})`. Let `J_a = τ_{w_{a−1}}(S_{p_{a−1}})`
(`m` states at level `p_a`). By Lemma 3.2 the default maps `J_a` onto
`J_{a+1}` bijectively; call this `D_a`, and let
`Φ_a = D_{a−1} ∘ ⋯ ∘ D_1 : J_1 → J_a`.

*Letters.* For a block `i` in cell `a ≥ 1` and `x ∈ X_i`, let `M_{i,x}` be
the map `J_a → S_{p_{a+2}}` that reads `w_a` with block `i` set to `x`, then
`w_{a+1}`. Its image lies in `τ_{w_{a+1}}(S_{p_{a+1}}) = J_{a+2}` and has size
`≥ m` (Lemma 3.2), so `M_{i,x} : J_a → J_{a+2}` is a bijection. Its
**letter** is `λ_{i,x} = Φ_{a+2}^{−1} ∘ M_{i,x} ∘ Φ_a ∈ Sym(J_1)`. The default
value gives the identity `e`.

*Products.* Call a pattern **sparse** if the cells in which it differs
from `g` are pairwise non-adjacent and it changes at most one block in
each. For a sparse pattern changing blocks `i_1 < ⋯ < i_L` (in cells
`a_1 < ⋯ < a_L`, each `a_{l+1} ≥ a_l + 2`), the map from `J_{a}` (any
`a ≤ a_1`) to `J_{a′}` (any `a′ ≥ a_L + 2`) is
`Φ_{a′} ∘ λ_L ∘ ⋯ ∘ λ_1 ∘ Φ_a^{−1}`. *Proof:* the spans `[p_{a_l}, p_{a_l+2})`
are disjoint, each changed span acts as `Φ ∘ λ_l ∘ Φ^{−1}`, and each
unchanged cell as `D`. The state at the start of each changed span lies in
`J_{a_l}`, because the cell before it is unchanged and ends with a collapse
word. So the pattern ends in the default's state iff (starting from the
default's state) `λ_L ⋯ λ_1` fixes it, and in particular if
`λ_L ⋯ λ_1 = e`.

*Recurring letters.* `Sym(J_1)` is finite. Let `G′` be the set of letters
`λ_{i,x}` that occur in infinitely many cells, and `a_0` a cell beyond which
only letters of `G′` occur. `e ∈ G′`. As in PR #105 Theorem 3.2, `H = ⟨G′⟩`
and every element of `H` is a product of at most `m!` letters of `G′`. A
**full window** is a run of cells, beyond `a_0`, containing for each
`γ ∈ G′` a cell with a block and value whose letter is `γ`.

*Stages.* Extend `s` along `g` to the stem `t = g↾p_{a_0}`. Each stage
`[K_r, K_{r+1})` is a union of cells, split into two halves, each a run of
at least `m!` full windows separated by default buffer cells. Its first
cell is a further buffer. Let `K_r⁺ = p_{a+1}` where `a` is the first cell of
stage `r`. Choose `K_{r+1}` so that the points `n ∈ B(K_r⁺)` with
`ℓ(n) ∈ (K_r⁺, K_{r+1}]` and `1/n ≤ δ_{i′}` weigh at least `2δ_{i′}` ((R2)).

*Repairs.* For block `j` in cell `a` of stage `r` and `v ∈ X_j`, with
`γ = λ_{j,v} ∈ G′ ⊆ H`: if `a` is in the first half, write
`γ^{−1} = γ_1 ⋯ γ_L` (`L ≤ m!`, `γ_q ∈ G′`) and realise `γ_L, …, γ_1` in
order, one per full window of the second half. If `a` is in the second
half, realise `γ^{−1}` in the first half so that the product is
`γ · γ_1 ⋯ γ_L = e`. Either way the pattern is sparse (windows are
separated by buffers, and the departure's cell is in the other half), and
its letter product over the stage is `e`. Let `Z_r` be the default stage
plus these patterns. It projects onto every block of the stage. It does
not depend on the history.

*Tree.* Take the tree `q` of PR #105 Theorem 2.6 for these `Z_r`, and let
`q′ ⊆ q` drop the branches whose changed cells are adjacent across a stage
boundary (a change in the last cell of stage `r` and one in the first cell
of stage `r + 1`). Above any node this removes at most the blocks of one
cell, so Theorem 2.6′ applies to `q′`.

*Invariant and protection.* Every branch of `q′` is sparse, and its letter
product over each stage is `e`. A departure in the last cell of a stage has
its span end at `K_{r+1}⁺`, and the first cell of the next stage is a
default cell on every branch that follows `g` there. So every history
`c ∈ F_{K_r}(q′)`, followed by the default first cell of stage `r`, is in the
default's state at `K_r⁺`. For `n ∈ B(K_r⁺)` with `ℓ(n) ∈ (K_r⁺, K_{r+1}]`,
Lemma 3.1 gives `f(c⌢g↾[K_r, ℓ(n)))(n) = f(g)(n)`. Take `A^{(r)}` to be the
heavier half by value, trimmed to weight in `[δ_{i′}, 2δ_{i′}]`. This is
(Prot), and Theorem 2.6′ gives KL(T↾t, f, A₁), hence KL(T↾s, f, A₀). ∎

**Why collapse words remove PR #105's "corridors".** Prop 3.3(b) of PR
#105 tried to merge a departure back into the default within its stage,
and the merge point could drift to later stages. Here the default
*itself* squeezes every past into `m` states after each cell, so a
departure is forgotten except for a permutation of those `m` states, and
permutations are repaired by the group argument. No merge point has to be
found.

**Corollary F1 (finite-state names; closes PR #105 Prop 3.3(b)).
[proved]** If on a positive `A₁` every point is computed by an automaton
with at most `N` states (PR #105 §3.3), then each `E_n^K` has at most `N`
classes, so `|S_K| ≤ N`, `mr ≤ N`, and Theorem F applies.

**Corollary F2. [proved]** Theorem F covers group names (PR #105 Thm 3.2:
all transitions are permutations, `m = |S_K|`), the chain name (PR #105
Prop 2.2: states `(Q, α_last)`, the null value collapses `α_last`, `m = 2`),
parity and additive names (PR #99 Thm C), counters modulo `m`, and
quadratic names over the complete graph. It does **not** cover the PR #92
history name or quadratic names over random graphs: there `mr(K) → ∞`,
and averaging (Cor U1) or the veto (Cor U4) is needed.

The script `uniform-key-lemma/collapse_repair_check.py` builds 60 random
non-stationary automata with 4 states (mostly permutation transitions, so
the eventual rank is 2, 3 or 4), uses collapse words found by exhaustive
search as the default, and checks by dynamic programming that each of
3,296 single departures can be repaired by one-block changes in
non-adjacent later cells. All are repairable.

### 3.3 What a killer must look like now

**Proposition 3.5. [proved]** If KL(T↾s, f, A₀) fails, then for every stem
`t ⊇ s` and positive `A₁ ⊆ A₀`, besides PR #99 Prop 5.1 and PR #105
Prop 3.4: every limit automaton of `A₁` below `t` has **unbounded minimal
rank** (Theorem F), and `(T↾t, f, A₁)` has no repair system (Theorem U).

*Proof.* Contrapositives of Theorems F and U, applied below `T↾t`. ∎

So a killer must keep an unbounded number of pasts apart forever (no word
squeezes them), and the future points must still not agree over any
admissible set that is closed under defaults and repairs. The PR #92
history name keeps pasts apart but lets averaging win. The random-graph
quadratic name keeps pasts apart and is structured, but the veto repairs
it. We know no name that does both.

**Remark 3.6 (collapse plus averaging). [sketch]** For unbounded rank one
can still build the default from words of locally minimal rank, so that
the admissible pasts at each stage live in an image `J` smaller than
`S_K`, and ask for (U3) with `𝒬` the pasts whose state lies in `J`. This
weakens the averaging hypothesis of Cor U1 from "all pasts" to "pasts in a
collapse image". We did not check that (U2) survives when `|J|` grows.

## 4. Cross-check: the steering proof of KL for every condition

While this note was being written, the parallel killer-hunt thread sent a
sketch of a short proof of KL(p, f, A₀) for **every** splitting `p ≤ T`.
They called it a "steering tree", and will write it up in their own PR
(PR #109, `KILLER-HUNT.md`, Theorems J, 1, 2, 3, Cor 4; Codex J33). This section is an **independent write-up and
check** of that argument. The idea is theirs. If it is right, it settles
Conjecture U, makes Theorems U and F special cases, and also makes Lemma
P unnecessary.

**Set-up for an arbitrary condition.** Let `p ≤ T` be a splitting tree,
`f : [p] → 2^ω` continuous and coded in `L`, and `A₀` positive. Let `ℓ(n)`
be the least `k` with `f(y)(n)` depending only on `y↾k` for `y ∈ [p]`
(finite by compactness). `F_k(p)` is the finite set of nodes of `p` that
fix the blocks `< k`. `thr_p(u)` is the least `j₀` such that every block
`j ≥ j₀` has full projection in `[p↾u]`.

(R1_p) *Decided points.* If `A₀ ∩ {ℓ ≤ K}` is positive for some `K`, pick
any `u ∈ F_K(p)`. Then `f(y) ∩ {ℓ ≤ K}` is one set `D` for `y ∈ [p↾u]`, and
`A₀ ∩ {ℓ ≤ K} ∖ D` or `A₀ ∩ {ℓ ≤ K} ∩ D` is positive and decided below
`p↾u`. So assume `w(A₀ ∩ {ℓ ≤ K}) < ∞` for every `K`.

**Default types.** For a node `c` let `d(c)` be the leftmost branch of `p`
through `c` (in a fixed order of the `X_j` in `L`). For `k` and `n ∈ A₀`
with `ℓ(n) > k`, the **default type** of `n` at `k` is

    τ_n^k : F_k(p) → 2,     c ↦ f(d(c))(n).

There are finitely many types, so by (R1_p) some type class has infinite
weight. Let `t_k` be the `<_L`-least such type and `B(k)` its class. Call
`c ∈ F_k(p)` **`i`-good** if `t_k(c) = i`.

**Theorem S (steering; killer-hunt thread). [proved, checked
independently]** For every splitting `p ≤ T`, every continuous `f` and
every positive `A₀`, KL(p, f, A₀) holds.

*Proof.* *Case split.* Either

(a) for every `K` there is `k > K` such that every node of `F_K(p)` has a
0-good extension in `F_k(p)`; or

(b) there is `K₀` such that for every `k > K₀` some node of `F_{K₀}(p)` has
only 1-good extensions in `F_k(p)`. By pigeonhole one node `w₀` does so
for infinitely many `k`, say for `k ∈ M`.

In case (a) let `p′ = p` and `i = 0`. In case (b) let `p′ = p↾w₀` and `i = 1`.
In both cases: for every `K` there is `k > K` such that every node of
`F_K(p′)` has an `i`-good extension in `F_k(p′)`. In case (b) take `k ∈ M`:
every extension of `w₀` at level `k` is 1-good, and for `c` above `w₀` the
branch `d(c)` lies in `p′`. The types were fixed before any stage was
chosen, so the case split does not depend on the construction.

*Stages.* Classes are runs of `(i′+1)²` consecutive steps, with
`δ_{i′} = (i′+1)^{−2}`. By recursion in `L` choose
`k_0 < k′_0 < k_1 < k′_1 < …` with `k_0 = |stem of p′|`:

- `k′_t > k_t` such that every `w ∈ F_{k_t}(p′)` has an `i`-good extension
  `c(w) ∈ F_{k′_t}(p′)`;
- `k_{t+1} > k′_t` with `k_{t+1} ≥ thr_{p′}(w)` for every `w ∈ F_{k_t}(p′)`,
  and so large that the points `n ∈ B(k′_t)` with
  `ℓ(n) ∈ (k′_t, k_{t+1}]` and `1/n ≤ δ_{i′}` (step `t` in class `i′`) weigh
  at least `δ_{i′}`. This is possible because `B(k′_t)` has infinite weight
  and (R1_p) holds. Trim them to a set `A^{(t)}` of weight in
  `[δ_{i′}, 2δ_{i′}]`.

The **canonical path** of `w ∈ F_{k_t}(p′)` is `π(w) = d(c(w))↾k_{t+1}`.

*The tree.* Let `q` be the set of nodes of `p′` that lie on some branch
`y ∈ [p′]` such that, for each step `t`, either `y↾k_{t+1} = π(y↾k_t)`
("`y` follows step `t`") or step `t` is **free** for `y`, with at most two
free steps in each class.

*Full projection.* Let `u ∈ q` and let `t₀` be the step with
`k_{t₀} ≤ |u| < k_{t₀+1}`. Any branch of `q` through `u` has free steps only
among the steps `≤ t₀` before it leaves `u`. Let `t₁ > t₀ + 1` be any step
such that the class of `t₁` comes after the class of `t₀`. Let
`k_{t₁+1} ≤ j < k_{t₁+2}` and `v ∈ X_j`. Extend `u` along canonical paths to
a node `w ∈ F_{k_{t₁}}(p′)`. Since `j ≥ k_{t₁+1} ≥ thr_{p′}(w)`, some `x ∈ [p′↾w]`
has `x_j = v`. The branch that is `x` on `[k_{t₁}, k_{t₁+2})` (free steps
`t₁` and `t₁+1`, at most two per class, since the two steps lie in one
class or in two) and follows canonical paths afterwards is in `[q]` and
passes through `u`. So every block `j ≥ k_{t₁+1}`, for every large `t₁`,
takes every value above `u`: `q` is a splitting tree, `q ≤ p′ ≤ p`.

*Protection.* Let `y ∈ [q]` follow step `t`, `w = y↾k_t`, and `n ∈ A^{(t)}`.
Then `y↾k_{t+1} = d(c(w))↾k_{t+1}` and `ℓ(n) ≤ k_{t+1}`, so
`f(y)(n) = f(d(c(w)))(n) = τ_n^{k′_t}(c(w)) = t_{k′_t}(c(w)) = i`, because
`n ∈ B(k′_t)` and `c(w)` is `i`-good.

*Cost.* Let `A = ⋃_t A^{(t)} ⊆ A₀`; `w(A) ≥ Σ_{i′} (i′+1)² δ_{i′} = ∞`. A
branch `y ∈ [q]` can have `f(y)(n) ≠ i` for `n ∈ A^{(t)}` only if step `t` is
free for `y`: at most two steps per class. So the error
`w(A ∩ f(y))` (for `i = 0`) or `w(A ∖ f(y))` (for `i = 1`) is at most
`Σ_{i′} 2 · 2δ_{i′} < 8`. Every choice is made by a recursion in `L`. ∎

**Checks. [proved]**

- *Density zero.* PR #77 Theorem B says that survival modulo the density
  zero ideal is impossible after any splitting real. The steering
  argument does not transfer to that ideal. A free step costs the whole
  protected piece of that step. A positive set for density must have
  pieces of density bounded below at infinitely many scales, and a branch
  is free in infinitely many steps (two per class). So the errors would
  not be density zero. The proof uses that the summable ideal is additive
  under weights, which is exactly what fails there. No conflict.
- *PR #85 Prop 2.5* (history names defeat protecting all histories with a
  common complement). Theorem S protects only the branches through good
  nodes, and steers every node to one. It never protects all histories.
  No conflict.
- *PR #92, #99, #105.* Theorem S contains PR #92 Thm 4.1, PR #99 Thms A–D,
  PR #105 Prop 2.2, Props 2.4–2.5, Thm 3.2, and Theorems U and F above,
  for every name, and below every condition, not only `T↾s`. It makes
  PR #99 Lemma P (product-like conditions are dense) unnecessary for KL.
- *Why the earlier passes missed it.* PRs #92–#105 fixed one default `g`
  (or random defaults) and asked the far points to agree **over the
  histories**. Theorem S makes the default node-dependent (`d(c)`), and
  classifies points by their whole default type on `F_k(p)`. That type is
  a finite object, so pigeonhole applies. Then it uses the
  tree's freedom to **steer** every node to a good node before the
  protected points are read. Steering is a repair that the defender
  chooses after seeing the type, so the name has no way to make it fail.
  In the language of §2: `𝒬` is the set of good nodes, defaults are
  `d(c)`, and (U2)/(U3) hold by construction.

**Consequence. [proved, given PR #85 Thm 1.2]** By PR #85 Theorem 1.2(a),
KL for all `p ≤ T`, all `f` and all positive `A₀` gives the counterexample
to the **local** Conjecture 11 (PR #85 Remark 1.3). After Shelah's
splitting forcing below `T` over `L`, some ultrafilter of `L` still decides
every new set modulo the summable ideal, and `L[x]` has a nameable
(`Δ¹₂`) ultrafilter in that sense while `x` splits `L`. PR #85 Theorem 1.2
uses an idealized-forcing step taken from sources (Zapletal Prop 2.1.6,
Spinas). That step and Theorem S are **[paper]** and need a referee.

## Status

| Item | Status |
|---|---|
| Lemma 1.1 (strong subtrees are not splitting trees) | proved |
| Lemma 1.2 (projection bigness for colour classes) | proved |
| Remark 1.2′ (product-shaped form is false: parity) | proved |
| Remark 1.3 (bigness does not reach KL) | proved |
| Literature (§1.3–1.4) | source, partial reads |
| Theorem 2.6′ | proved |
| **Theorem U** | **proved** |
| Corollaries U1–U4 | proved |
| **Conjecture U** | **proved** by Theorem S (§4) |
| Lemmas 3.1, 3.2 | proved |
| **Theorem F** | **proved** (+ script) |
| Corollaries F1, F2 | proved |
| Prop 3.5 | proved |
| Remark 3.6 | sketch |
| **Theorem S** (steering, killer-hunt thread; independent check) | **proved** (self-checked) |
| Local Conj 11 counterexample (via PR #85 Thm 1.2) | **proved** given PR #85 Thm 1.2 |

## Sources

- PR #105, `RIGID-GLOBAL-NAMES.md` (merged): Theorem 2.6, Lemma 3.1, Theorem 3.2,
  Props 2.4–2.5, Prop 3.3, Prop 3.4, Conjecture 3.5.
- PR #99, `KEY-LEMMA-ALL-NAMES.md` (branch `claude/project-thread-2ikp0h`):
  §0, (R1), (R2), Theorems A, B, D, Remark 3.3, Prop 5.1.
- PR #85, `SUMMABLE-TWIST-AFTER-SPLITTING.md`: Lemma 1.1, Theorem 1.2,
  Remark 1.3, Prop 2.5. PR #77 Theorem B (density zero).
- The killer-hunt thread ("Hunt for a name that kills splitting"): the
  steering argument of §4 (PR #109, `KILLER-HUNT.md`, Theorems J, 1–3, Cor 4). Their
  sketch was received on 2026-12-01; §4 is our own write-up of it.
- C. Lambie-Hanson, A. Zucker, *Polish space partition principles and the
  Halpern–Läuchli theorem*, arXiv:2209.04859, Thm 2.2 (HL statement).
- N. Dobrinen, D. Hathaway, *Forcing and the Halpern–Läuchli theorem*,
  arXiv:1706.08174, Defs 2.4, 2.7, 2.9.
- J. Kellner, S. Shelah, *Creature forcing and large continuum: the joy of
  halving*, arXiv:1003.3425, Defs 1.11, 1.14, Lemma 1.17, Cor 1.18,
  Lemma 2.10.
- A. Rosłanowski, S. Shelah, *Norms on possibilities I*, arXiv:math/9807172
  (contents only; §§2.2, 6.3 not read).
- J. Schilhan, *Some combinatorial properties of splitting trees*,
  arXiv:2106.07511 (Def 1.2, Thm 1.3 (Spinas), intro partition results;
  partial read).
- G. Laguzzi, H. Mildenberger, B. Stuber-Rousselle, *On splitting trees*,
  arXiv:2004.10840 (Defs 1.2–1.3, Prop 1.5, intro; partial read).
- The sources were read through a fetch tool, in parts; statements marked
  **source** were read there, the rest of those papers was not.
