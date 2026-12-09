# Testing Conjecture 5.2: rigid global names

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-12-01. Follow-up 1 to `KEY-LEMMA-ALL-NAMES.md` (PR #99,
§§5.2–5.3). Checklist: `RIGID-GLOBAL-NAMES-CHECKLIST.md` (frozen, three
passes). Script: `rigid-global-names/rigid_names_check.py`. Codex row: J30.

## Plain-language summary

The splitting question asks whether a nameable (`Δ¹₂`) ultrafilter forces
the splitting number down to `ℵ₁`, the way it forces the left half of
Cichoń's diagram down (PRs #66, #67, #70). PR #85 turned this into a game
about one "key lemma" (KL). An attacker picks a name: a rule that turns the
generic real into a new set. A defender then has to find a tree of
conditions and a large old set on which the new set is decided, up to a
small error. If some name beats every defender, the old ultrafilters are
killed and the answer leans to "yes, `𝔰 = ℵ₁`". If every name loses, there is a nameable
ultrafilter next to a splitting real and the answer is "no" (for this
local test).

PR #99 showed that three kinds of names lose. It said that a winning name
would need three properties at once: **global** (each block of the real
changes much of the new set), **structured** (random defaults do not
help the defender) and **stage-rigid** (a change cannot be undone by a
partner block). It conjectured that no name has all three (Conjecture
5.2). This note builds such names. They all lose.

1. **Majority of ANDs (the suggested candidate) is not structured.** A
   majority vote of many small terms forgets any fixed group of early
   blocks: the early blocks almost never tip the vote. So the PR #99
   averaging defence (Theorem B) beats it (Prop 1.2). This also settles
   PR #99's open remark on counting names.
2. **Parity of ANDs has all three properties, and still loses.** The
   simplest one adds up (mod 2) the products of neighbouring blocks. It is
   global, structured and stage-rigid in exactly PR #99's sense (Prop
   2.1). But the defender wins with **zero** error by a tree that never
   changes two neighbouring blocks at once (Prop 2.2). So **Conjecture
   5.2 is false as stated** (Cor 2.3): the three properties are not what
   makes a name win.
3. **The missing defence is "repair".** In PR #99 every defence used the
   same rules above every node. Here the tree's rules depend on where you
   are: a block may take a value only if the rest of the stage puts the
   running total back. With that, parity of ANDs over any rich graph of
   pairs loses (Props 2.4, 2.5), and so does every name that multiplies
   elements of a finite group, abelian or not, with or without full
   support (Theorem 3.2). A single "staged repair" theorem (Theorem 2.6)
   contains all the defences found so far.
4. **What is left.** A winning name now needs unbounded memory, states
   that disagree with each other (so averaging fails) and changes that no
   later choice can repair. We have no example. Names with a bounded
   number of states are reduced to one question about finite automata
   (Prop 3.3), which is sketched but not finished.

**Verdict.** No kill. Conjecture 5.2 is **false as stated**, but in the
direction that helps the defender. The corrected conjecture (Conjecture
3.5: every name admits a staged repair, possibly mixed with averaging) is
open. Everything is **[paper]**, checked by its author only.

**What it means for the CH-like picture.** This adds to the evidence that
**the CH-like effect (left Cichoń at `ℵ₁`, proved) probably stops short of
splitting.** The names built to be hardest for the defender lose, and they
lose to a mechanism that looks general. It is still evidence, not a
theorem: Conjecture 3.5 and PR #99 Lemma P are both open.

Tags: **proved** (self-checked only), **sketch** (argument outlined, a
step not written out), **source** (statement read or recalled from a
standard reference), **open**.

## 0. Set-up

As in PR #99 §0. Blocks `I_j`, `X_j = I_j ∪ {∗}`, `|X_j| ≥ 4`; below `T↾s`
(stem ending at a block boundary, `σ = σ(s)`) the generic real is
`ζ ∈ {s} × ∏_{j≥σ} X_j`, and splitting subtrees are the full-projection
trees. `w(B) = Σ_{n∈B} 1/n`, `I = {B : w(B) < ∞}`. A name is a continuous
`f : [T↾s] → 2^ω` coded in `L`; `ℓ(n)` is the least `k` such that `f(y)(n)`
depends only on `y↾k`. `H_K(·)` is the set of histories at level `K`.

We use from PR #99: KL(p, f, A₀); the reductions (R1), (R2) (so
`w(A₀ ∩ {ℓ ≤ K}) < ∞` for all `K`); the protection chance
`ρ^i(Q, n) = P_h[f(c⌢h)(n) = i for all c ∈ Q]`; (Avg_i) and Theorem B;
grouped products (Lemma 2.1); the relation `E_n^{K′}`, compensating group
structures, (Comp) and Theorem D; Prop 5.1 and Conjecture 5.2. Classes are
runs of `(i′+1)²` consecutive stages with `δ_{i′} = (i′+1)^{−2}`, as there.

**Values.** On each `X_j` fix `α_j, β_j : X_j → F_2` and a **null value**
`0_j` with `α_j(0_j) = β_j(0_j) = 0`, such that the pairs `(α, β) = (1,0),
(0,1), (1,1)` also occur. This needs `|X_j| ≥ 4`. We drop the index `j`.

## 1. Pass 1: majority of ANDs

### 1.1 What "structured" means for one name

For a stem `t ⊇ s`, `K ≥ σ(t)` and `n` with `ℓ(n) > K`, let

    π_n(t, K) = P_h[ c ↦ f(c⌢h)(n) is not constant on H_K(t) ] = 1 − ρ⁰(H_K(t), n) − ρ¹(H_K(t), n),

the chance that the window `[σ(t), K)` is **pivotal** for `n`.

**Lemma 1.1. [proved]** (a) `ρ^i(H_K(t), n)` is non-increasing in `K`.
(b) If `Σ_{n∈A₁, ℓ(n)>K} (1 − π_n(t, K))/n = ∞` for every `K ≥ σ(t)`, then
(Avg_i) holds for `(T↾t, f, A₁)` for some `i`, and KL(T↾s, f, A₀) holds for
every `A₀ ⊇ A₁`.
(c) Hence, at full products, PR #99 Prop 5.1 item 2 says: for every stem
`t` and positive `A₁ ⊆ A₀` there is `K` with `Σ_{n∈A₁} (1 − π_n(t,K))/n < ∞`.
Some finite window stays pivotal, with probability tending to 1, for
almost all far points.

*Proof.* (a) `H_{K+1}(t) = H_K(t) × X_K`. Writing a tail from `K` as `x⌢h′`,
`ρ^i(H_{K+1}, n) = P_{h′}[f(c⌢x⌢h′)(n) = i for all c and all x]`, which is
at most `P_{x,h′}[f(c⌢x⌢h′)(n) = i for all c] = ρ^i(H_K, n)`.
(b) If (Avg_0) fails at `K₀` and (Avg_1) fails at `K₁`, both fail at
`K = max(K₀, K₁)` by (a). Then `Σ (ρ⁰ + ρ¹)/n < ∞` at `K`, against the
hypothesis. Theorem B gives KL(T↾t, f, A₁), which implies KL(T↾s, f, A₀).
(c) is the contrapositive of (b). ∎

So a structured name must keep a finite window influential for almost all
far points. A majority vote does not do this.

### 1.2 Majority of ANDs over a matching

**Definition.** A **threshold-of-ANDs name** gives each point `n` a set
`P_n` of pairs `{j, j′} ⊆ [σ, ℓ(n))`, sets `S_{n,j} ⊆ X_j`, weights
`w_{n,q} > 0` and a threshold `θ_n`. Put
`ξ_q(y) = [ζ_j ∈ S_{n,j}] · [ζ_{j′} ∈ S_{n,j′}]` for `q = {j, j′}`, and

    f(y)(n) = 1   iff   Σ_{q∈P_n} w_{n,q} ξ_q(y) ≥ θ_n.

The steering session's candidate is this with point-dependent weights.

**Proposition 1.2 (majority of ANDs is pseudo-random). [proved, using a
cited inequality]** Suppose that, on a positive `A₁ ⊆ A₀`:

- each `P_n` is a matching (pairwise disjoint pairs);
- *bounded bias*: `|S_{n,j}|/|X_j| ∈ [p₀, 1 − p₀]` for a fixed `p₀ > 0`;
- *bounded weights*: `w_{n,q} ∈ [1, W]` for a fixed `W`;
- *long matchings*: for every `K` and `M`, the points `n ∈ A₁` with fewer
  than `M` pairs of `P_n` inside `[K, ℓ(n))` have finite weight.

Then for every stem `t` and every `K`, `π_n(t, K) → 0` along `A₁` off a set
of finite weight, and KL(T↾s, f, A₀) holds.

*Proof.* Fix `t` and `K`. Split the sum into the pairs that meet the window
`[σ(t), K)` and the rest `R(h)`. Since `P_n` is a matching, at most
`K − σ(t)` pairs meet the window, so the window part takes values in an
interval of length at most `W(K − σ(t))`, whatever `c` is. If the window is
pivotal for the tail `h`, then `R(h) ∈ [θ_n − W(K−σ(t)), θ_n)`. The terms of
`R(h)` come from disjoint pairs of tail blocks (or one tail block and one
fixed stem block), so they are independent. At least `m_n` of them are
pairs inside `[K, ℓ(n))`, where `w_q ξ_q` takes the value 0 with probability at least
`p₀²` and a value `≥ 1` with probability at least `p₀²`. The
Kolmogorov–Rogozin inequality **[source: standard; e.g. Petrov, *Sums of
independent random variables*, Ch. III]** gives
`P(R ∈ J) ≤ C(p₀) · (|J| + 1)/√m_n` for every interval `J`. So
`π_n(t, K) ≤ C(p₀)(W(K − σ(t)) + 1)/√m_n`, which tends to 0 off a set of finite
weight by "long matchings". Then `Σ_{n∈A₁}(1 − π_n)/n = ∞` (since `w(A₁) = ∞`),
and Lemma 1.1(b) applies at the stem `t = s`. ∎

The script (check 6) shows the decay: with a window of 2 pairs, the pivot
chance is about `0.42, 0.23, 0.12, 0.06` for `16, 64, 256, 1024` pairs.

**Corollary 1.3 (counting names). [proved, same citation]** PR #99 Remark
3.2's counting names `f(y)(n) = [#{j < ℓ(n) : ζ_j ∈ S_{n,j}} ≥ θ_n]`, with
bounded bias and `ℓ(n) → ∞`, satisfy KL by the same proof (single blocks
instead of pairs). They need no compensating groups.

**Remark 1.4. [sketch]** (i) For general pair sets (not matchings) the same
holds if no block lies in more than a small fraction of the pairs, by
anti-concentration for degree-2 polynomials (Carbery–Wright) in place of
Kolmogorov–Rogozin. (ii) If the weights pile up on early pairs, the name
behaves like a pointer into a fixed finite set of blocks. A stem then
decides it, as in PR #99 Example 2.3. We did not write out the dichotomy
in general.

**Lesson of Pass 1.** A majority of many small terms is noise-stable, and
noise-stable names are pseudo-random in PR #99's sense. To stay
structured, the terms must be combined by **parity**.

## 2. Pass 2: parity of ANDs

### 2.1 The chain name

**Definition.** Let `R_k` be disjoint finite sets of points with
`w(R_k) ∈ [1/4, 1]` and `ℓ(n) = k` for `n ∈ R_k`, and put `A₀ = ⋃_k R_k`. The
**chain name** is

    Q_k(ζ) = Σ_{σ ≤ j ≤ k−2} α(ζ_j) β(ζ_{j+1})  (mod 2),      Y = ⋃ { R_k : Q_k(ζ↾k) = 1 }.

**Proposition 2.1 (the chain name has all three properties). [proved]** For
every stem `t ⊇ s` and every positive `A₁ ⊆ A₀`:

(a) *global*: every block `j ≥ σ(t)` has `w(A₁ ∩ Infl^t_j) = ∞`;
(b) *structured*: for every grouped product `q₀` below `T↾t`, every `i`
and every `K` at or beyond the end of its second group, `ρ^i(H_K(q₀), n) = 0`
for every `n` with `ℓ(n) > K`. So (Avg_i) fails below every grouped product;
(c) *stage-rigid*: for every default `g`, all `K < K′ < ℓ(n)`, the relation
`E_n^{K′}` has no compensating group structure on `[K, K′)`. So (Comp) fails.

*Proof.* (a) Take `y` with `β(ζ_{j+1}) = 1` and change `ζ_j` from `0_j` to a
value with `α = 1`. This flips `Q_k` for every `k ≥ j + 2`, so
`Infl^t_j ⊇ ⋃_{k≥j+2} R_k`, which meets `A₁` in infinite weight.

(b) Let `G_m, G_{m+1}` be two consecutive groups below `K`, with `a` the last
block of `G_m` and `a + 1` the first block of `G_{m+1}`. Fix a tail `h` and
`n ∈ R_k`, `k > K`, and regard `F(c) = Q_k(c⌢h)` as a function of
`c ∈ H_K(q₀) = (stem) × ∏ Z_{m′}`. Take the second difference in the
coordinates `z ∈ Z_m`, `u ∈ Z_{m+1}` with everything else fixed. Every term
of `Q_k` that involves at most one of the two groups cancels. The only term
that involves both is `α(ζ_a) β(ζ_{a+1})`, so the second difference is
`(α(z_a) − α(z′_a))(β(u_{a+1}) − β(u′_{a+1}))`. By full projection there are
`z, z′ ∈ Z_m` with different `α` at `a`, and `u, u′ ∈ Z_{m+1}` with different
`β` at `a + 1`. The second difference is then 1, so `F` is not constant.
This holds for every `h`, so `ρ^0 = ρ^1 = 0`.

(c) For `n ∈ R_k` and `K′ < k`,
`Q_k(c⌢h) = Q_{K′}(c) + α(c_{K′−1}) β(h_{K′}) + (terms in h only)`. So
`c E_n^{K′} c′` iff `Q_{K′}(c) = Q_{K′}(c′)` and `α(c_{K′−1}) = α(c′_{K′−1})`.
A compensating structure needs the group containing block `K′ − 1` to have
full projection there, so some `z` has `α(z_{K′−1}) ≠ α(g_{K′−1})`. Then
`c⌢z` and `c⌢g↾[K,K′)` are not `E_n^{K′}`-equivalent. ∎

The "mixture" of PR #99 Remark 3.3 also fails: its pinning step is Theorem
D's compensation, blocked by (c), and its averaging step is (b), where the
chance is 0.

**Proposition 2.2 (the chain name loses, with zero cost). [proved]** For
every `s` and positive `A₀`, KL(T↾s, f, A₀) holds. Every branch of the tree
below has cost 0.

*Proof.* Extend `s` by one null block to `s′`. Let

    q = { y ∈ T↾s′ : for every j ≥ σ(s′), ζ_j ≠ 0_j implies ζ_{j+1} = 0_{j+1} }.

On `[q]` every term `α(ζ_j)β(ζ_{j+1})` with `j ≥ σ(s′) − 1` has a null factor,
so `Q_k(y) = Q_k(s′)` is the same bit `i` for every branch and every `k`.
Then `A₀ ∖ f(y)` (if `i = 1`) or `A₀ ∩ f(y)` (if `i = 0`) is empty for every
`y ∈ [q]`. *Full projection:* above a node `u` of length `m`, every block
`j ≥ m + 1` takes every value `v` on the branch `u⌢0⋯0⌢v⌢0⋯`. ∎

The script checks this exhaustively on 8 blocks (check 1), and checks
(b) and (c) on small cases (checks 2 and 3).

**Corollary 2.3 (Conjecture 5.2 is false as stated). [proved]** The chain
name satisfies none of Theorem A, Theorem B on any grouped product,
Theorem D, or the Remark 3.3 mixture, at any stem and on any positive
subset (Prop 2.1). Yet KL holds (Prop 2.2). So the three properties of
PR #99 Prop 5.1 are necessary for a kill but not sufficient, and the list
of defences in Conjecture 5.2 is incomplete.

The reason is simple. Every PR #99 defence uses a tree in which what a
block may do does not depend on the current node: grouped products, and
one-departure trees with a fixed default. The tree `q` above lets block
`j + 1` move only when block `j` is null. Locality is not a property of
the name alone; here it holds *relative to the null default*.

### 2.2 Quadratic names over a graph: the veto tree

**Definition.** For a graph `𝒢` on `[σ, ∞)`, let `N(j) = {i < j : {i, j} ∈ 𝒢}`
and `L_j(ζ) = Σ_{i∈N(j)} α(ζ_i)`. The **quadratic name** over `𝒢` is

    Q_k(ζ) = Σ_{{i<j}∈𝒢, j<k} α(ζ_i) β(ζ_j) = Σ_{j<k} β(ζ_j) L_j(ζ)   (mod 2),

with `Y` built from the `R_k` as before. The chain is the path graph. For
the complete graph `Q_k` is a function of a 4-state automaton. For a
random graph the state `(Q_k, (L_j)_{j≥k})` carries unboundedly many bits.

Like the chain, these names are global, and for every `n` whose last old
block has a neighbour in the tail they are stage-rigid (the proof of Prop
2.1(c) goes through). At full products they are structured: for `j < K`
with `L_j = 1` on some history, changing `β(ζ_j)` changes `Q_k`, so `ρ = 0`.

**Condition (∗).** For every `m`, all but finitely many `j` have a
neighbour in `[m, j)`. A random graph (each edge with probability 1/2)
satisfies (∗) with probability 1: `P(N(j) ∩ [m, j) = ∅) = 2^{−(j−m)}` is
summable (Borel–Cantelli).

**Proposition 2.4 (the veto tree). [proved]** If `𝒢` satisfies (∗), then
KL(T↾s, f, A₀) holds for every `s` and `A₀`, with cost 0.

*Proof.* Let `T* = {y ∈ T↾s : β(ζ_j) L_j(y) = 0 for every j ≥ σ}`. On `[T*]`
every increment `β(ζ_j)L_j` vanishes, so `Q_k(y) = Q_σ(s)` for all `k`.
*Full projection:* let `u ∈ T*` have length `m`, and let `j > m` have a
neighbour `i₀ ∈ N(j) ∩ [m, j)` (all but finitely many `j`, by (∗)). For a
value `v` with `β(v) = 0`, take `u⌢0⋯0⌢v⌢0⋯`: every block after `u` has
`β = 0`, so every constraint holds. For `β(v) = 1`, let `λ` be the old part
`Σ_{i∈N(j), i<m} α(u_i)`. Put the value with `(α, β) = (λ, 0)` at `i₀`, null
values elsewhere in `[m, j)`, `v` at `j`, and null values after `j`. Then
`L_j = λ + λ = 0`, and every other block after `u` has `β = 0`. ∎

So the defender can "veto" a block: it may take a value with `β = 1` only
if the running parity it reads is 0, and the free blocks before it can
always arrange that. The script checks this on 20 random graphs on 8
blocks (check 4).

**Proposition 2.5 (point-dependent graphs). [proved]** Let each point have
its own graph `𝒢_n` on `[σ, ℓ(n))`, with `f(y)(n) = o_n ⊕ Q^{𝒢_n}(ζ↾ℓ(n))`
(`o_n ∈ F_2`) and `α, β` as above. Suppose *uniform (∗)*: there is
`J(m)` such that for every `n` and every `j ∈ [J(m), ℓ(n))`,
`N_n(j) ∩ [m, j) ≠ ∅`. Then KL(T↾s, f, A₀) holds.

*Proof.* Lemma 3.1 below (König limit type, with the type of `n` at `K`
being `𝒢_n ∩ [0, K)²`) gives a graph `𝒢_∞` and positive sets `B(K)` of points
`n` with `ℓ(n) > K` and `𝒢_n ∩ [0,K)² = 𝒢_∞ ∩ [0,K)²`. `𝒢_∞` satisfies (∗)
with the same `J`. Use the staged one-departure tree with default "null
everywhere after `s`". A branch in stage `[K_r, K_{r+1})` is either null
there or uses a pattern in

    Z_r(c) = { z : Σ_{j ∈ [K_r, K_{r+1})} β(z_j) L^{𝒢_∞}_j(c⌢z) = 0 },     c = the branch's history at K_r,

with at most one non-null stage per class.

*Invariant:* every history `c` of the tree at `K_r` has
`Q^{𝒢_∞}_{K_r}(c) = Q^{𝒢_∞}_σ(s)`, since each stage adds 0.

*Protection:* let `n ∈ B(K_r)` with `ℓ(n) ∈ (K_r, K_{r+1}]`, and let `y` be
null on `[K_r, ℓ(n))`. Blocks in `[K_r, ℓ(n))` have `β = 0`, and for `j < K_r`
the set `N_n(j) ⊆ [0, j)` agrees with `𝒢_∞`. So
`Q^{𝒢_n}(y↾ℓ(n)) = Q^{𝒢_∞}_{K_r}(y↾K_r) = Q^{𝒢_∞}_σ(s)`, the same for all such
`y`. Choose `A^{(r)}` among these points by the value of `o_n`, as in step 1
of PR #99 Theorem D.

*Full projection of `Z_r(c)`:* take block `j` of the stage and value `v`.
If `β(v) = 0`, or `β(v) = 1` and the old part of `L_j` is 0, use `v` at `j` and
null elsewhere. Otherwise, if `j ≥ J(K_r)`, fix `L_j` with an `α`-value at a
neighbour in `[K_r, j)`, as in Prop 2.4. If `j < J(K_r)`, take a later
`j′ ≥ J(j+1)` in the stage, a neighbour `i′ ∈ N_∞(j′) ∩ (j, j′)`, the value
`(0, 1)` at `j′`, and at `i′` the value `(α, 0)` that makes `L_{j′} = 1`. The
stage then adds `1 + 1 = 0`. This needs `K_{r+1} > max_{j < J(K_r)} J(j+1)`,
which we impose. *Cost* is bounded as in Theorem D. ∎

**Remark 2.7 (point-dependent `α, β`). [sketch]** If `α_{n,j}, β_{n,j}`
also depend on `n`, the König limit fixes them on old blocks, but the
protected points' `β_{n,j}` on the current stage are not fixed. The cross
terms `Σ α(c_i) β_{n,j}(g_j)` then vary with the history `c`. With a random
default on the stage, the chance that they are constant over the stage's
histories is at least `2^{−d_r}`, where `d_r` depends only on the stage.
That is a Theorem B step inside a staged repair: PR #99 Remark 3.3's
mixture, with repairs instead of compensating groups. Not written out.

### 2.3 Staged repair: one theorem for all the defences

**Theorem 2.6 (staged repair). [proved]** Suppose a recursion in `L`
produces stage boundaries `K_0 = σ < K_1 < …` (grouped into classes), a
default `g ∈ [T↾s]`, and for each stage `r` and each history `c` at `K_r` a
set `Z_r(c) ⊆ ∏_{j∈[K_r, K_{r+1})} X_j` that contains `g↾[K_r, K_{r+1})` and
has full projection onto every block of the stage. Let

    q = { y ∈ T↾s : y↾[K_r, K_{r+1}) ∈ Z_r(y↾K_r) for every r, and in each class
                    at most one stage has y↾[K_r, K_{r+1}) ≠ g↾[K_r, K_{r+1}) },

and `Q_r = F_{K_r}(q)`. Suppose further that the recursion produces finite
`A^{(r)} ⊆ A₀` with `w(A^{(r)}) ≤ 2δ_{i′}` (stage `r` in class `i′`) and bits
`i_r` such that:

    (Prot)  for every n ∈ A^{(r)} and c ∈ Q_r:  ℓ(n) ∈ (K_r, K_{r+1}] and f(c⌢g↾[K_r, ℓ(n)))(n) = i_r,

and `Σ_{r : i_r = i} w(A^{(r)}) = ∞` for some `i`. Then KL(T↾s, f, A₀) holds.

*Proof.* `q` has full projection: above any node, a block in a stage of a
later class that the branch has not used takes any value. Follow `g` up to
that stage, then use an element of `Z_r(c)`. If `y ∈ [q]` follows `g` on stage `r`, then
`y↾K_r ∈ Q_r`, so (Prot) gives `f(y)(n) = i_r` for `n ∈ A^{(r)}`. A branch
leaves `g` in at most one stage per class. So with `A = ⋃_{i_r = i} A^{(r)}`,
the error `w(A ∩ f(y))` (or `w(A ∖ f(y))`) is at most `Σ_{i′} 2δ_{i′} < 4`. ∎

**Instances.** Theorem A: stages are the groups `G_t`, `Z = everything`,
and (Prot) holds by non-influence. Theorem B: `Z = everything`, and (Prot)
holds for a set of protected points that random defaults make large. Theorem D:
`Z_r = ∏ Z_G` (independent of `c`), and (Prot) holds by types plus compensation.
Prop 2.2 needs no stages, since its tree has cost 0 outright. Props 2.4–2.5:
`Z_r(c)` depends on `c` through the parity `L_j` it reads.
Theorem 3.2 below: `Z` is the set of patterns whose group product is `e`.

The new ingredient compared with PR #99 is that `Z_r(c)` may depend on the
history `c`. Theorem 2.6 is close to a restatement of KL, but it isolates
what has to be checked: the protected set must be large, and every value
at every block must be repairable within its stage.

## 3. Pass 3: group names, finite-state names, and what is left

### 3.1 The König limit type

**Lemma 3.1. [proved]** Suppose each point `n ∈ A₁` (positive, satisfying
(R1)) has, for each `K < ℓ(n)`, a type `τ_K(n)` in a finite set `𝒯_K`, with
`τ_K(n)` determined by `τ_{K+1}(n)` through a fixed map `𝒯_{K+1} → 𝒯_K`. Then
there are types `t_K ∈ 𝒯_K` (compatible, and definable in `L`) such that for every
`K` the set `B(K) = {n ∈ A₁ : ℓ(n) > K, τ_K(n) = t_K}` is positive.
Moreover `B(K+1) ⊆ B(K)`, since the types are compatible.

*Proof.* Call `t ∈ 𝒯_K` positive if the points `n` with `ℓ(n) > K` and
`τ_K(n) = t` have infinite weight. The positive types form a finitely
branching tree under the restriction maps. Every positive `t ∈ 𝒯_K` has a
positive extension in `𝒯_{K+1}`: the points with `ℓ(n) = K + 1` have finite
weight by (R1), and the rest split into finitely many types. The empty
type is positive, so König's lemma gives an infinite branch. Take the
leftmost one in a fixed order of the `𝒯_K` in `L`. ∎

This replaces PR #99 Theorem D's stage-by-stage pigeonhole: the defender
knows the whole limit type before it chooses any stage.

### 3.2 Group names

**Theorem 3.2 (group names lose). [proved]** Let `Γ` be a finite group, and
for each point `n` and block `j < ℓ(n)` let `A_{n,j} : X_j → Γ` be any map.
Put `π_n(ζ↾k) = A_{n,k−1}(ζ_{k−1}) ⋯ A_{n,0}(ζ_0)` and
`f(y)(n) = F_n(π_n(ζ↾ℓ(n)))` with `F_n : Γ → 2`. Then KL(T↾s, f, A₀) holds
for every `s` and positive `A₀`.

There is no full-support hypothesis, `Γ` need not be abelian, and the maps
depend on `n`. This contains PR #99 Theorem C.

*Proof.* *Limit maps.* Apply Lemma 3.1 to `A₀` with the type of `n` at `K`
being `(A_{n,j})_{j<K}` (finitely many choices). This gives maps `A_j` and
positive sets `B(K)` of points whose maps agree with them below `K`.

*Normal form.* Fix a default branch `g ∈ [T↾s]` and put
`E_k = A_{k−1}(g_{k−1}) ⋯ A_0(g_0)`. For `y ∈ [T↾s]` let
`b_j(y) = A_j(g_j)^{−1} A_j(ζ_j)` and `ĉ_j(y) = E_j^{−1} b_j(y) E_j`. Then

    π(ζ↾k) = E_k · ĉ_{k−1}(y) ⋯ ĉ_0(y),

by induction on `k`: `A_k(ζ_k) E_k ĉ_{k−1}⋯ĉ_0 = A_k(g_k) b_k E_k ĉ_{k−1}⋯ĉ_0 = E_{k+1} ĉ_k ĉ_{k−1}⋯ĉ_0`.
Here `ĉ_j(y)` lies in `Ĉ_j = {E_j^{−1} A_j(g_j)^{−1} A_j(x) E_j : x ∈ X_j}`,
which contains `e`.

*The recurring letters.* Let `G′` be the set of `γ ∈ Γ` that lie in `Ĉ_j` for
infinitely many `j`. Since `Γ` is finite, there is `m₀` with `Ĉ_j ⊆ G′` for
all `j ≥ m₀`. Let `H = ⟨G′⟩`. Since `e ∈ G′`, the sets of products of at
most `ℓ` letters from `G′` increase with `ℓ`, and they stabilise by
`ℓ = |Γ|` at a set closed under multiplication, which is `H` (`H` is finite). So every
element of `H` is a product of at most `|Γ|` letters from `G′`. Call a
window of blocks **full** if for every `γ ∈ G′` it contains a block `j` with
`γ ∈ Ĉ_j`. Beyond any point there are full windows.

*Stages.* Extend `s` along `g` to the stem `t = g↾max(σ, m₀)`. Choose each
stage `[K_r, K_{r+1})` so that it splits into two halves, each a
concatenation of at least `|Γ|` full windows, and so that the points of
`B(K_r)` with `ℓ(n) ∈ (K_r, K_{r+1}]` and `1/n ≤ δ_{i′}` weigh at least
`2δ_{i′}` ((R2)). Let

    Z_r = { z : ĉ_{K_{r+1}−1}(z) ⋯ ĉ_{K_r}(z) = e }   (independent of the history).

*Full projection of `Z_r`.* Let `j` be in the stage, `v ∈ X_j`, and
`γ = ĉ_j(v) ∈ G′ ⊆ H`. Write `γ^{−1}` as `γ_1 ⋯ γ_L` with `γ_q ∈ G′` and
`L ≤ |Γ|`. If `j` is in the first half, place `γ_q` in the `q`-th full window
of the second half, counting from the end, at a block whose `Ĉ` contains it, with `e` (the
default value) everywhere else. The product is then `γ_1⋯γ_L · γ = e`. If `j` is in
the second half, place the letters in the first half. The product is then
`γ · γ_1⋯γ_L = e`.

*Invariant and protection.* Every history `c` of the tree at `K_r` has
`ĉ`-product `e` on every stage, and `e` on the stem, so `π(c) = E_{K_r}`.
For `n ∈ B(K_r)` with `ℓ(n)` in stage `r` and `y` following `g` on
`[K_r, ℓ(n))`, `n`'s maps agree with the limit maps below `K_r`, so

    π_n(ζ↾ℓ(n)) = A_{n,ℓ(n)−1}(g) ⋯ A_{n,K_r}(g) · E_{K_r},

which is independent of `y`. Take `A^{(r)}` to be the larger half by the
value `F_n(·)`, trimmed to weight in `[δ_{i′}, 2δ_{i′}]`. Then (Prot)
holds and Theorem 2.6 applies. ∎

The script checks the repair step for `Γ = S₃` with non-surjective block
maps on stages of 6 blocks (check 5: every block and value is repairable
in 30 of 30 random instances).

### 3.3 Finite-state names

**Definition.** A **finite-state name** has a finite set `S` (`|S| ≤ N` for
all points), a start state, transitions `τ_{n,j} : S × X_j → S` and outputs
`o_n : S → 2`. Then `f(y)(n) = o_n(state of n after reading ζ↾ℓ(n))`.
Parity, the chain (states `(Q, α_last)`), quadratic names over the
complete graph, counters mod `m` and group names are all finite-state.
Majority and quadratic names over random graphs are not.

**Proposition 3.3. [(a) proved, (b) sketch]**
(a) By Lemma 3.1 (types = transitions below `K`) there is one limit automaton
`(τ_j)` and positive sets `B(K)`. If the limit automaton has a stem, a
default `g` and stages in which every value at every block can be repaired
(some pattern through it returns to the default's state at the end of the
stage), then KL(T↾s, f, A₀) holds. The proof is that of Theorem 3.2 with
"same state" in place of "same group element".
(b) *Sketch.* For a state `x` at level `m`, let `ν(x, m)` be the lim inf over
`k` of the number of states reachable at level `k`. It does not increase
along paths. Take a stem whose state minimises `ν`. Then every state
reachable later has the same `ν`, and its reachable set at level `k` equals
the stem's at infinitely many "tight" levels `k`. So any finitely many
departures can be merged with the default at a common tight level. *Missing
step:* the level at which a departure's reachable set recovers can grow
with the block ("corridors"), so a departure late in a stage may only merge
in a later stage. The bookkeeping for repairs that spill into the next
stage is not written out.

### 3.4 What a killer must look like now

**Proposition 3.4 (shape of a kill, revised). [proved]** If KL(T↾s, f, A₀)
fails, then for every stem `t ⊇ s` and positive `A₁ ⊆ A₀`, besides PR #99
Prop 5.1:

1. some finite window beyond `t` is pivotal for almost all far points of
   `A₁`, with probability tending to 1 (Lemma 1.1);
2. `f` is not a threshold-of-ANDs name as in Prop 1.2, nor a counting name
   as in Cor 1.3, on `A₁`;
3. `f` is not a quadratic name with uniform (∗) on `A₁` (Props 2.4–2.5);
4. `f` is not a group name on `A₁` (Theorem 3.2);
5. no staged repair (Theorem 2.6) exists for `(T↾t, f, A₁)`.

*Proof.* Each item is the contrapositive of the cited result applied to
`(T↾t, f, A₁)`, since KL there implies KL(T↾s, f, A₀). ∎

Taken together: a killer needs **unbounded memory**, as group names and
(if Prop 3.3(b) holds) all finite-state names lose. It needs histories that
**disagree** on the future, as names whose histories are roughly independent,
like the PR #92 history name, lose to averaging. And it needs changes that
**cannot be repaired** inside a stage, as quadratic names lose to the veto.
The history name has the first property only, and the random-graph
quadratic name has the first two. We know no name with all three.

**Conjecture 3.5 (= Conjecture 5.2′). [open]** For every continuous `f` and
positive `A₀` there are a stem `t ⊇ s` and a positive `A₁ ⊆ A₀` such that
`(T↾t, f, A₁)` admits a staged repair (Theorem 2.6) whose protected sets come
from either exact repair (equal states, as in §§2–3) or averaging over
random defaults (as in Theorem B), stage by stage.

With PR #99 Lemma P, Conjecture 3.5 for all products `∏ Y_m` gives KL densely
below `T`, and so a `Δ¹₂` ultrafilter in `L[x]` with `x` splitting `L` (PR #85
Theorem 1.2(a)): the counterexample to local Conjecture 11.

**Next attack (for a new thread).** Two concrete targets. (i) Finish Prop
3.3(b): finite-state names, that is, repairs that spill over corridors into
the next stage. (ii) Look for a killer among names with unbounded memory
whose states pair off into complements, for example a parity whose terms are
ANDs of a block with a *history-random* function of the past. Prop 2.4's
veto handles these when the past can steer the function to 0. The test
is whether an adversarial choice can make every path into block `j` read 1,
without the name becoming additive (Theorem 3.2) or local (Theorem A).

## 4. Status

| item | status |
|---|---|
| Lemma 1.1: `ρ` antitone; structured = some window pivotal w.p. → 1 | proved |
| **Prop 1.2**: majority of ANDs over a matching satisfies (Avg) ⇒ KL | **proved** (Kolmogorov–Rogozin cited) |
| Cor 1.3: counting names (PR #99 Remark 3.2) | proved (same citation) |
| Remark 1.4: general pair graphs, concentrated weights | sketch |
| **Prop 2.1**: chain name is global, structured on every grouped product, stage-rigid | **proved** (+ script) |
| **Prop 2.2**: chain name satisfies KL with cost 0 | **proved** (+ script) |
| **Cor 2.3**: Conjecture 5.2 is false as stated | **proved** |
| Prop 2.4: quadratic names over graphs with (∗): veto tree, cost 0 | proved (+ script) |
| Prop 2.5: point-dependent graphs under uniform (∗) | proved |
| Remark 2.7: point-dependent `α, β` | sketch |
| **Theorem 2.6**: staged repair with node-dependent repairs | **proved** |
| Lemma 3.1: König limit type | proved |
| **Theorem 3.2**: group names (any finite group, no full support, point-dependent) satisfy KL | **proved** (+ script) |
| Prop 3.3(a): finite-state names reduce to one limit automaton | proved |
| Prop 3.3(b): every limit automaton admits staged repair | sketch (corridors) |
| Prop 3.4: revised shape of a kill | proved |
| **Conjecture 3.5** (= 5.2′) | **open** |
| KL densely below `T` / local Conjecture 11 counterexample | **open** (Conj 3.5 + Lemma P) |

## Sources

- PR #99, `KEY-LEMMA-ALL-NAMES.md` (branch `claude/project-thread-2ikp0h`,
  unmerged when this was written): §0, (R1), (R2), Theorem A, Cor A′,
  Theorem B, Lemma 2.1, Example 2.3, §3.1 (types, compensation), Theorem C,
  Theorem D, Remarks 3.2–3.3, Prop 5.1, Conjecture 5.2, Lemma P.
- PR #85, `SUMMABLE-TWIST-AFTER-SPLITTING.md`: Theorem 1.2, Ex 2.1, Prop
  2.2, Lemma 2.3 (finite-path game; not needed, since no kill was found).
- PR #92, `HISTORY-NAME-KEY-LEMMA.md`: the history name (as an example of
  unbounded memory with independent histories).
- Kolmogorov–Rogozin concentration inequality, and Carbery–Wright
  anti-concentration (Remark 1.4 only): standard, **recalled, not re-read**
  for this note.
- No literature search was made for staged-repair or Halpern–Läuchli-type
  partition theorems for splitting trees. That search is worth doing before
  refereeing, as is PR #99's suggested check of the creature-forcing
  literature.
