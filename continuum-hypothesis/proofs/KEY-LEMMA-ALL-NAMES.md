# The key lemma for all names: local, pseudo-random and additive names

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-12-01. Follow-up to `HISTORY-NAME-KEY-LEMMA.md` (PR #92,
§§5.4–5.5) and `SUMMABLE-TWIST-AFTER-SPLITTING.md` (PR #85). Checklist:
`KEY-LEMMA-ALL-NAMES-CHECKLIST.md` (frozen, three passes). Script:
`key-lemma-all-names/pair_compensation_check.py`. Codex row: J27.

## Plain-language summary

PR #85 reduced one question to a "key lemma" (KL). After Shelah's
splitting forcing below the tree `T`, does an old ultrafilter still decide
every new set, up to a set of convergent harmonic sum? If KL holds for
every name below every condition, then `L[x]` has a nameable (`Δ¹₂`)
ultrafilter even though `x` splits `L`. That is a counterexample to the
local Conjecture 11. If KL fails once, the old ultrafilters are killed.

PR #92 showed that the strongest kill candidate (a pseudo-random "history
name") fails. This note tries to prove KL for **every** name, by sorting
names into kinds and giving a defence for each kind.

1. **Local names lose** (Theorem A). If each block of the generic real
   can change only a "small" part of the new set (finite harmonic weight,
   after thinning the old set), the defender wins. The tree lets each
   branch leave a fixed default path in at most one group of blocks per
   "class". This covers every killer from PR #85 §1.
2. **Pseudo-random names lose** (Theorem B). PR #92's argument works for
   every name, not just the history name, once one number is large enough:
   the chance, over a random default path, that a point is outside the new
   set for *all* the histories the tree must protect. The defender needs
   these chances to have divergent harmonic sum. Pinning trees (PR #85
   Prop 2.2) fit into the same theorem by grouping blocks.
3. **Additive names lose** (Theorems C and D). If a point's membership is
   a parity (or a sum in a finite group) of contributions from all earlier
   blocks, with point-dependent weights, the defender wins by a new
   method: sort the old set by "type" (finitely many types for each finite
   window), then build a tree in which every change in one block is undone
   by a partner block, so the sum carried forward never changes.
4. **Arbitrary conditions.** KL is needed below every condition, not only
   the product trees `T↾s`. Pass 2 shows that "all names" absorbs any
   change of coordinates, so it is enough to find, below every condition,
   a subtree that looks like a product ("Lemma P"). That lemma is
   sketched, not proved: trees can decide blocks far above a node
   (Example 4.2), and the bookkeeping for that is not finished.
5. **What is left.** A name that kills would have to be all three of the
   following: global (many blocks change much of the set), structured
   (the averaging chances go to 0), and not undoable by partner blocks
   ("stage-rigid", §4.3). We have no example of such a name, and we could
   not prove that none exists.

**Verdict.** KL for all names is **not proved**. It is proved for three
broad kinds of names at every `T↾s` (local, pseudo-random in the sense of
Theorem B, additive with full support), and their combinations through
grouped products. The remaining gap is described exactly (§4.3), and the
step from `T↾s` to arbitrary conditions is reduced to Lemma P (sketch).
Everything is **[paper]**: checked by its author only.

**What it means for the CH-like picture.** Earlier PRs proved that a
nameable (`Δ¹₂`) ultrafilter makes the left half of Cichoń's diagram equal
to `ℵ₁` (PRs #66, #67, #70). That is the CH-like effect: growth, category
and measure behave as if CH held, near the ultrafilter. The open part is
whether it also reaches splitting, that is, whether some ultrafilter of
`L` must still generate. A killer name would say yes. Every kind of name
we can describe now fails to kill. So **the CH-like effect (left Cichoń at
`ℵ₁`, proved) probably stops short of splitting.** This is evidence, not a
theorem. A full proof needs the last kind of name (§4.3) and Lemma P.

Tags: **proved** (self-checked only), **sketch** (argument outlined, a
step not written out), **source** (statement read), **open**.

## 0. Set-up

As in PR #85 §0 and PR #92 §0. Blocks `I_j = [b_j, b_{j+1})`, `Σ 1/b_j < ∞`,
`X_j = I_j ∪ {∗}`, `|X_j| ≥ 4`. Below `T` the generic real is
`ζ ∈ ∏_j X_j` and splitting subtrees are the full-projection trees (PR #85
Lemma 1.1). `w(B) = Σ_{n∈B} 1/n`, `I = {B : w(B) < ∞}`, "positive" means
`∉ I`. For a stem `s ∈ T`, write `σ = σ(s)` for the number of blocks that
`s` fixes, and `H_K(s)` for the histories `ζ↾K` of branches of `T↾s`.
Since KL(T↾s′, f, A₀) implies KL(T↾s, f, A₀) for `s′ ⊇ s`, we may extend `s` to
end at a block boundary; then `[T↾s] = {s} × ∏_{j≥σ} X_j` is a product. Blocks
need not grow in §§1–3.

`f : [T] → 2^ω` is continuous and coded in `L`. For each `n`, `ℓ(n)` is the
least `k` such that `f(y)(n)` depends only on `y↾k` for `y ∈ [T↾s]` (finite
by compactness). For `c ∈ H_K(s)` and `h ∈ ∏_{j∈[K,ℓ(n))} X_j` with
`K ≤ ℓ(n)`, `f(c⌢h)(n)` is well defined.

**KL(p, f, A₀)** (PR #85 §1.2): there are a splitting `q ≤ p`, a positive
`A ⊆ A₀` and `i ∈ 2` with `A ∩ f(y) ∈ I` (if `i = 0`) or `A ∖ f(y) ∈ I` (if
`i = 1`) for every `y ∈ [q]`. By PR #85 Theorem 1.2(a), KL for all
`p ≤ T`, all `f` and all positive `A₀` gives the local Conjecture 11
counterexample. Note that KL(p′, f, A₀) for some `p′ ≤ p` implies
KL(p, f, A₀).

**Two preliminary reductions. [proved]**

(R1) *Decided points.* If `A₀ ∩ {n : ℓ(n) ≤ K}` is positive for some `K`,
extend `s` to `t` fixing blocks `< K`. Then `f(y) ∩ {ℓ ≤ K}` is the same
set `D` for all `y ∈ [T↾t]`, and `A = A₀ ∩ {ℓ ≤ K} ∖ D` or `A₀ ∩ {ℓ ≤ K} ∩ D`
is positive and decided. So from now on `w(A₀ ∩ {ℓ ≤ K}) < ∞` for every `K`.

(R2) *Stage sums.* By (R1), for every `K` and every `N`, all but finitely
many `n` with `ℓ(n) ≥ K` exceed `N`, and the weight of `A₀ ∩ {K ≤ ℓ < K′}`
tends to `∞` as `K′ → ∞`.

## 1. Pass 1a: local names

**Definition.** For a block `j ≥ σ`, the **influence set** is
`Infl_j = {n : f(y)(n) ≠ f(y′)(n) for some y, y′ ∈ [T↾s] that differ only in block j}`.

**Theorem A (local names). [proved]** If `w(A₀ ∩ Infl_j) < ∞` for every
`j ≥ σ`, then KL(T↾s, f, A₀) holds.

*Proof.* Fix any branch `g ∈ [T↾s]` (the default). One of
`A₀ ∖ f(g)`, `A₀ ∩ f(g)` is positive; call it `A^i` (`i = 0` for the first).
Put `U_J = ⋃_{σ ≤ j < J} Infl_j`, so `w(A₀ ∩ U_J) < ∞` and `A^i ∖ U_J` is
positive for every `J`. Choose `J_0 = σ < J_1 < J_2 < …` and finite sets
`C_t ⊆ A^i ∖ U_{J_t}` with `w(C_t) ∈ [1/(t+1), 2/(t+1)]` and
`ℓ(n) ≤ J_{t+1}` for `n ∈ C_t` (pick points `n > t+1` from the positive set
`A^i ∖ U_{J_t}`, then let `J_{t+1}` exceed their `ℓ`). Let `G_t = [J_t, J_{t+1})`.

*Claim.* For `n ∈ C_t` and `y, y′ ∈ [T↾s]` with `y↾G_t = y′↾G_t`,
`f(y)(n) = f(y′)(n)`. Indeed blocks `< σ` agree, blocks `≥ J_{t+1} ≥ ℓ(n)`
do not matter, and the blocks in `[σ, J_t)` can be changed from `y` to `y′`
one at a time. `T↾s` is a product above `σ`, so each intermediate sequence
is a branch of `T↾s`, and no single step changes `f(·)(n)`, since
`n ∉ Infl_j` for `j < J_t`.

Put class `k` = the groups `G_t` with `t ∈ [2^k, 2^{k+1})`, and

    q = {y ∈ T↾s : for each k, y differs from g on at most one group G_t with t in class k}.

`q` is a full-projection tree: above any node, a block in a group of a
later, unused class takes any value (change that one group, follow `g`
elsewhere in the class). Let `A = ⋃_t C_t ⊆ A₀`; `w(A) ≥ Σ 1/(t+1) = ∞`. For
`y ∈ [q]` and `n ∈ C_t` with `y↾G_t = g↾G_t`, the Claim gives
`f(y)(n) = f(g)(n)`, so `n` costs nothing. A branch differs from `g` on at
most one group per class, and `w(C_t) ≤ 2/(t+1) ≤ 2^{1−k}` in class `k`. So
the cost is at most `Σ_{t<1} w(C_t) + Σ_k 2^{1−k} ≤ 2 + 4`. ∎

**Corollary A′. [proved]** If for some `t ⊇ s` in `T` and positive
`A₁ ⊆ A₀` every block `j ≥ σ(t)` has `w(A₁ ∩ Infl^t_j) < ∞` (influence
computed in `[T↾t]`), then KL(T↾s, f, A₀). *Proof.* Theorem A for
`(T↾t, f, A₁)`, and `T↾t ≤ T↾s`. ∎

**Examples covered. [proved]** PR #85 Prop 1.4 and Cor 1.5 (block-local
and group-local names: every block influences a finite set). Names in
which point `n` depends on a set `J(n)` of blocks with
`P(j ∈ J(n)) = p_j < 1` independently (any "random sparse" dependence):
the points with `J(n) ∩ [σ, J) = ∅` have positive density for each `J`, so
the thinning in the proof finds `C_t` directly. Pointer names, where a tail
of blocks addresses one earlier block, are covered by Theorem B below
(§2.3), not by Theorem A.

**What Theorem A cannot do. [proved]** For the parity name (PR #85
Ex 2.1) and the history name (PR #92), every block `j ≥ σ` influences all
points with `ℓ(n) > j`, so no positive `A₁` and no stem satisfies the
hypothesis. Call a name **global on `A₀`** if for every `t` and every
positive `A₁ ⊆ A₀` some block `j ≥ σ(t)` has `w(A₁ ∩ Infl^t_j) = ∞`. The
rest of the note is about global names.

## 2. Pass 1b: pseudo-random names (averaging, for every name)

### 2.1 The averaging criterion

For `K ≥ σ`, `Q ⊆ H_K(s)`, a point `n` with `ℓ(n) ≥ K` and `i ∈ 2`, let

    ρ^i(Q, n) = P_h[ f(c⌢h)(n) = i for every c ∈ Q ],

with `h` uniform on `∏_{j∈[K,ℓ(n))} X_j`. It is antitone in `Q`.

**Theorem B (averaging criterion). [proved]** Suppose that for some
`i ∈ 2` and every `K ≥ σ`

    (Avg_i)    Σ_{n ∈ A₀, ℓ(n) ≥ K} ρ^i(H_K(s), n) / n = ∞.

Then KL(T↾s, f, A₀) holds with this `i`.

*Proof.* This is PR #92 Theorem 4.1 with the name-specific step removed.
Take the staged one-departure tree of PR #92 §4.1 with stage boundaries
`K_0 = σ < K_1 < …`, classes of `(i′+1)²` stages, `δ_{i′} = (i′+1)^{−2}`,
and defaults `g`. PR #92 Lemma 4.2 uses nothing about the name: for `k` in
stage `r` of class `i′`, the histories `y↾k` of branches `y ∈ [q]` with
`dep_{i′}(y) ∉ [K_r, k)` are exactly `Q_r × {g↾[K_r, k)}`, where
`Q_r = F_{K_r}(q) ⊆ H_{K_r}(s)`.

*Recursion.* Given `K_r` and `g↾[σ, K_r)`, `Q_r` is determined. Call `n`
**protected by `g`** if `ℓ(n) ≥ K_r` and `f(c⌢g↾[K_r, ℓ(n)))(n) = i` for all
`c ∈ Q_r`. Since `ρ^i(Q_r, n) ≥ ρ^i(H_{K_r}(s), n)`, (Avg_i) and (R2) give a
`K_{r+1}` such that the points `n ∈ A₀` with `ℓ(n) ∈ [K_r, K_{r+1})` and
`1/n ≤ δ_{i′}` have `Σ ρ^i(Q_r, n)/n ≥ δ_{i′}`. A uniformly random
`g↾[K_r, K_{r+1})` restricts to a uniform `h` on each `[K_r, ℓ(n))`, so the
expected weight of protected points is at least `δ_{i′}`; take the
`<_L`-least `g↾[K_r, K_{r+1})` that reaches it. Let `A^{(r)}` be a set of
protected points of this stage with weight in `[δ_{i′}, 2δ_{i′}]`.

*Cost.* For `i = 0`: if `y ∈ [q]`, `n ∈ A^{(r)}` and `dep_{i′}(y) ∉ [K_r, ℓ(n))`,
then `y↾ℓ(n) ∈ Q_r × {g↾[K_r, ℓ(n))}`, so `f(y)(n) = 0` and `n ∉ A ∩ f(y)`.
Otherwise the class-`i′` departure of `y` lies in stage `r`, which happens
in at most one stage per class. So `w(A ∩ f(y)) ≤ Σ_{i′} 2δ_{i′} < 4`, where
`A = ⋃_r A^{(r)}` has `w(A) ≥ Σ_{i′}(i′+1)² δ_{i′} = ∞`. For `i = 1`
replace `A ∩ f(y)` by `A ∖ f(y)`. Everything is a recursion in `L`. ∎

**Corollary B1. [proved]** PR #92 Theorem 4.1: by its (Gen),
`ρ^0(H_K(s), n) ≥ 2^{−|H_K(s)|}/2` for all `n ∈ R_k` outside a set of
weight `k^{−2}`, so (Avg_0) holds for every positive `A₀`.

**Remark B2 (why the hypothesis quantifies over all `K`).** The recursion
needs a protected weight of `δ` in *every* stage, and `Q_r` grows with `r`
(PR #85 Lemma 2.4: `|Q_r| ≥ |X_{K_r − 1}|`). (Avg_i) for small `K` only is
not enough. Antitonicity lets us state it for the full `H_K(s)`, which is
the worst case.

### 2.2 Grouped products: pinning inside the averaging theorem

**Definition.** A **grouped product** below `T↾s` is given by consecutive
finite groups of blocks `G_0 < G_1 < …` covering `[σ, ∞)`, and sets
`Z_m ⊆ ∏_{j∈G_m} X_j` with full projection onto every block of `G_m`. Its
branches are `[q₀] = {y ∈ [T↾s] : y↾G_m ∈ Z_m for all m}`.

**Lemma 2.1. [proved]** `q₀` is a splitting tree, and Theorem B holds
below `q₀` with blocks replaced by groups: stage boundaries at group
boundaries, `H_K(q₀)` in place of `H_K(s)`, `h` uniform on
`∏_{G_m ⊆ [K, ℓ(n))} Z_m` (with `ℓ(n)` rounded up to a group boundary), and
departures that change the `Z_m`-value of one group per class.

*Proof.* Above any node of `q₀`, every block of every later group takes
every value, since `Z_m` has full projections and the groups are
independent. The proof of Theorem B uses only the product structure of
the free coordinates, and `q₀` is a product of the `Z_m`. ∎

**Corollary 2.2 (pinning is a case of averaging). [proved]** PR #85
Prop 2.2: take groups `{2m, 2m+1}` and `Z_m` = pairs with even sum. On
`q₀`, `π_r` is constant for even `r`, so `ρ^i(H_K(q₀), n) = 1` on the
even regions for the right `i`. More generally, any name in which
`f(y)(n)` depends on the past only through a state that a grouped product
makes constant has `ρ^i = 1` below that product.

### 2.3 Pointer names

**Example 2.3. [proved]** Let `n ∈ Y` iff the block `π_n(ζ)` holds an
odd value, where the pointer `π_n(ζ) ∈ [σ, a(n))` is read from a window
`[a(n), ℓ(n))` of late blocks. Let `μ_n(B)` be the probability, for a
uniform window, that the pointer lands in `B`. Then KL(T↾s, f, A₀) holds
for every positive `A₀`.

*Proof.* If for every `K` we have `Σ_{n∈A₀} μ_n([K, a(n)))/n = ∞`, then
(Avg_0) holds: when the pointer lands in `[K, a(n))` the pointed block is
part of the uniform tail `h`, independent of the window, and is even
with probability at least `1/3` (`|X_j| ≥ 4`), whatever `c` is. So
`ρ^0(H_K(s), n) ≥ μ_n([K, a(n)))/3`. Otherwise fix `K` with
`Σ_{n∈A₀} μ_n([K, a(n)))/n < ∞`, so `Σ_{n∈A₀} (1 − μ_n([σ, K)))/n < ∞`.
Extend `s` to a stem `t` that fixes every block in `[σ, K)` to an even
value. Below `T↾t`, for every `K′ ≥ K`, a pointer landing in `[σ, K)`
reads an even value, so `ρ^0(H_{K′}(t), n) ≥ μ_n([σ, K))`, and
`Σ_{n∈A₀} μ_n([σ,K))/n = ∞`. So (Avg_0) holds below `T↾t`. ∎

So a pointer into the past is not a killer: either it often points into
the free tail, or it mostly points into a fixed finite set that a stem
decides.

## 3. Pass 1c: additive names (pin and stage)

Theorem B fails for the parity-type names whose weights change from point
to point. Example: `n ∈ Y` iff `⊕_{j<ℓ(n)} φ_{n,j}(ζ_j) = 1`, with random
non-constant `φ_{n,j} : X_j → F_2`. On the one-departure set `Q_r`, the old
part is non-constant for every `n` whose `φ_{n,j}` are all non-constant (a
positive set), so `ρ^i = 0`. And no single grouped product pins every
`n`, because the weights differ. The fix is to sort points by *type*.

### 3.1 Types and compensation

For `n` and `σ ≤ K′ < ℓ(n)`, let `E_n^{K′}` be the equivalence relation on
`H_{K′}(s)`:

    c E_n^{K′} c′   iff   f(c⌢h)(n) = f(c′⌢h)(n) for every h ∈ ∏_{j∈[K′,ℓ(n))} X_j.

There are finitely many equivalence relations on the finite set
`H_{K′}(s)`, so every positive set has a positive subset on which
`E_n^{K′}` is constant (**pigeonhole on types**).

Fix a default `g ∈ [T↾s]`. For `σ ≤ K < K′` and an equivalence relation `E`
on `H_{K′}(s)`, a **compensating group structure for `E` on `[K, K′)`** is a
partition of `[K, K′)` into consecutive groups `G` with sets
`Z_G ⊆ ∏_{j∈G} X_j` such that each `Z_G` contains `g↾G` and has full
projection onto every block of `G`, and

    (c⌢z) E (c⌢g↾[K,K′))   for every c ∈ H_K(s) and every z ∈ ∏_G Z_G.

In words: inside the window, any change of a block can be undone by its
group, as far as `E` can see.

### 3.2 The theorem

**Theorem D (pin and stage). [proved]** Suppose there are a default `g`
and a positive `A₁ ⊆ A₀` with:

    (Comp)  for every K ≥ σ there is κ(K) such that for every K′ ≥ κ(K) and
            every n ∈ A₁ with ℓ(n) > K′, E_n^{K′} has a compensating group
            structure on [K, K′).

Then KL(T↾s, f, A₀) holds.

*Proof.* A recursion in `L` builds stage boundaries `K_0 = σ < K_1 < …`,
positive sets `A₁ ⊇ B_0 ⊇ B_1 ⊇ …`, and group structures on each stage
`[K_r, K_{r+1})`. Invariant: every `n ∈ B_r` has `ℓ(n) > K_r` and the same
relation `E_r := E_n^{K_r}`, and every `c ∈ Q_r` (the histories at `K_r`
of the tree built so far) satisfies `c E_r g↾K_r`. At `r = 0`, `Q_0` is a
single history and `B_0 ⊆ A₁` comes from pigeonhole.

Classes are runs of `(i′+1)²` consecutive stages, `δ_{i′} = (i′+1)^{−2}`.
At stage `r` (class `i′`):

1. Choose `K_{r+1} ≥ κ(K_r)` so large that the points `n ∈ B_r` with
   `ℓ(n) ∈ (K_r, K_{r+1}]` and `1/n ≤ δ_{i′}` weigh at least `2δ_{i′}`
   ((R2)). Split them by the value `f(g)(n)`. Keep the larger half and trim
   it to a set `A^{(r)}` of weight in `[δ_{i′}, 2δ_{i′}]`; record its value
   `i_r`.
2. Pigeonhole: a positive `B_{r+1} ⊆ B_r ∩ {ℓ > K_{r+1}}` on which
   `E_n^{K_{r+1}}` is one relation `E_{r+1}`.
3. By (Comp), `E_{r+1}` (the relation of any `n ∈ B_{r+1}`) has a
   compensating group structure `(G, Z_G)` on `[K_r, K_{r+1})`. Use it for
   stage `r`.

The tree is

    q = {y ∈ T↾s : y↾G ∈ Z_G for every group G, and for each class at most
                   one group of that class has y↾G ≠ g↾G}.

*Full projection.* Above any node, a block in a group of a later, unused
class takes any value (choose the element of `Z_G` with that value, keep
`g` on the other groups of the class).

*Invariant.* Let `c⌢z ∈ Q_{r+1}`, with `c ∈ Q_r` and `z ∈ ∏ Z_G` on stage
`r`. Compensation gives `c⌢z E_{r+1} c⌢g↾[K_r, K_{r+1})`. And
`c E_r g↾K_r` means `f(c⌢h)(n) = f(g↾K_r⌢h)(n)` for every tail `h` from
`K_r` and every `n ∈ B_r ⊇ B_{r+1}`; taking tails that begin with
`g↾[K_r, K_{r+1})` gives `c⌢g↾[K_r,K_{r+1}) E_{r+1} g↾K_{r+1}`.

*Protection.* Let `n ∈ A^{(r)}` and `y ∈ [q]` follow `g` on every group of
stage `r` that meets `[K_r, ℓ(n))`. Then `y↾K_r ∈ Q_r`, so `y↾K_r E_r g↾K_r`,
and `f(y)(n) = f(g)(n) = i_r`. A branch fails this only if its departure
for class `i′` is in stage `r`: at most one stage per class.

*Choice of `i`.* Some `i ∈ 2` has `Σ_{r : i_r = i} w(A^{(r)}) = ∞`. Let `A`
be the union of those `A^{(r)}`. For `i = 0` every point of `A` in a
protected position is outside `f(y)`, so `w(A ∩ f(y)) ≤ Σ_{i′} 2δ_{i′} < 4`
for every `y ∈ [q]`. For `i = 1` the same bound holds for `A ∖ f(y)`. ∎

**Theorem C (additive names). [proved]** Let `Γ` be a finite abelian
group, `F_n : Γ → 2`, and `φ_{n,j} : X_j → Γ`, and let

    f(y)(n) = F_n( Σ_{j<ℓ(n)} φ_{n,j}(ζ_j) ).

If for some positive `A₁ ⊆ A₀` every `φ_{n,j}` with `n ∈ A₁`, `σ ≤ j < ℓ(n)`
is onto `Γ` ("full support"), then KL(T↾s, f, A₀) holds.

*Proof.* (Comp) with `κ(K) = K + 2` and any `g`. Given `K′ ≥ K + 2` and
`n ∈ A₁` with `ℓ(n) > K′`, split `[K, K′)` into pairs (and one triple if
the length is odd) and let

    Z_G = {z ∈ ∏_{j∈G} X_j : Σ_{j∈G} φ_{n,j}(z_j) = Σ_{j∈G} φ_{n,j}(g_j)}.

Each block of `G` has full projection: given a value at one block, the
other block of the pair (onto `Γ`) can restore the sum. For
`z ∈ ∏ Z_G`, `c⌢z` and `c⌢g↾[K,K′)` have the same partial sum over blocks
`< K′`, so `f(c⌢z⌢h)(n) = f(c⌢g⌢h)(n)` for every tail `h`. That is
`c⌢z E_n^{K′} c⌢g↾[K, K′)`. ∎

The toy script `key-lemma-all-names/pair_compensation_check.py` checks the
pair construction exhaustively on small cases (6 blocks of 4 values, 200
random full-support types over `F_2`): full projection of each `Z_G`,
constancy of the old sum on `∏ Z_G`, and full projection of the
one-departure-per-class tree. All checks pass.

**Corollary 3.1. [proved]** The parity name (PR #85 Ex 2.1), the
random-weight parity names above, and any `F_2`-linear name with
non-constant weights on a positive set satisfy KL at every `T↾s`.

**Remark 3.2 (counting names). [sketch]** Names that depend on a count
`#{j < ℓ(n) : ζ_j ∈ S_{n,j}}` (majority, thresholds) are additive over
`ℤ`, not over a finite group. They should still satisfy (Comp): use
groups of three blocks, one whose default lies in `S` and one whose
default lies outside it, so that a `±1` change of the count can always
be undone. We did not write this out.

**Remark 3.3 (mixing pinning and averaging). [sketch]** In step 1 of the
proof of Theorem D one may keep, instead of points whose value is fixed
on all of `Q_r`, points whose value is fixed for a *random* default with
probability `ρ`, as in Theorem B. The proof then needs
`Σ ρ/n = ∞` for the pinned relation. This handles names that are additive
in part of the past and pseudo-random in the rest.

## 4. Pass 2: arbitrary conditions below `T`

PR #85 Theorem 1.2(a) needs KL(p, f, A₀) for **every** splitting `p ≤ T`,
not only for the product trees `T↾s`. Theorems A–D use the product
structure of `T↾s` in one place each: Theorem A changes blocks one at a
time, and Theorems B and D pick defaults block by block.

### 4.1 Changing coordinates

Let `∏_m Y_m` be a product of finite sets with `|Y_m| ≥ 4`. Call a subtree
of `∏ Y_m` **full** if above every node all but finitely many coordinates
have full projection. KL makes sense for `∏ Y_m` with full subtrees in
place of splitting trees, and Theorems A–D and their proofs hold
verbatim there (they never used that the factors are blocks of `ω`).

**Definition.** A splitting `p ≤ T` is **product-like** if there are a
product `∏_m Y_m` and a homeomorphism `Φ : ∏_m Y_m → [p]` such that for
every full subtree `r`, `Φ[[r]]` is the set of branches of a splitting
tree.

**Lemma 4.1 (all names absorb the change of coordinates). [proved]** If
`p` is product-like via `Φ` and KL holds for every continuous name on
`∏ Y_m` (at the full tree), then KL(p, f, A₀) holds for every `f` and
`A₀`.

*Proof.* `f∘Φ` is a continuous name on `∏ Y_m`. KL gives a full `r`, a
positive `A ⊆ A₀` and `i`. Let `q` be the splitting tree with
`[q] = Φ[[r]] ⊆ [p]`; for `y = Φ(x) ∈ [q]`, `f(y) = (f∘Φ)(x)`. ∎

Note what this does *not* give: the kinds of name in Theorems A–D are not
preserved by `Φ`. A local name on `[p]` can become global on `∏ Y_m`. So
Lemma 4.1 reduces "all `p`" to "all names on all products", which is the
full problem, not to the special cases already proved.

**Lemma P (product-like conditions are dense). [sketch]** Every splitting
`p ≤ T` contains a product-like `q ≤ p`.

*Sketch.* For a node `t` of `p` let `thr(t)` be the least `j₀` such that
every block `j ≥ j₀` has full projection in `[p↾t]`. Build levels
`L_0 < L_1 < …` and, for each node `t` of the new tree at level `L_m`, a
set `Z(t)` of extensions of `t` in `p` to level `L_{m+1}`, all of the same
size `N_m` (`p` is perfect, so for `L_{m+1}` large every `t` has at least
`N_m` extensions). Each `Z(t)` must meet two kinds of obligation:

- *coverage*: for every block `j ∈ [Λ_m, L_{m+1})`, where
  `Λ_m = max_t thr(t)` over the nodes `t` at level `L_m`, and every value
  `v ∈ X_j`, some `z ∈ Z(t)` has `z_j = v`;
- *inherited*: for every block `j ∈ [L_{m+1}, Λ_{m+1})` (blocks that are
  full above `t` but not yet decided at level `L_{m+1}`), and every `v`,
  some `z ∈ Z(t)` has a branch of `p` through it with `ζ_j = v`. The next
  step must then keep such a branch inside `Z(z)`, which is one more
  coverage obligation for `Z(z)`.

Choose `L_{m+1} > Λ_m` and `N_m` larger than the number of obligations.
Identify each `Z(t)` with `Y_m = {0, …, N_m − 1}` and let `Φ` follow the
choices. A full `r ⊆ ∏ Y_m` is full in all but finitely many coordinates
above each node. Each block `j` is covered by at most two consecutive
coordinates (`m` and `m+1`), so all but finitely many blocks have full
projection in `Φ[[r]]`, above each node, and `Φ[[r]]` is a splitting tree.

*Missing step.* The inherited obligations must be carried through every
later `Z`, and we have not checked that the bookkeeping closes when a
block is only partly decided at level `L_{m+1}` (some values excluded,
not all). The lag example below shows the obligations are real. ∎

**Example 4.2 (lags). [proved]** Let
`p = {y ∈ T : ζ_{2j} ≡ ζ_j (mod 2) for every odd j}` (reading `∗` as even).
Above a node `t` at level `L`, each block `2j` with `j` odd and
`j < L ≤ 2j` has its parity fixed by `t`, so it is not full. Every block
`≥ 2L`, every odd block `≥ L`, and every block `2j` with `j` even is full
(the constraint only links a free odd block to one later block, and
blocks have at least two values of each parity). So `p` is splitting, but
`thr(t) ≈ 2|t|` for every `t`: no level `L` has all thresholds `≤ L`, and
the naive "group the blocks above each level" construction leaves a gap
`[L, 2L)` at every level. The inherited obligations in Lemma P are what
fill it.

### 4.2 Averaging directly below any condition

**Proposition 4.3. [sketch]** Theorem B holds below any product-like `p`,
with node-dependent defaults: at each stage boundary each node `c ∈ Q_r`
gets its own default extension `D_c`, chosen at random among its
extensions in `p`. The criterion becomes

    Σ_{n ∈ A₀} P[ f(c⌢D_c)(n) = i for every c ∈ Q ] / n = ∞,

and since the `D_c` are independent, the probability is
`∏_{c∈Q} P[f(c⌢D_c)(n) = i]`. For the history name this product is about
`2^{−|Q|}` for most `n` once each node has many extensions, which is PR
#92's bound. *Missing step:* the same one-departure staged tree has to be
built inside `p`, which uses the fusion of Lemma P. So Proposition 4.3 is
not independent of Lemma P.

**Summary of Pass 2.** The gap between `T↾s` and arbitrary `p` is one
fusion lemma (Lemma P). With it, KL densely below `T` is equivalent to KL
for all names on all products `∏ Y_m`, and the history name of PR #92
satisfies KL below every product-like `p` (Prop 4.3).

## 5. Pass 3: checks, and the remaining gap

### 5.1 Consistency checks

- **PR #85 Prop 2.5** says that protecting *all* histories of a tree
  leaves a summable set for the history name. Theorems B and D protect
  only the histories that have not departed in the current stage
  (`Q_r × {g}`), so there is no conflict. **[proved]**
- **PR #92 Theorem 3.4 ((∗))** must hold for every winning defence. The
  trees of Theorems A, B and D have every branch of cost `≤ 6`, and the
  old sets they produce carry weight `≤ 2δ_{i′}` per stage. For the
  history name this matches PR #92 §5.1. For local and additive names
  (∗) is not a constraint, because the proof of (∗) used the (Low)
  property, which only pseudo-random names have. **[proved]**
- **PR #85 Ex 2.1.** One-departure trees fail for parity. In Theorem D
  the one-departure structure is kept, but a departure is a change of a
  whole group inside `Z_G`, and `Z_G` undoes the parity change. Theorem D
  reproduces Prop 2.2. **[proved]**
- **Default choice (PR #92 Remark 4.4).** In Theorems A, C and D the
  default `g` is fixed before the old set is thinned, and a spoiling `A₀`
  does no harm: Theorem A thins by influence, Theorem D sorts by type.
  Only Theorem B needs random defaults, because only there does the
  protection depend on how `g` meets the name. **[proved]**

### 5.2 What a killer must look like

**Proposition 5.1 (shape of a kill at `T↾s`). [proved]** If
KL(T↾s, f, A₀) fails, then for every stem `t ⊇ s` and every positive
`A₁ ⊆ A₀`:

1. `f` is **global** on `A₁` below `T↾t`: some block `j ≥ σ(t)` has
   `w(A₁ ∩ Infl^t_j) = ∞` (else Corollary A′);
2. for each `i ∈ 2` and every grouped product `q₀` below `T↾t`, (Avg_i)
   fails for `A₁` below `q₀` at some `K` (else Theorem B and Lemma 2.1):
   the chance that a random default protects a point from all histories
   of `q₀` at `K` has convergent harmonic sum;
3. for every default `g`, (Comp) fails for `A₁`: there is `K` such that
   for arbitrarily large `K′`, some `n ∈ A₁` has a relation `E_n^{K′}`
   with no compensating group structure on `[K, K′)` (else Theorem D).

*Proof.* Each item is the contrapositive of the cited theorem, applied to
`(T↾t, f, A₁)`, since KL there implies KL(T↾s, f, A₀). ∎

Call a relation `E` on `H_{K′}(s)` **stage-rigid** on `[K, K′)` if it has no
compensating group structure there. Item 3 says that a killer's types
are stage-rigid on arbitrarily long windows. Item 2 says that they are
also *structured*: the protection chances vanish. Item 1 says that they
are long-range.

**What we tried for the gap. [proved, each]**

- *History names* (rigid, long-range) are not structured: item 2 fails
  (Cor B1).
- *Additive names* (structured, long-range) are not rigid: item 3 fails
  (Theorem C).
- *Pointer names* (structured, rigid) are not long-range in the needed
  way: Example 2.3.
- *Names through the set of `∗` blocks.* If `f(y)(n)` depends on the past
  only through `D(c) = {j : c_j = ∗}`, then either it is pseudo-random in
  `D(c)` (item 2 fails) or additive in the indicators of `∗` (item 3 fails,
  Theorem C with `φ_{n,j} = 1[ζ_j = ∗]`, onto `F_2`).

We found no name with all three properties, and no argument that they
are incompatible. The natural conjecture:

**Conjecture 5.2 (structure versus randomness for KL).** For every
continuous `f` and positive `A₀` there are a stem `t ⊇ s` and a positive
`A₁ ⊆ A₀` such that one of Theorem A, Theorem B (on a grouped product),
Theorem D, or the mixture of Remark 3.3 applies to `(T↾t, f, A₁)`.

With Lemma P, Conjecture 5.2 for all products `∏ Y_m` gives KL densely
below `T`, and so (PR #85 Theorem 1.2(a)) a `Δ¹₂` ultrafilter in `L[x]`
with `x` splitting `L`: the counterexample to local Conjecture 11.

### 5.3 Next attack (for a new thread)

The cleanest test of Conjecture 5.2 is a name built to be stage-rigid
**and** structured at once, for example a name in which each point reads
a *nonlinear* function (say a majority of `ANDs` of pairs of earlier
blocks) of the whole past, with weights that change from point to
point. Compute its protection chances (item 2) and test whether its types
admit compensating groups of bounded size (item 3). If both fail, try
the finite-path game of PR #85 Lemma 2.3 against it. Separately, finish
the bookkeeping in Lemma P.

## 6. Status

| item | status |
|---|---|
| (R1), (R2): decided points, stage sums | proved |
| **Theorem A**: local names (finite influence after thinning) satisfy KL at `T↾s`; Cor A′ with stems | **proved** |
| **Theorem B**: averaging criterion (Avg_i) ⇒ KL, for every name | **proved** |
| Cor B1: PR #92 Thm 4.1 is a case of Thm B | proved |
| Lemma 2.1 / Cor 2.2: grouped products; pinning (PR #85 Prop 2.2) is a case of Thm B | proved |
| Example 2.3: pointer names satisfy KL | proved |
| **Theorem D**: pin and stage (types + compensating groups) ⇒ KL | **proved** (+ toy script for Thm C's groups) |
| **Theorem C**: additive names over a finite abelian group with full support satisfy KL | **proved** |
| Remark 3.2: counting (majority, threshold) names | sketch |
| Remark 3.3: mixing pinning and averaging | sketch |
| Lemma 4.1: KL for all names on all products ⇒ KL at product-like `p` | proved |
| **Lemma P**: product-like conditions are dense below `T` | **sketch** (bookkeeping of inherited obligations) |
| Example 4.2: lags are real | proved |
| Prop 4.3: Thm B below product-like `p` with node defaults | sketch (needs Lemma P's fusion) |
| Prop 5.1: shape of a kill (global, structured, stage-rigid) | proved |
| **Conjecture 5.2**: every name falls under A, B, D or their mixture | **open** |
| KL densely below `T` / survival modulo `I` after `SP` / local Conj 11 counterexample | **open** (follows from Conj 5.2 + Lemma P) |

## Sources

- PR #85, `SUMMABLE-TWIST-AFTER-SPLITTING.md`: Lemma 1.1, Theorem 1.2,
  Prop 1.4, Cor 1.5, Ex 2.1, Prop 2.2, Lemma 2.3, Lemma 2.4, Prop 2.5.
- PR #92, `HISTORY-NAME-KEY-LEMMA.md` (branch
  `claude/project-thread-kv2fx7`, unmerged when this was written): §4.1
  staged tree, Lemma 4.2, (Gen) and Lemma 4.3, Theorem 4.1, Remark 4.4,
  Theorem 3.4, §§5.4–5.5.
- No outside sources were used. The pigeonhole-on-types and
  compensation steps are elementary; we did not search the creature
  forcing literature (Rosłanowski–Shelah, "halving" and "bigness") for
  a matching statement, and that search is worth doing before refereeing.
