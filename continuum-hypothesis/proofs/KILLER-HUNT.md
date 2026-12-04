# Hunting for a name that kills splitting: the steering defence

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-12-01. Follow-up to `RIGID-GLOBAL-NAMES.md` (PR #105, §3.4
"Next attack" (ii)), `KEY-LEMMA-ALL-NAMES.md` (PR #99) and
`SUMMABLE-TWIST-AFTER-SPLITTING.md` (PR #85). Checklist:
`KILLER-HUNT-CHECKLIST.md` (frozen, three passes). Script:
`killer-hunt/steering_check.py`. Codex row: J33. Referee brief:
`reviews/KILLER-HUNT-REFEREE-BRIEF.md`.

## Plain-language summary

*Codex review J33 applied 2026-12-01* (report
`reviews/reports/J33-killer-hunt.md`, 7 HOLDS, 2 FIX, 1 NOT CHECKED, 0 FAILS). The direct
proof of Theorem 1 was faulty: the greedy choice of levels in its case (a)
can collect only finite weight. Theorem 1 is now derived from Theorem 2
(and Theorem 3), whose proofs never used it. The claim in §3.3 that the
steering set sits below the threshold of PR #85's estimate (∗) is
withdrawn, since (∗) itself is unproved. Theorems J, 2, 3 and Corollary 4
are unaffected.

*Notation corrected 2026-12-01:* where this note first wrote `𝔰`, the
cardinal meant is the reaping number `𝔯`. A real that splits every ground
set shows the ground reals are not a reaping family, so it pushes `𝔯` up,
not `𝔰`. Changed in this summary and at the four places below
(§§ summary, Theorem 3's "what it does not give", the status table). The
phrase "the `𝔲 < 𝔰` model" names a standard model and is unchanged.

The splitting question asks whether a nameable (`Δ¹₂`) ultrafilter forces
the reaping number `𝔯` down to `ℵ₁`, as it forces the left half of Cichoń's
diagram down (PRs #66, #67, #70). PR #85 turned the local version into a
game. An attacker picks a **name**, a rule that turns the generic real of
Shelah's splitting forcing into a new set. A defender must then find a
smaller condition (a splitting tree) and a large old set on which the new
set is decided, up to a small error. This is the **key lemma** (KL). If
some name beats every defender, the old ultrafilters die and the answer
leans to "yes, `𝔯 = ℵ₁`". If every name loses everywhere, there is a
nameable ultrafilter next to a real that splits `L`, and local Conjecture
11 fails.

This thread was asked to build the hardest name suggested so far: a
parity of ANDs in which each AND reads a history-random function of the
past. It should have unbounded memory, histories that disagree about the
future (so PR #99's averaging fails) and changes that cannot be repaired
inside a stage (so PR #105's staged repair fails).

**It loses, and so does every other name.**

1. **The suggested name loses, for every choice of the functions.** It
   sends all points of one level to the same bit. Every such "one bit per
   level" name loses (Theorem 1), by a new defence called **steering**
   (Theorem J). In steering, the defender does not keep a fixed default and
   repair departures from it. Instead, at the start of each stage, it sends
   every node of the tree, by its own path, to a place where a common bit
   is right. Memory, disagreement and rigidity play no role.
2. **Every name loses at a product condition** (Theorem 2). Sort the
   points by what they would do if the real just followed a fixed default
   from level `k` on. There are finitely many kinds, so one kind carries
   infinite weight. That kind behaves like a one-bit name, and one
   level of steering handles it directly.
3. **Every name loses below every condition** (Theorem 3). Make the
   default depend on the node (the leftmost branch through it), and let a
   departure use two consecutive stages. PR #99's coordinate-change lemma
   (Lemma P) is no longer needed.
4. **Consequence** (Corollary 4). With PR #85 Theorem 1.2(a): in `L`, there
   is a `Δ¹₂` ultrafilter `U₀` such that after adding a splitting-forcing
   real `x` below `T`, the filter `F_I(U₀)` is a `Δ¹₂` ultrafilter of
   `L[x]` while `x` splits `L`. So **local Conjecture 11 fails**, and the
   splitting test of PR #76 has a negative answer. This is a
   counterexample to the **local** form of Conjecture 11 only (the
   ultrafilter is built from the specific `U₀` and the fixed
   lightface data of PR #85 §1.2). It says nothing against the
   **boldface** form, which is trivially true in `L[x_G]` (PR #85
   Remark 1.3).

**Verdict.** No killer exists. The answer to the brief is the second
option: we learn why. The three properties (memory, disagreement,
rigidity) can coexist, but none of them stops steering. Everything is
**[paper]**. The uniform-key-lemma thread checked the argument
independently and found no hole (relayed 2026-12-01). It is writing its
own version as §4 of `UNIFORM-KEY-LEMMA.md`. Codex checked it (J33,
2026-12-01): Theorems J, 2, 3 and Corollary 4 hold; Theorem 1's direct
proof failed and is replaced (§1.3).

**What it means for the CH-like picture.** The CH-like effect of a
nameable ultrafilter (left half of Cichoń at `ℵ₁`, proved) **stops short of
splitting**, at least in this local form. A nameable ultrafilter does not
prevent a real from splitting `L`. This settles the local splitting test
that PRs #76, #77, #85, #92, #99 and #105 worked towards. It does not by
itself show `𝔯 > ℵ₁` together with a `Δ¹₂` ultrafilter; that needs an
iteration, which is not done here.

Tags: **proved** (self-checked; this note's main argument was also checked
by one other thread), **sketch**, **source**, **open**.

## 0. Set-up

As in PR #99 §0 and PR #85 §1. Blocks `I_j`, `X_j = I_j ∪ {∗}`. Below `T`
the generic real is `ζ ∈ ∏_j X_j`. A subtree `q ⊆ T` is **splitting** iff
above every node `u` there is `thr_q(u)` such that for every
`j ≥ thr_q(u)` the projection of `[q↾u]` onto block `j` contains `I_j`
(PR #85 Lemma 1.1). `F_k(q)` is the set of nodes of `q` that fix the
blocks `< k`; it is finite. `w(B) = Σ_{n∈B} 1/n`,
`I = {B : w(B) < ∞}`, and "positive" means `∉ I`.

For a splitting `p ≤ T`, a continuous `f : [p] → 2^ω` coded in `L` and a
point `n`, `ℓ(n) = ℓ_p(n)` is the least `k` such that `f(y)(n)` depends only
on `y↾k` for `y ∈ [p]` (finite, by compactness).

**KL(p, f, A₀)** (PR #85 §1.2): there are a splitting `q ≤ p`, a positive
`A ⊆ A₀` and `i ∈ 2` with `A ∩ f(y) ∈ I` (if `i = 0`) or `A ∖ f(y) ∈ I` (if
`i = 1`) for every `y ∈ [q]`. KL(p′, f, A₀) for some `p′ ≤ p` implies
KL(p, f, A₀).

**(R1) relative to `p`. [proved]** If `A₀ ∩ {ℓ ≤ K}` is positive for some
`K`, then KL(p, f, A₀) holds. *Proof.* `f(y) ∩ {ℓ ≤ K}` depends only on
`y↾K ∈ F_K(p)`, a finite set. Split `A₀ ∩ {ℓ ≤ K}` into the pieces
`{n : f(y)(n) = i for every y ∈ [p↾u]}` for `u ∈ F_K(p)`, `i ∈ 2`. For each
`u`, the two pieces with that `u` cover `A₀ ∩ {ℓ ≤ K}`, so one is positive.
Take `q = p↾u` for any `u ∈ F_K(p)`, and `A` = the positive piece. ∎

So from now on `w(A₀ ∩ {ℓ ≤ K}) < ∞` for every `K`. In particular
`A₀ ∩ {ℓ > K}` is positive for every `K`.

**Classes.** As in PR #99: class `c ≥ 0` has weight bound
`δ_c = (c+1)^{−2}`, and consists of finitely many consecutive steps of the
recursions below, enough that the protected weight in the class is at
least 1.

## 1. Pass 1: the suggested name, and every one-bit name

### 1.1 The suggested name

**Definition.** Fix `β_j : X_j → F_2` with a null value `0_j`,
`β_j(0_j) = 0`, and *arbitrary* functions `φ_j : ∏_{i<j} X_i → F_2`. Put

    Q_k(ζ) = Σ_{j<k} β_j(ζ_j) · φ_j(ζ↾j)   (mod 2),      Y = ⋃ { R_k : Q_k(ζ↾k) = 1 },

with disjoint finite `R_k`, `w(R_k) ∈ [1/4, 1]` and `ℓ(n) = k` on `R_k`.
For `φ_j` history-random (the `<_L`-least function passing a randomness
test, say) this is PR #105 §3.4 (ii): "a parity whose terms are ANDs of a
block with a history-random function of the past". The chain and the
quadratic names of PR #105 are the cases `φ_j = α(ζ_{j−1})` and
`φ_j = Σ_{i∈N(j)} α(ζ_i)`.

It has unbounded memory (`φ_j` reads all of `ζ↾j`), and an adversarial
choice of `φ_j` can make in-stage repair fail at chosen places. We do not
need either fact: the name loses whatever `φ` is (Cor 1.3).

### 1.2 Steering

**Theorem J (steering). [proved]** Let `p ≤ T` be splitting and `A₀`
positive. Suppose `i ∈ 2` is such that for every `K` there are `K′ > K`, a
finite `G ⊆ A₀` with `ℓ(n) ∈ (K, K′]` for `n ∈ G` and `w(G) ≥ ε_K`, and a map
`E : F_K(p) → F_{K′}(p)` with `E(w) ⊇ w` and

    (Steer)   f(y)(n) = i   for every n ∈ G, every w ∈ F_K(p) and every y ∈ [p↾E(w)],

where `ε_K` may be taken as large as any prescribed `δ > 0` (with `G`
trimmed to weight `≤ 2δ`). Then KL(p, f, A₀) holds with this `i`, with every
branch of cost at most `Σ_c 4δ_c < 8`.

The point is that `E(w)` **depends on the node** `w`: each node is steered
to its own extension, and only the protected set `G` is shared.

*Proof.* *Recursion (in `L`).* Put `k_0 = |stem of p|`. Given `k_t` and the
class `c` of step `t`, let `θ_t = max{thr_p(w) : w ∈ F_{k_t}(p)}`. Apply the
hypothesis with `K = max(k_t, θ_t)` and `δ = δ_c` to get `K′`, `G` and `E`,
and put `k_{t+1} = K′`, `G_t = G` (trimmed to weight in `[δ_c, 2δ_c]`,
possible since its points have `1/n ≤ δ_c` once `K` is large, by (R1)).
Define `E_t : F_{k_t}(p) → F_{k_{t+1}}(p)` by `E_t(w) = E(w′)`, where `w′` is
the `<_L`-least extension of `w` in `F_K(p)`. Steps run in classes; class
`c` ends once its `G_t` have total weight `≥ 1`.

*The tree.* Let `[q]` be the set of `y ∈ [p]` such that, for every class
`c`, the steps `t` of class `c` with `y↾k_{t+1} ≠ E_t(y↾k_t)` (the **free
steps** of `y`) are at most two. This is a closed condition, so `q` (the
nodes of these branches) is a subtree of `p`.

*Protection.* If step `t` is not free for `y`, then
`y↾k_{t+1} = E_t(y↾k_t) = E(w′)` for some `w′ ∈ F_K(p)`, and `ℓ(n) ≤ k_{t+1}` for
`n ∈ G_t`, so (Steer) gives `f(y)(n) = i`. This holds for **every** node
`y↾k_t`, including nodes reached through earlier free steps.

*Cost.* A branch has at most two free steps per class, each costing at
most `w(G_t) ≤ 2δ_c`. With `A = ⋃_t G_t` (positive, since each class adds
weight at least 1), `w(A ∩ f(y))` (if `i = 0`) or `w(A ∖ f(y))` (if `i = 1`)
is at most `Σ_c 4δ_c < 8`.

*`q` is splitting.* Let `u ∈ q`, and let `c₀` be the class of the step
containing `|u|`. Let `j` lie in step `t + 1`, where steps `t` and `t+1`
belong to classes `> c₀`. Fix `v ∈ I_j`. Extend `u` along some branch of `q`
to level `k_t`, following canonical paths `E_s` after the step of `|u|`;
call the node `z ∈ F_{k_t}(p)`. Since `j ≥ k_{t+1} ≥ θ_t ≥ thr_p(z)`, some
`y′ ∈ [p↾z]` has `ζ_j(y′) = v`. Follow `y′` up to level `k_{t+2}`, so steps
`t` and `t+1` are free, and then follow canonical paths. The steps `t`,
`t+1` lie in classes `> c₀`, which `u`'s branch has not used, and they
are at most two free steps per class. So the branch is in `[q]`, passes
through `u` and has `v` at `j`. Hence `thr_q(u) ≤ k_{t+1}` for the first
such `t`. ∎

**Remark J.1 (what is new).** Every earlier defence fits Theorem J. PR #99
Theorem A: `E(w) = w⌢g`, protected set = points no early block influences.
Theorem B (averaging): `E(w) = w⌢h` for one good random tail `h`. Theorem D,
PR #105 Theorem 2.6 (staged repair) and Theorem 3.2 (group names): `E(w)` =
a repair pattern that returns `w` to the default's state, then the default.
PR #105 Props 2.2 and 2.4 (zero-cost trees) are the case where no free step
is ever needed. What the earlier defences lacked is the freedom to send
each node **wherever** a common bit is right. A repair returns to one
state; steering only needs one output bit, at one level, per point.

### 1.3 One-bit names

Call `f` a **one-bit name** on `A₀` if `A₀ = ⋃_k (A₀ ∩ R_k)`, where on each
`R_k` every point has `ℓ = k` and the same value: `f(y)(n) = Q_k(y↾k)` for
`n ∈ R_k`. Put `a_k = w(A₀ ∩ R_k)`, so `Σ_k a_k = ∞`.

**Theorem 1 (one-bit names lose). [proved, via Theorem 2]** If `f` is a
one-bit name on `A₀`, then KL(T↾s, f, A₀) holds for every `s`. In fact
KL(p, f, A₀) holds for every splitting `p ≤ T`.

*Proof.* A one-bit name is a continuous name, so the first statement is
the special case of Theorem 2 (§2) and the second the special case of
Theorem 3 (§3.1). This is not circular: the proofs of Theorems 2 and 3
apply Theorem J with one steering level per step and never use Theorem 1
or the greedy chaining below (Codex J33 items 4–6). ∎

*Withdrawn direct proof (kept for the record; case (a) is faulty).*
Codex J33 item 4: in case (a) the forbidden set changes from one chosen
level to the next, so the greedy sequence need not accumulate weight `δ`.
A countertest has `Q_k(e) = 0` exactly when the first `⌊k/2⌋` symbols of
`e` are not all zero and the last is zero; then from the all-zero node at
depth `l` bit 0 is unreachable at every `k` with `⌊k/2⌋ ≤ l`, forcing
`k_{l+1} ≥ 2l + 2`, and with `a_k ∈ [1/(2k), 1/k]` the chosen levels carry
total weight at most `1/K` although `Σ a_k = ∞`. Case (b) below is sound.

For a node `w` let `B_i(w)` be the set of levels `k > |w|` such that
`Q_k(e) = 1 − i` for every extension `e` of `w` at level `k` ("`i` is
unreachable from `w` at `k`"). Note `B_i(w) ⊆ B_i(w′)` for `w′ ⊇ w`.

*Case (b): some `w₀ ⊇ s` has `Σ_{k∈B_0(w₀)} a_k = ∞`.* Then every branch
through `w₀` has `Q_k = 1` for all `k ∈ B_0(w₀)`. With `q = T↾w₀`,
`A = A₀ ∩ ⋃_{k∈B_0(w₀)} R_k` and `i = 1`, every branch has `A ∖ f(y) = ∅`.

*Case (a): otherwise.* For every `w`, `Σ_{k∈B_0(w)} a_k < ∞`. We check the
hypothesis of Theorem J with `i = 0` and `p = T↾s`. Given `K` and `δ`, choose
levels `K < k_1 < k_2 < … < k_m` one at a time, with `k_{l+1}` outside the
finite-weight set `⋃ {B_0(w) : w ∈ F_{k_l}(T↾s)}` (put `k_0 = K`), until
`Σ_l a_{k_l} ≥ δ`. This is possible since `Σ_k a_k = ∞`. Then every
`w ∈ F_K` has an extension `e_1` at level `k_1` with `Q_{k_1}(e_1) = 0`, then
`e_2 ⊇ e_1` at level `k_2` with `Q_{k_2}(e_2) = 0`, and so on. Put `E(w) = e_m`
and `G = A₀ ∩ ⋃_l R_{k_l}` (trimmed). (Steer) would hold, but the claim
that the loop reaches `Σ_l a_{k_l} ≥ δ` does not follow (see above). ∎

**Corollary 1.2. [proved]** The chain name, the quadratic names over any
graph (with or without null values), and the parity, counter and
deadline names of PR #85 and PR #105 satisfy KL at every `T↾s`. None of
Prop 2.4's condition (∗), uniform (∗) or full support is needed.

**Corollary 1.3 (the brief's name). [proved]** The parity of ANDs in §1.1
satisfies KL at every `T↾s`, for every choice of `β_j` and `φ_j`:
history-random, adversarial, or anything else. So does its version with a
point-dependent output flip `o_n ⊕ Q_k` (apply Theorem 1 to each of the two
classes `o_n = 0`, `o_n = 1`; one is positive). Both corollaries also follow
from Theorem 2 directly, since every name there is continuous.

**Remark 1.4 (the three properties).** *[heuristic; after J33 the
proof goes through Theorem 2, whose default-type argument is what
actually carries this intuition.]* The brief asked for unbounded
memory, disagreement (Theorem B fails) and no in-stage repair (PR #105
Theorem 2.6 fails). For one-bit names Theorem 1 makes all three
irrelevant: the defender never looks at the state, only at which bit each
node can still reach. Memory does not help the attacker, since from each
node the defender only asks "can this node reach bit 0 at level `k`?"
Disagreement does not help either, since nodes are steered separately
rather than averaged over a common tail. Rigidity is not a problem
because a free step may be repaired at the next steering level, however
far away, and that level is chosen after the nodes are known. The attacker's only hope in a one-bit name is
that some node can never reach a bit, and then that node decides the
name (case (b)).

## 2. Pass 2: every name at a product condition

The step from one-bit names to all names: group the points by their
**default-future type**.

Fix a default `g ∈ [T↾s]`. For `c ∈ F_k(T↾s)` and `n` with `ℓ(n) > k` let

    τ_k(n)(c) = f(c ⌢ g↾[k, ℓ(n)))(n),    so τ_k(n) : F_k(T↾s) → 2.

There are at most `2^{|F_k|}` types at level `k`, and `A₀ ∩ {ℓ > k}` is
positive (R1), so some type `t_k` has a positive class
`B(k) = {n ∈ A₀ : ℓ(n) > k, τ_k(n) = t_k}`. Fix such `t_k` (the `<_L`-least)
for every `k`, before anything else.

**Theorem 2 (every name loses at a product). [proved]** For every `s`,
every continuous `f` and every positive `A₀`, KL(T↾s, f, A₀) holds.

*Proof.* The sequence `(t_k)` is a one-bit name in the following sense:
if `c ∈ F_k` and `y` follows `g` from level `k` to `ℓ(n)`, then
`f(y)(n) = t_k(c)` for every `n ∈ B(k)`. The case split is on `(t_k)` alone.

*Case (a): for every `K` there is `k > K` such that every `w ∈ F_K` has an
extension `e ∈ F_k` with `t_k(e) = 0`.* Theorem J with `i = 0`: given `K` and
`δ`, take such a `k`, let `G ⊆ B(k)` be finite with weight in `[δ, 2δ]` and
`K′ = max_{n∈G} ℓ(n)`, and put `E(w) = e(w)⌢g↾[k, K′)`. Every branch through
`E(w)` agrees with `e(w)⌢g` up to `K′ ≥ ℓ(n)`, so `f(y)(n) = t_k(e(w)) = 0`.

*Case (b): otherwise.* Some `K` has, for every `k > K`, a node
`w ∈ F_K` with `t_k ≡ 1` on all extensions of `w` at level `k`. `F_K` is
finite, so one node `w₀` serves infinitely many `k`. Theorem J below
`T↾w₀` with `i = 1`: given `K ≥ |w₀|` and `δ`, take such a `k > K`, `G ⊆ B(k)` as
before and `E(w) = (any extension of w at level k)⌢g↾[k, K′)`. Then
`f(y)(n) = t_k(·) = 1` for all `n ∈ G`. So KL(T↾w₀, f, A₀), hence
KL(T↾s, f, A₀). ∎

The case split is an exact negation, and `(t_k)` is fixed before any
recursion, so the split does not depend on the steps. One level of
steering suffices here, because `B(k)` supplies points of any weight with
the same type, while for a bare one-bit name the weight at a level is
fixed. (This is why the greedy chaining in the withdrawn direct proof of
Theorem 1 was needed there, and why it is not needed here.)

**Corollary 2.1. [proved]** PR #99 Conjecture 5.2 (in its corrected form,
PR #105 Conjecture 3.5) holds at product conditions in the following
strong form: every `(T↾s, f, A₀)` admits a steering tree (Theorem J). The
history name of PR #85/#92 is no exception: its type classes are the
points that a random tail treats alike, and steering finds, for each
node separately, an extension that keeps such a class out of `Y`.
PR #105 Prop 3.3(b) (finite-state names) is a special case, so its
corridor bookkeeping is no longer needed.

## 3. Pass 3: every splitting condition, the consequence, and checks

### 3.1 Arbitrary conditions

**Theorem 3. [proved]** For every splitting `p ≤ T`, every continuous `f`
on `[p]` in `L` and every positive `A₀`, KL(p, f, A₀) holds.

*Proof.* As Theorem 2, with two changes.

1. *Node-dependent default.* For `c ∈ p` let `d(c)` be the leftmost branch
   of `p` through `c` (definable in `L`). Put
   `τ_k(n)(c) = f(d(c))(n)` for `c ∈ F_k(p)`, `ℓ(n) > k`. Pigeonhole on the
   finite `F_k(p)` gives `t_k` and positive classes `B(k)` (R1 relative to `p`).
   If `n ∈ B(k)` and `y ∈ [p]` agrees with `d(c)` up to `ℓ(n)`, then
   `f(y)(n) = t_k(c)`.
2. *Steering inside `p`.* In case (a) put `E(w) = d(e(w))↾K′`, with
   `e(w) ∈ F_k(p)` extending `w` and `t_k(e(w)) = 0`. In case (b) pass to
   `p↾w₀`; for `c ⊇ w₀`, `d(c)` is a branch of `p↾w₀`, so nothing changes.
   Theorem J (whose proof already handles `p`'s node-dependent
   thresholds by allowing two free steps per class) finishes. ∎

PR #99 Lemma 4.1 reduced arbitrary `p` to products by a change of
coordinates (Lemma P, sketch). Theorem 3 does not need it: the only uses
of the product structure in Theorem 2 were "follow `g`" and "every block
is free", and `d(c)` and the thresholds `θ_t` replace them.

### 3.2 The consequence

**Corollary 4 (local Conjecture 11 fails). [proved, given PR #85 Thm 1.2(a)
and PR #76 Thm 7]** Assume `V = L`. There is an ultrafilter `U₀` of `L`,
`Δ¹₂` in `L`, with `U₀ ∩ I = ∅`, such that for every splitting-forcing
generic `G ∋ T` the filter `F_I(U₀) = {X : ∃A ∈ U₀ (A ∖ X ∈ I)}` is a `Δ¹₂`
ultrafilter in `L[G]`, while the generic real `x_G` splits `L`.

*Proof.* Theorem 3 is the hypothesis of PR #85 Theorem 1.2(a). ∎

So in `L[x_G]` there is a `Δ¹₂` ultrafilter, and no ultrafilter of `L`
generates one (PR #76 Prop 5). This is a negative answer to the splitting
test of PR #76 and refutes **local** Conjecture 11 at `a = 0` (PR #85
Remark 1.3: the boldface form is trivial in `L[x_G]`).

**What it does not give. [open]** `𝔯 > ℵ₁` together with a `Δ¹₂`
ultrafilter needs `ℵ₂` splitting reals, so a countable-support iteration
of splitting forcing over `L` that keeps some `F_I`-type ultrafilter alive
at every stage. Theorem 3 is the one-step lemma such an iteration would
need. Preservation at limit stages is not addressed here. This is also the
route to Schilhan's Question 7.1 (PR #70).
*[Correction 2026-12-01: Question 7.1 was already answered in print by
Schilhan, J. Symb. Logic 87 (2022) Thm 1.3, by exactly such an iteration
(his ultrafilter is built along it, not as `F_I(U₀)`). His 2020 slides
also state the one-real case, so Cor 4's consistency statement is in
print; its mechanism is ours. See [NAMEABLE-ULTRAFILTERS-SYNTHESIS.md](NAMEABLE-ULTRAFILTERS-SYNTHESIS.md).]*

### 3.3 Consistency checks

1. **PR #85 Prop 2.5 and Prop 3.1/(∗).** Prop 2.5 says the "common
   complement" defence (protect only points that every branch avoids)
   fails for the history name. Steering does not do that: it protects the
   points of `G` only on canonical paths, and each node gets its own path.
   Prop 3.1's counting inequality makes no claim that such avoidance is
   impossible, so it does not conflict with steering. The estimate (∗)
   that PR #85 sketched from it is **unproved** (Codex J23 item 8 gives a
   countertest to the inference), and this note neither uses it nor
   claims that the steering set lies below its threshold. *(The earlier
   sentence asserting that was withdrawn after Codex J33 item 8.)*
2. **PR #77 Theorem B (density-zero ideal).** After any splitting real, no
   positive-density ground family generates modulo `Z`. Theorem J does
   not transfer to the density-zero ideal: a free step costs the whole
   piece `G_t`, and under density the pieces cannot be made small in the
   relevant sense. The cost bound adds up the weights of the free
   pieces, one or two per class. Under density there is no such
   additivity: `A` must have positive upper density, so its pieces must
   be dense on some intervals, and a branch that is free once per class
   can collect pieces whose union still has positive upper density. So
   Theorem 3 is specific to the summable ideal, as it must be. (Codex J33
   item 8: each finite piece has density zero, but nothing bounds the
   upper density of their countable union, while summable weight is
   subadditive with summable budgets.) **[sketch:
   this explains why the proof does not transfer; it is not a separate
   theorem]**
3. **PR #99 Prop 5.1 and PR #105 Prop 3.4 (shape of a kill).** These
   remain true but are now vacuous: no `(p, f, A₀)` fails KL.
4. **PR #76 Prop 4 and PR #70.** In the `𝔲 < 𝔰` model, Sacks and Miller
   models, `L`-P-points survive and no real splits `L`. Corollary 4 is a
   different situation (a real does split `L`, and the ultrafilter is new,
   generated modulo `I`), so there is no clash.
5. **Script.** `killer-hunt/steering_check.py` builds the steering tree on
   12 blocks of size 3 (three steps of steering per class pair) for four
   names: the brief's parity of ANDs with random `φ` and output flips, the
   history-random name, a chain name with point-dependent tables, and a
   parity of a point-dependent subset of blocks XOR the last block. It
   checks, by enumerating every branch, that every branch of `q` is right
   on every protected point of every step it does not leave (0 errors in
   16 runs), and that above every node of `q` every value of every block
   in a later class occurs (0 failures). It is a finite check of the
   bookkeeping only. Finite type classes are tiny, and some nodes cannot
   be steered within 2 blocks (these are counted and left unprotected),
   so it says nothing about the infinite case split.

### 3.4 Credit and overlap

The thread "Find a uniform proof of the key lemma" (parallel to this one)
was told the argument on 2026-12-01, checked it independently, found no
hole, and is writing its own version as §4 of `UNIFORM-KEY-LEMMA.md`. Its
points (1)–(5) are reflected above: (R1) relative to `p`; the exact case
split on `(t_k)` fixed in advance; thresholds `θ_t` and two free steps per
class; protection along `d`; the density-zero and PR #85 Prop 2.5 checks.

## 4. Status

| item | status |
|---|---|
| **Theorem J** (steering criterion, any splitting `p`) | **proved** (+ script, finite bookkeeping only) |
| **Theorem 1** (one-bit names lose) | **proved** as a special case of Theorems 2–3; direct greedy proof withdrawn (Codex J33 item 4) |
| Cor 1.2–1.3 (chain, quadratic, the brief's parity of ANDs for every `φ`) | proved |
| **Theorem 2** (every name, product conditions) | **proved** |
| Cor 2.1 (PR #99 Conj 5.2′ / PR #105 Conj 3.5 at products; PR #105 Prop 3.3(b)) | proved |
| **Theorem 3** (every name, every splitting `p ≤ T`) | **proved**; checked by one other thread and by Codex J33 |
| **Corollary 4** (**local** Conjecture 11 fails; splitting test answered "no") | **proved** given PR #85 Thm 1.2(a) (Codex J23 item 2 and J33 item 7); not a counterexample to boldface Conjecture 11 |
| Steering set below the threshold of PR #85 (∗) | **withdrawn**; (∗) unproved and unused |
| `𝔯 > ℵ₁` with a `Δ¹₂` ultrafilter (iteration) | **open** |

## Sources

- PR #85, `SUMMABLE-TWIST-AFTER-SPLITTING.md`: Lemma 1.1, KL definition,
  Theorem 1.2, Remark 1.3, Prop 2.5, Prop 3.1, Lemma 2.3.
- PR #99, `KEY-LEMMA-ALL-NAMES.md`:
  §0, (R1), (R2), Theorems A, B, D, Lemma 4.1, Lemma P, Prop 5.1,
  Conjecture 5.2.
- PR #105, `RIGID-GLOBAL-NAMES.md`:
  Props 2.2, 2.4, Theorem 2.6, Lemma 3.1, Theorem 3.2, Prop 3.3, Prop 3.4,
  Conjecture 3.5, §3.4.
- PR #76 (Theorem 7, Prop 4, Prop 5), PR #77 (Theorem B), PR #70.
- No new literature was read for this note. The steering argument is a
  pigeonhole plus a fusion; a check of the creature-forcing and
  Halpern–Läuchli literature for the same argument is still worth doing
  before refereeing.
