# The key lemma for the history-dependent name

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-11-30. Follow-up to `SUMMABLE-TWIST-AFTER-SPLITTING.md`
(PR #85: Theorem 1.2, Lemma 2.3, §2.3, Prop 3.1 and (∗)). Checklist:
`HISTORY-NAME-KEY-LEMMA-CHECKLIST.md` (frozen, three passes). Scripts:
`history-name/`.

## Plain-language summary

PR #85 reduced one question to a game. After Shelah's splitting forcing
below the tree `T`, does an old ultrafilter `U₀` still decide every new
set up to a set of convergent harmonic sum? A "yes" gives a nameable
ultrafilter next to a real that splits `L`, which is a counterexample to
the local form of Conjecture 11. A single failure of the key lemma (KL)
gives a kill. PR #85 found one candidate killer: a new set whose part on
each stretch `R_k` of `ω` is a pseudo-random function of the whole
history of the generic real so far. It also found the shape a defence
would need: a "lazy" tree and an old set whose sum diverges extremely
slowly.

1. **The defence exists, so the history name is not a killer**
   (Theorem 4.1). The defender's tree lets each branch leave a fixed
   default path at most once in each long "class" of blocks. The
   defender cuts each class into "stages". At a level in stage `r`, the
   old set only keeps points that lie outside the new set for *every*
   history that has not left the default path inside the stage so far.
   Those histories pay nothing. A branch pays only in the one stage of
   each class where it leaves the default path, and each stage carries
   little weight. Protecting so many histories at once costs a factor
   `2^{−d}` in weight, where `d` is the number of protected histories.
   The defender pays for this by making each stage very long, which is
   why the old set ends up diverging extremely slowly, as PR #85 (∗)
   predicted.
2. **There is a trap for the attacker in the choice of old set.** The
   attacker also picks the old set `A₀`, and could build it from the
   name to spoil one fixed protected family. The defender answers by
   choosing the default path *after* seeing `A₀`. The families for
   different default paths are disjoint, so a pseudo-random name cannot
   spoil all of them at once (property (Gen), Lemma 4.3).
3. **The PR #85 sketch needed a repair.** The link "many cheap histories
   force a small `a_k`" is false as PR #85 stated it, with "cheap" meaning
   "pays less than half". A set of half the weight can be cheap for every
   history (Remark 3.3, checked by script). With "less than a quarter" the
   link holds, and (∗) is now proved (Theorem 3.4).

**Verdict.** For the history-random name, at every `T↾s`, the defender
wins: KL holds. So this candidate does not kill the summable twist. It
does not prove KL for all names, so the survival question of PR #85, and
with it the local Conjecture 11 counterexample, is still open. Every
candidate killer tried so far has now failed. Everything is **[paper]**:
checked by its author only.

**What it means for the CH-like picture.** Earlier PRs showed that a
nameable (`Δ¹₂`) ultrafilter forces a "local CH" for growth, category and
measure: the left half of Cichoń's diagram is `ℵ₁` (PRs #66, #67, #70).
The open question is whether it also forces the splitting/reaping part:
must some ultrafilter of `L` still generate, so that `𝔯 = ℵ₁` holds
locally? A kill along this route would have said yes. The history name
was the strongest kill candidate, and it fails. So the evidence now
leans the other way: a nameable ultrafilter may coexist with a real that
splits `L`. If so, the CH-like shadow of nameable ultrafilters stops at
growth, category and measure, and does not reach splitting. This is
evidence, not a theorem.

Tags: **proved** (self-checked only), **sketch**, **source**, **open**.

## 0. Set-up (from PR #85)

`I_j = [b_j, b_{j+1})` are the blocks, with `Σ 1/b_j < ∞`, `|I_j| ≥ j`
and `|I_j|` nondecreasing (the "fast blocks" case; it implies the
`|I_k| ≥ 2 log₂ k + 2` of PR #85 Prop 2.5). Below `T` the generic real is
`ζ ∈ ∏_j (I_j ∪ {∗})` and splitting subtrees are full-projection trees
(PR #85 Lemma 1.1). `w(X) = Σ_{n∈X} 1/n`, `I = {X : w(X) < ∞}`.

`H_k = ∏_{j<k}(I_j ∪ {∗})` (histories at level `k`), `P_k = |H_k|`,
`N_k = |I_{k−1}|`. The history name has disjoint finite `R_k ⊆ [m_k, 2m_k)`
with `m_k > b_k`, `w(R_k) ∈ [1/4, 1]`, and maps `W_k : H_k → P(R_k)`,
for `k ≥ k₀`. It is `Y = ⋃_k W_k(ζ↾k)`. Assume
`|R_k| ≥ 2^{N_k + 8} N_k log₂ P_k` (Lemma 2.5a of PR #85, with a larger
constant).

For a set `C` of histories at level `k` let

    deg_C(n) = #{c ∈ C : n ∈ W_k(c)},
    L⁰(C)    = {n ∈ R_k : deg_C(n) = 0}      (points no history in C puts into Y),
    L_C      = {n ∈ R_k : deg_C(n) ≤ |C|/3}.

**The name.** We use three properties of `W = (W_k)_k`.

- **(Ind)** PR #85: for every family `C` of `N_k` histories,
  `w(R_k ∖ ⋃_C W_k(c))` and `w(R_k ∩ ⋂_C W_k(c))` are at most
  `2^{2−N_k} w(R_k)`.
- **(Low)** for every family `C` of `d ≤ N_k` histories,
  `w(L_C) ≤ 4 · 2^{−c'd} w(R_k)`, where `c' = 1 − H(1/3) > 0.08` and `H` is
  binary entropy.
- **(Gen)** stated in §4.2.

**Lemma 0.1. [proved]** A random `W` (each point in each `W_k(c)`
independently with probability `1/2`) has (Ind), (Low) and (Gen) with
positive probability, once `k₀` is large. So the `<_L`-least `W` with all
three exists in `L`. *This* `W` is "the history name" below.

*Proof.* (Ind) is PR #85 Lemma 2.5a; with the larger constant the failure
probability at level `k` is below `2^{−k}`, so the sum over `k ≥ k₀` is
below `1/3`. (Low): for fixed `C` of size `d`, a point lies in `L_C` with
probability `p_d = P(Bin(d,1/2) ≤ d/3) ≤ 2^{−c'd}`. The count of points of
`L_C` exceeds `2·2^{−c'd}|R_k|` with probability at most
`exp(−2^{−c'd}|R_k|/3)` (Chernoff). Weights on `R_k` differ by a factor at
most 2, so `w(L_C) ≤ 4·2^{−c'd}w(R_k)` otherwise. There are at most
`N_k P_k^{N_k}` families, and
`N_k P_k^{N_k} exp(−2^{−c'N_k}|R_k|/3) ≤ 2^{−k}` by the size assumption
(`2^{−c'N_k}|R_k| ≥ 2^{8}N_k log₂ P_k`). (Gen) is Lemma 4.3. ∎

## 1. What PR #85 left open

PR #85 Lemma 2.3: KL(p, f, A₀) holds iff a defender has a splitting
`q ≤ p`, a node `s`, a positive `A ⊆ A₀`, `i ∈ 2` and a bound `M` with
every node of `q` above `s` of cost `≤ M`. The attacker wins if every node
has extensions of arbitrarily large cost. PR #85 proved that the
cheapest defence fails (Prop 2.5) and sketched (∗): any winning defence
needs a super-slowly divergent `A`. This note decides the game for the
history name at every `T↾s`.

## 2. Costs

Fix `A` and write `a_k = w(A ∩ R_k)`. For `i = 0` the cost of a history
`c` at level `k` is `w(A ∩ W_k(c))`, and the cost of a branch is the sum
over `k` (PR #85 §2.2). The case `i = 1` is symmetric.

## 3. Pass 1: the d_k–a_k link and (∗)

Call `c` **cheap at `k`** if `w(A ∩ W_k(c)) < a_k/4`. (PR #85 used
`a_k/2`; see Remark 3.3.)

**Proposition 3.1 (PR #85 Prop 3.1, threshold `1/4`). [proved]** If the
defender wins with `q`, `s`, `A`, `i = 0`, `M`, and `d_k` is the number of
cheap nodes in `F_k(q↾s)`, then for every `K > thr(s)`, with
`n_K = |F_K(q↾s)| ≥ N_K`:

    Σ_{k ≥ K} (a_k / 4) · (1 − d_k / n_K)^+ ≤ M.

*Proof.* As in PR #85: one branch `b_v` through each node `v` of level
`K`; these differ at every level `k ≥ K`; at most `d_k` of them are cheap
at `k` and each other one pays `≥ a_k/4`. ∎

**Lemma 3.2 (the link). [proved]** Let `S ⊆ R_k` and let `C` be a family
of `d ≤ N_k` histories such that `w(S ∩ W_k(c)) < w(S)/4` for all
`c ∈ C`. Then `w(S) < 4 w(L_C) ≤ 16·2^{−c'd} w(R_k)`.

*Proof.* Sum over `c ∈ C`: `Σ_{n∈S} deg_C(n)/n < d·w(S)/4`. Points of
`S ∖ L_C` have `deg_C > d/3`, so `(d/3)·w(S ∖ L_C) < d·w(S)/4`, that is
`w(S ∖ L_C) < (3/4) w(S)`. So `w(S ∩ L_C) > w(S)/4`. Then use (Low). ∎

**Remark 3.3 (the PR #85 sketch is false at threshold `1/2`).
[proved]** For any `d` histories, `S = {n ∈ R_k : deg_C(n) < d/2}` has
`w(S ∩ W_k(c)) < w(S)/2` for every `c ∈ C` whenever the `W_k(c)` are
"balanced" on `S` (for a random name, with high probability), yet
`w(S) ≈ w(R_k)/2`. So "D histories cheap at `1/2`" does not force
`a_k` to be small. Script `history-name/cheap_threshold_check.py`
(random sets, `|R| = 200000`, `d = 5, 9, 15, 25`): `|S|/|R| = 0.50` and
the largest share `|S ∩ W(c)|/|S|` is `0.32` to `0.42`, all below `1/2`.
PR #85 (∗) needs the threshold `1/4` version, below.

**Theorem 3.4 ((∗) proved). [proved]** If the defender wins as in
Prop 3.1, put `τ_K = 16 · 2^{−c'N_K/2}`. Then for every `K > thr(s)`:

    Σ_{k ≥ K, a_k ≥ τ_K} a_k ≤ 8M.

*Proof.* Fix `k ≥ K` with `a_k ≥ τ_K`. If `d_k > N_k`, Lemma 3.2 applied
to `S = A ∩ R_k` and `N_k` of the cheap histories gives
`a_k < 16·2^{−c'N_k} ≤ τ_K` (`N_k ≥ N_K`), which is impossible. So
`d_k ≤ N_k`, and Lemma 3.2 gives `τ_K ≤ a_k < 16·2^{−c'd_k}`, so
`d_k < N_K/2 ≤ n_K/2`. Each such `k` contributes at least `a_k/8` to the
sum in Prop 3.1. ∎

**Corollary 3.5. [proved]** A winning `A` cannot have `a_k ≥ 1/(k ln k)`
for all large `k`. *Proof.* With `N_K ≥ K − 1`, `τ_K ≤ 1/(k ln k)` for all
`k ≤ X_K := 2^{c'(K−1)/4}` (large `K`), and
`Σ_{K ≤ k ≤ X_K} 1/(k ln k) ≈ ln ln X_K − ln ln K → ∞`. ∎

So the attacker's counting argument, now rigorous, forces any winning
defence onto old sets that grow slower than `log log`, as PR #85 said.
Section 4 shows such defences exist.

## 4. Pass 2: the defender wins

### 4.1 The staged one-departure tree

Fix `s ∈ T` and choose, in a recursion below:

- **stage boundaries** `K_0 < K_1 < K_2 < …` (block indices), with `K_0`
  beyond the stem and `K_0 ≥ k₀`;
- **classes**: class `i` is the run of `(i+1)²` consecutive stages
  `r ∈ [r_i, r_{i+1})`, and `E_i = [K_{r_i}, K_{r_{i+1}})` is its set of
  blocks;
- **defaults** `g = (g_j)_{j ≥ K_0}`, `g_j ∈ I_j ∪ {∗}`.

Let

    q = {y ∈ T↾s : for each class i, ζ_j(y) ≠ g_j for at most one j ∈ E_i}.

Blocks between the stem and `K_0` are unrestricted. For a branch `y`,
`dep_i(y)` is the block where `y` leaves `g` in class `i` (if any).

`q` is a full-projection tree: above any node, every block in a later
class can take every value (leave `g` there, follow `g` elsewhere in that
class). Let `Q_r = F_{K_r}(q)`, the histories of `q` at level `K_r`, and
`d_r = |Q_r|`.

**Lemma 4.2 (protected families). [proved]** Let `k` lie in stage `r`
(`K_r ≤ k ≤ K_{r+1}`) of class `i`. The histories `y↾k` of branches
`y ∈ [q]` with `dep_i(y) ∉ [K_r, k)` are exactly
`D_k(g) := Q_r × {g↾[K_r, k)}`.

*Proof.* Such a `y` has `y↾K_r ∈ Q_r`, and on `[K_r, k)` it follows `g`:
either its class-`i` departure is before `K_r`, or it is at or after `k`,
or there is none. Conversely, any `c ∈ Q_r` extends to a branch of `q`
that follows `g` from `K_r` onwards (it has used at most one departure in
class `i`). ∎

Toy check: `history-name/staged_tree_check.py` enumerates every branch
of a small staged tree (8 blocks, 3 values each, two classes of two
stages) and checks Lemma 4.2, the "at most one unprotected stage per
class" property used below, full projection, and the disjointness of the
families `Q_r × {h}` used in Lemma 4.3.

### 4.2 The averaging property

For `K ≤ k` put `G(K, k) = ∏_{j ∈ [K, k)} (|I_j| + 1)`, the number of
possible `h ∈ ∏_{j∈[K,k)}(I_j ∪ {∗})`.

**(Gen)** For every `k ≥ k₀`, every `K ≤ k` and every `Q ⊆ H_K` with
`d = |Q|` and

    G(K, k) ≥ 2^d · 16 (P_K + k)                       ("k is mature for (K, Q)"),

the set `B = {n ∈ R_k : #{h : n ∈ L⁰(Q × {h})} < G(K,k)·2^{−d}/2}` has
`w(B) ≤ k^{−2}`.

**Lemma 4.3. [proved]** A random `W` fails (Gen) with probability below
`1/3` once `k₀` is large.

*Proof.* Fix `k, K, Q`. The families `Q × {h}` are pairwise disjoint for
distinct `h`. So for a fixed point `n` the events `n ∈ L⁰(Q × {h})` are
independent, each of probability `2^{−d}`. By Chernoff,
`P(n ∈ B) ≤ exp(−G 2^{−d}/8) ≤ exp(−2(P_K + k))`. So `E w(B) ≤` that, and
by Markov `P(w(B) > k^{−2}) ≤ k² e^{−2P_K − 2k}`. There are at most
`2^{P_K}` sets `Q ⊆ H_K` and `k` values of `K`. The total over `k ≥ k₀` is
at most `Σ_{k≥k₀} k³ e^{−2k} < 1/3`. ∎

Maturity is only a condition on `k`: for fixed `(K, Q)`, `G(K, k) → ∞`
geometrically in `k`, while `P_K` is fixed, so all but finitely many
`k ≥ K` are mature.

**Consequence.** If `S ⊆ R_k` and `k` is mature for `(K, Q)`, then

    Σ_h w(S ∩ L⁰(Q × {h})) ≥ (G 2^{−d}/2) · w(S ∖ B),

so for a uniformly random `h`, `E_h w(S ∩ L⁰(Q × {h})) ≥ 2^{−d−1}(w(S) − k^{−2})`.

### 4.3 The theorem

**Theorem 4.1 (the defender wins). [proved]** For the history name, every
`s ∈ T` and every positive `A₀ ∈ L`, KL(T↾s, Y, A₀) holds, with `i = 0` and
`M = 4`.

*Proof.* If `A₀ ∖ ⋃_k R_k` is positive, take `A` to be it and `q = T↾s`:
`A ∩ Y = ∅`. Otherwise `S_k = A₀ ∩ R_k` has `Σ_k w(S_k) = ∞`. Put
`δ_i = (i+1)^{−2}`.

*Recursion.* Suppose `K_r` and `g↾[K_0, K_r)` are chosen (class `i` is
determined by `r`). Then `Q_r` and `d_r` are determined. Let `μ_k` be the
uniform average of `w(S_k ∩ L⁰(Q_r × {h}))` over `h`. Choose `K_{r+1}` least
such that the mature `k ∈ [K_r, K_{r+1})` (mature for `(K_r, Q_r)`) have
`Σ μ_k ≥ δ_i`. It exists: by §4.2, `μ_k ≥ 2^{−d_r−1}(w(S_k) − k^{−2})` at
mature `k`, all but finitely many `k` are mature, and `Σ w(S_k) = ∞`. Now a
uniformly random `g↾[K_r, K_{r+1})` restricts to a uniformly random `h` on
each `[K_r, k)`. So some choice of `g↾[K_r, K_{r+1})` gives

    Σ_{mature k in stage r} w(S_k ∩ L⁰(D_k(g))) ≥ δ_i.

Take the `<_L`-least such. For mature `k` in stage `r` let
`A_k ⊆ S_k ∩ L⁰(D_k(g))`, removing points so that the stage total
`w(A^{(r)})`, where `A^{(r)} = ⋃_{k ∈ stage r} A_k`, lies in
`[δ_i, δ_i + 1/m_{K_r}] ⊆ [δ_i, 2δ_i]` (each point weighs at most
`1/m_k ≤ 1/m_{K_r}`, and `m_{K_r} ≥ |R_{K_r}|/2` is huge). Put
`A_k = ∅` at levels that are not mature, and below `K_0`.

*Positivity.* `A = ⋃_k A_k ⊆ A₀` and
`w(A) ≥ Σ_i (i+1)² δ_i = Σ_i 1 = ∞`.

*Cost.* Let `y ∈ [q]` and `k` in stage `r` of class `i`. If
`dep_i(y) ∉ [K_r, k)`, then `y↾k ∈ D_k(g)` (Lemma 4.2) and
`A_k ∩ W_k(y↾k) = ∅`, since `A_k ⊆ L⁰(D_k(g))`. Otherwise `dep_i(y)` lies
in stage `r`, so this happens in at most one stage of class `i`, and
`y` pays at most `w(A^{(r)}) ≤ 2δ_i` there. So
`w(A ∩ Y(y)) ≤ Σ_i 2δ_i < 4`.

`q`, `g`, the `K_r` and `A` are defined by a recursion in `L`, so they lie
in `L`. `q` is a splitting tree below `T↾s` (§4.1). So KL holds. ∎

**Remark 4.4 (why the defender has to average over defaults).** The
attacker of KL picks `A₀` too, and Theorem 1.2(b) of PR #85 needs only
one bad `A₀`. For a *fixed* default `g`, the set
`A₀ ∩ R_k = R_k ∖ L⁰(D_k(g))` makes the protected part empty at every
level. That `A₀` is positive. Choosing `g` after `A₀`, among `G(K_r, k)`
pairwise disjoint families, is what defeats it. This needs `W` to be
pseudo-random on the free blocks `[K_r, k)`, which is (Gen).

## 5. Pass 3: checks

**5.1 Consistency with (∗).** Every branch of the tree of Theorem 4.1
costs at most `4`, so Theorem 3.4 must hold with `M = 4`. Directly: for
`C ⊆ D` we have `L⁰(D) ⊆ L_C`, so by (Low) a level `k` in stage `r` has
`a_k ≤ 4·2^{−c'·min(d_r, N_k)}`, and `d_r ≥ N_{K_r}` (PR #85 Lemma 2.4).
If `K ≤ K_r`, this is `≤ 4·2^{−c'N_K} < τ_K`. So for a given `K`, only
levels in the one stage containing `K` can have `a_k ≥ τ_K`, and they
weigh at most `2δ_i ≤ 8M`. The growth of `A` matches Corollary 3.5.
Class `i` carries weight `1` over `(i+1)²` stages, and stage `r` is at
least about `2^{d_r}` levels long. So `Σ_{k ≤ X} a_k` grows like an
inverse tower function, far slower than `log log X`.

**5.2 Consistency with PR #85 Prop 2.5.** Prop 2.5 says that keeping
only points that *every* history of `q↾s` avoids leaves a summable set.
The defender here does not do that. At level `k` it protects only the
histories in `D_k`, not all of `F_k(q↾s)`. Those it leaves exposed pay,
and the stage structure bounds how often a single branch is exposed.

**5.3 Schilhan's Lemma 2.6.** It gives a subtree whose distinct branches
are mutually Cohen. Here *every* branch of `q` has cost at most `4`, so no
subtree of `q` helps the attacker. Mutual genericity cannot beat a
defence that is uniform over all branches.

**5.4 What is and is not decided.**

- Decided: the history-random name of PR #85 §2.3 (with (Low) and (Gen)
  added, which a random choice satisfies) does not kill, at any `T↾s`,
  for any `A₀`.
- Not decided: KL for this name below an arbitrary `p ≤ T` that is not a
  product tree. This is the same scope gap as PR #85 Prop 1.4 (its open
  item 2). Below `p` the default path has to be chosen node by node, and
  the protected families for different choices are no longer
  `Q × {h}`, so the independence in Lemma 4.3 is not automatic.
- Not decided: KL for all names. The two defences so far are pinning
  (PR #85 Prop 2.2, for names that carry finitely many resettable
  states) and averaging over defaults (this note, for pseudo-random
  names). A name that is neither could still kill. A plausible shape:
  `W_k(c)` depends on `c` through a structured function of the early
  blocks that no default choice on later blocks can average away,
  combined with an `A₀` built to spoil it.
- So survival modulo `I` after `SP` below `T`, and with it the local
  Conjecture 11 counterexample, is still **open**.

**5.5 Next attack (for a new thread).** Prove KL for all names at `T↾s`
by a structured-versus-pseudo-random split. Given a continuous `f`,
either the dependence of `f(ζ) ∩ R_k` on the late blocks is
pseudo-random enough for an averaging argument like Lemma 4.3, or it
factors through few states, which the pinning of Prop 2.2 resets. If
that dichotomy holds, Theorem 1.2(a) of PR #85 gives, in `L[x]`, a `Δ¹₂`
ultrafilter together with a real splitting `L`: the counterexample to
local Conjecture 11.

## 6. Status

| item | status |
|---|---|
| Remark 3.3: PR #85 link false at threshold `1/2` | proved (+ script) |
| Lemma 3.2: link at threshold `1/4` via (Low) | proved |
| Prop 3.1 at `1/4`; Theorem 3.4 = PR #85 (∗) | proved |
| Cor 3.5: winning `A` grows slower than `log log` | proved |
| Lemma 0.1 / 4.3: random names satisfy (Ind), (Low), (Gen) | proved |
| Lemma 4.2: protected families `Q_r × {g↾[K_r,k)}` | proved (+ toy script) |
| **Theorem 4.1: KL holds for the history name at every `T↾s`** | **proved** |
| Remark 4.4: averaging over defaults defeats a spoiling `A₀` | proved |
| History name below arbitrary `p ≤ T` | open |
| KL for all names (structured vs pseudo-random) | open, next attack |
| Survival modulo `I` after `SP` below `T` / local Conj 11 | open |

## Sources

- PR #85, `SUMMABLE-TWIST-AFTER-SPLITTING.md` (on branch
  `claude/project-thread-jtr54g` when this was written): Lemma 1.1,
  Theorem 1.2, Prop 2.2, Lemma 2.3, Lemma 2.4, Lemma 2.5a, Prop 2.5,
  Prop 3.1, (∗), Remark 3.2.
- D. Schilhan, arXiv 2106.07511, Lemma 2.6, as summarised in PR #85 (not
  re-read for this note).
- Chernoff bounds in the standard multiplicative form:
  `P(X ≥ 2μ) ≤ e^{−μ/3}`, `P(X ≤ μ/2) ≤ e^{−μ/8}`.
