# Ultrafilter survival modulo the summable ideal after splitting forcing

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-11-30. Follow-up to `SPLITTING-FORCING-AND-ULTRAFILTERS.md`
(PR #77: Prop 2.4, Props 3.3–3.4, open item 1). Checklist:
`SUMMABLE-TWIST-AFTER-SPLITTING-CHECKLIST.md` (frozen, three passes).
Background: `SPLITTING-REAL-AND-ULTRAFILTERS.md` (PR #76: Theorem 7,
Prop 5), `NUMEROSITY-AND-CH.md` §2.4 (Conjecture 11).

## Plain-language summary

*Codex review J23 applied 2026-12-01* (report
`reviews/reports/J23-summable-twist.md`, 6 HOLDS, 2 FIX, 0 FAILS).
Theorem 1.2(a) now states the lightface data and the effective
witness-selection convention behind "`U₀` is `Δ¹₂`" (§1.2, after the
proof). The estimate (∗) of §3 and its "super-slowly divergent"
conclusion are marked **unsupported**: Codex gives a countertest to the
inference from Lemma 2.5a, and nothing else uses (∗). Later, PR #109
(`KILLER-HUNT.md`, Theorem 3) proved KL at every condition below `T`, so
with Theorem 1.2(a) the local counterexample of item 1 below exists
(KILLER-HUNT Corollary 4). The verdict paragraph below is as written on
2026-11-30.

PR #77 left one concrete question. Force with Shelah's splitting forcing
over `L`, below the condition `T` that makes the new real `x` "all ones
except at most one 0 per block". Take an old ultrafilter `U₀` whose sets
all have divergent harmonic sum (`Σ 1/n = ∞`). Does `U₀` still decide
every new set *up to a set of convergent harmonic sum*? If yes, it gives a
nameable ultrafilter in a universe with a splitting real, which would be
a counterexample to the local form of Conjecture 11.

1. **The question becomes one lemma.** Everything reduces to a "key
   lemma" about one name and one old set at a time (Theorem 1.2). If the
   lemma always holds, a `CH` construction inside `L` builds a `U₀` that
   survives, and we get the counterexample. If it fails even once, we get
   a sharper kill: below some condition, one new set cuts every old set
   in two halves that both have divergent sum.
2. **The obvious killers all fail.** Below `T` the generic real is just a
   list of zero positions, one per block. Every new set built so that
   each zero only affects its own stretch of `ω` (which blocks have a
   zero, the part of each block before its zero, regions picked out by
   the position of the zero, and so on) is beaten by the old ultrafilter
   (Prop 1.4, Cor 1.5). The trick is to thin the old set until each block
   carries little weight, and to let the new real leave its "default"
   zero position at most once in each group of blocks.
3. **Long-range names are harder, but still not killers so far.** A name
   that uses the parity of all earlier zeros defeats that trick, because
   one change flips everything after it. A different tree, which forces
   the parities to cancel in pairs, repairs it (Prop 2.2). The problem is
   now a clean game on finite paths (Lemma 2.3).
4. **The best candidate killer.** Let each stretch of the new set depend
   on the *whole* history of zero positions in a pseudo-random way. Then
   the simplest defence (choose old points that avoid every history the
   tree allows) provably fails once the blocks grow faster than `2 log₂ k`
   (Prop 2.5). A counting inequality (Prop 3.1) constrains any remaining
   defence. We sketched from it that the old set would have to diverge
   extremely slowly, but that step is **unsupported** (Codex J23 item 8).
   We could not decide whether such a defence exists.

**Verdict.** Not settled. The question is reduced to one finite-path game
for one explicit name. Two corrections: a yes answer would refute the
*local* Conjecture 11 (and give a negative answer to the splitting test),
not the boldface Conjecture 11, which holds trivially in `L[x]`. And the
kill route through the obvious zero-position names is closed. Everything
is **[paper]**: checked by its author only.

Tags: **proved** (self-checked only), **sketch** (argument outlined, a
step not written out), **source** (statement read), **open**.

## 0. Set-up

`I = I_{1/n} = {A ⊆ ω : Σ_{n∈A} 1/n < ∞}`, `w(A) = Σ_{n∈A} 1/n`. "Positive"
means `∉ I`. `I` is an `F_σ` P-ideal.

`T` is the tree of PR #77 Prop 2.4: consecutive intervals `I_j = [b_j,
b_{j+1})`, `|I_j| ≥ 3`, `Σ_j 1/b_j < ∞`, and `T = {y : |I_j ∖ y| ≤ 1 ∀j}`.
Below `T`, `z = ω ∖ ẋ ∈ I` (PR #77 Prop 3.4). We are free to choose the
blocks; some results below ask them to grow fast.

`F = F_I = {X : ∃A ∈ U₀ (A ∖ X ∈ I)}` as in PR #76 Theorem 7. That theorem
gives: `F` is a proper filter, it is `Σ¹₂` in the code of `U₀`, and if it
is an ultrafilter it is `Δ¹₂`.

**Sources read today.** Schilhan, *Some combinatorial properties of
splitting trees*, arXiv 2106.07511, full text through a fetch
**[source]**. Relevant here: Def 1.2; Spinas' theorem (Thm 1.3: an
analytic set is `ω`-splitting iff it contains the branches of a splitting
tree); the remark that `SP` is the forcing of `I`-positive Borel sets for
the σ-ideal of non-`ω`-splitting sets, with Zapletal's Prop 2.1.6;
continuous reading of names (cited to Spinas); Lemma 2.6 (below every
condition there is a splitting subtree whose pairwise distinct branches
are mutually Cohen over a given countable model, cited to [9]). The paper
has no fusion orderings for `SP` and no Ramsey statement modulo an
ideal.

## 1. Pass 1: reduction, and the zero-position killers

### 1.1 The forcing below `T`

**Lemma 1.1. [proved]** For `y ∈ [T]` let `ζ_j(y) ∈ I_j ∪ {∗}` be the
position of the 0 of `y` in `I_j` (`∗` if there is none). Then
`y ↦ (ζ_j(y))_j` is a homeomorphism of `[T]` onto `∏_j (I_j ∪ {∗})`. A
subtree `q ⊆ T` is a splitting tree iff, above every node `s`, for all but
finitely many `j` the projection of `[q↾s]` onto coordinate `j` contains
`I_j`. Call such trees **full-projection trees**.

*Proof.* For `n ∈ I_j`, "`y(n) = 0`" is "`ζ_j = n`" and "`y(n) = 1`" is
"`ζ_j ≠ n`". `q↾s` covers `n` iff both occur. If the projection contains
`I_j` and `|I_j| ≥ 2`, both occur for every `n ∈ I_j`. Conversely, covering
a cofinite set of `n` means covering all of `I_j` for all but finitely
many `j`, and covering `n` gives a branch with `ζ_j = n`. ∎

Write `F_k(q)` for the set of nodes of `q` that fix the blocks `< k`
(patterns `ζ↾k`), and `thr(s)` for the least `j₀` such that the
projection of `[q↾s]` onto every block `j ≥ j₀` contains `I_j`.

### 1.2 The key lemma and the dichotomy

By continuous reading, every name for a subset of `ω`, below any
condition, is decided below a stronger condition `q` as `f(ẋ)` for a
continuous `f : [q] → 2^ω` coded in the ground model.

**Definition.** For `p ≤ T`, continuous `f : [p] → 2^ω` and positive `A₀`
(all in `L`), **KL(p, f, A₀)** says: there are a splitting tree `q ≤ p`, a
positive `A ⊆ A₀` and `i ∈ 2` such that for every `y ∈ [q]`,
`A ∩ f(y) ∈ I` (if `i = 0`) or `A ∖ f(y) ∈ I` (if `i = 1`).

"For every `y ∈ [q]`" is `Π¹₁` in codes, so it is absolute, and since the
generic real is a branch of `q`, `q` then forces the same about `f(ẋ)`.

**Theorem 1.2 (dichotomy). [proved]**

(a) Assume `V = L`. If KL(q, f, A₀) holds for every `q ≤ T`, every
continuous `f` on `[q]` and every positive `A₀`, then there is an
ultrafilter `U₀` of `L`, `Δ¹₂` in `L`, with `U₀ ∩ I = ∅`, such that `F` is
an ultrafilter in `L[G]` for every `SP`-generic `G ∋ T`. In `L[G]`, `F` is
a `Δ¹₂` ultrafilter and `x_G` splits `L`.

(b) If KL(p, f, A₀) fails, then `p` forces: for every positive `A ⊆ A₀` in
`L`, both `A ∩ f(ẋ)` and `A ∖ f(ẋ)` are positive. So for every
`L`-ultrafilter `U₀ ∋ A₀` with `U₀ ∩ I = ∅`, `p` forces that `F` is not an
ultrafilter.

*Proof.* (a) `P(ω)/I` is σ-closed: given `B₀ ⊇_I B₁ ⊇_I …` positive
(`⊆_I` meaning inclusion modulo `I`), pick finite `E_n ⊆ B_0 ∩ … ∩ B_n`
above `max E_{n−1}` with `w(E_n) ≥ 1`. This is possible since each finite
intersection is positive. Then `B = ⋃ E_n` is positive and
`B ∖ B_n ⊆ E_0 ∪ … ∪ E_{n−1}` is finite. Under `CH` in `L`, list in order
type `ω₁`, by the canonical good well-order, all subsets `X_α` of `ω` and
all pairs `(q_α, f_α)` with `q_α ≤ T` and `f_α` continuous on `[q_α]`.
Build positive `A_α` decreasing modulo `I`: at limits take a σ-closure
lower bound; at successors first shrink so that `A ⊆_I X_α` or
`A ⊆_I ω ∖ X_α` (one of `A ∩ X_α`, `A ∖ X_α` is positive), then apply KL to
`(q_α, f_α, A)` to get `q'_α ≤ q_α`, `A_{α+1} ⊆ A` and `i_α`. Let
`U₀ = {X : ∃α A_α ⊆_I X}`. It is an ultrafilter of `L`, misses `I`, and
the recursion is `Δ₁` over `L_{ω₁}`, so `U₀` is `Δ¹₂`. Now let `Y ∈ L[G]`,
`Y = Ẏ[G]`, and `p ≤ T`. Continuous reading gives `q ≤ p` and `f` with
`q ⊩ Ẏ = f(ẋ)`. Then `(q, f) = (q_α, f_α)` for some `α`, and `q'_α ≤ q`
forces `A_{α+1} ∩ Ẏ ∈ I` or `A_{α+1} ∖ Ẏ ∈ I`, that is `ω ∖ Ẏ ∈ F` or
`Ẏ ∈ F`. By density some condition in `G` does this. So `F` decides every
real. By PR #76 Theorem 7(a) it is a `Δ¹₂` ultrafilter, and `x_G` splits
`L` by PR #77 Lemma 1.1.

(b) Suppose `r ≤ p` and positive `A ⊆ A₀` with `r ⊩ A ∩ f(ẋ) ∈ I`. `SP` is
the forcing of positive Borel sets for the σ-ideal `J` of
non-`ω`-splitting sets **[source: Schilhan intro, Zapletal Prop
2.1.6]**, so `r ⊩ ẋ ∈ B` for the Borel set `B = {y : A ∩ f(y) ∈ I}` gives
`[r] ∖ B ∈ J`. Then `[r] ∩ B` is analytic and `J`-positive, so by Spinas'
theorem it contains `[q]` for a splitting tree `q`, and KL(p, f, A₀) holds
with `i = 0`. The case `A ∖ f(ẋ)` is the same. ∎

**Definability convention for (a) (Codex J23 item 2, 2026-12-01).** The
closure, recursion and density arguments above are sound, but "the
recursion is `Δ₁` over `L_{ω₁}`" needs the choices pinned down; with
arbitrary choices, or with an arbitrary constructible block sequence as a
parameter, one only gets the relativized (boldface) definability. The
following convention is taken from the Codex report.

1. *Lightface data.* Use an arithmetically defined block partition, for
   example `b_j = 2^{j+2}` with the finite binary prefix below `b₀` fixed.
   Give the point 0 weight 0 and `n ≥ 1` weight `1/n`. The finite prefix
   does not affect `I` or the proof.
2. *Tasks.* Enumerate real codes in the canonical good order of `L` and
   read an invalid task code as a fixed default task. Continuity and
   admissibility of a reading code are checked with finite-front tables
   and natural-number moduli.
3. *Successors.* Choose the canonical least **certified** witness: the
   KL witness `(q′, A, i)` together with a countable ordinal ranking of a
   tree recursive in the parameters that represents a branch of infinite
   cost, so that validity of the certificate is arithmetic or bounded in
   the supplied objects. Such a ranking exists in `L_{ω₁}` for every valid
   all-branches witness.
4. *Limits.* Take a canonical countable enumeration of the earlier stages
   and the explicit diagonal by finite least choices, or the canonical
   least certified positive lower bound.
5. *Complexity.* Least certified choices are `Δ₁` over `L_{ω₁}` (using the
   `Δ₁` predecessor map), and `Δ₁` recursion records the countable
   histories. Equivalently, a `Σ¹₂` witness codes a well-founded countable
   constructible segment with a correct initial computation of the
   choices and their predecessor sets. So `X ∈ U₀` is lightface `Σ¹₂` in
   `L`, and `X ∉ U₀` iff `ω ∖ X ∈ U₀`, giving `Δ¹₂`.
6. *In `L[G]`.* Read the ground predicate only on `A ∈ L` and use
   Shoenfield for those `A`. Then `∃A ∈ L [φ(A) ∧ A ∖ X ∈ I]` is `Σ¹₂`, and
   once `F` is an ultrafilter its complement is the same formula applied
   to `ω ∖ X`. Ideal membership for a fixed old `A` is absolute, so `F`
   stays proper.

The conclusion of (a) is about this specifically constructed `U₀`, not a
definability claim for an arbitrary ground ultrafilter.

**Remark 1.3 (what a yes would refute). [proved]** In `L[G]` the
boldface Conjecture 11 holds trivially: `b = x_G` and any ultrafilter of
`L[x_G] = L[G]` generates itself. What a yes refutes is the **local**
Conjecture 11 at `a = 0` ("a `Δ¹₂` ultrafilter forces some ultrafilter of
`L` to generate"), since by PR #76 Prop 5 no `L`-ultrafilter generates
once a real splits `L`. Equivalently, a yes gives a negative answer to the
splitting test of PR #76. PR #77 and the thread brief said "refutes
Conjecture 11"; that should read "refutes local Conjecture 11".

### 1.3 Block-local names

**Proposition 1.4 (block-local names never kill). [proved]** Let
`(R_j)_j ∈ L` be pairwise disjoint finite sets, `Φ_j : I_j ∪ {∗} → P(R_j)`,
`Z ⊆ ω ∖ ⋃_j R_j` with all of these in `L`, and

    Y(ζ) = Z ∪ ⋃_j Φ_j(ζ_j).

Then for every positive `A₀` and every `s ∈ T`, KL(T↾s, Y, A₀) holds.

*Proof.* If `A₀ ∖ ⋃_j R_j` is positive, then `A = (A₀ ∖ ⋃R_j) ∩ Z` or
`A = (A₀ ∖ ⋃R_j) ∖ Z` is positive and is decided outright; take
`q = T↾s`. Otherwise `A₀ ∩ ⋃_j R_j` is positive. Fix any `g_j ∈ I_j` (a
default zero position). Then one of

    A^0 = ⋃_j (A₀ ∩ R_j ∖ Φ_j(g_j)),   A^1 = ⋃_j (A₀ ∩ R_j ∩ Φ_j(g_j))

is positive. Call it `A^i`. **Thin** it as in PR #77 Prop 3.3: choose
`A ⊆ A^i` with block weights `a_j = w(A ∩ R_j) → 0` and `Σ_j a_j = ∞`.
Then each class `E_k = {j : a_j ∈ (2^{-k-1}, 2^{-k}]}` is finite. Let

    q = {y ∈ T↾s : for each k, at most one j ∈ E_k with j ≥ |s| has ζ_j ≠ g_j}.

`q` is a full-projection tree. A node `t` has used the allowance of only
finitely many classes, and above `t`, for `j` in an unused class, any value
of `ζ_j` is reachable (deviate at `j`, keep the defaults elsewhere). On
any branch, a block with `ζ_j = g_j` contributes nothing to `A ∩ Y`
(`i = 0`) or to `A ∖ Y` (`i = 1`), by the choice of `A^i`. Deviating
blocks number at most one per class, plus finitely many below `|s|`, so
the cost is at most `Σ_k 2^{-k}` plus a finite amount. ∎

The same proof works when `Y ∩ R_r` depends on `ζ↾G_r` for pairwise
disjoint finite sets of blocks `G_r`: use a default pattern on each `G_r`
and allow one deviating block per class of `r`'s. A deviation inside
`G_r` changes only `Y ∩ R_r`. More generally, if each block influences a
bounded number of regions, the same proof works.

**Corollary 1.5 (the zero-position killers fail). [proved]** None of the
following is a kill below `T`:

- `Y = ⋃{I_j : ζ_j ≠ ∗}` (blocks with a zero), and any blow-up
  `⋃{R_j : ζ_j ∈ S_j}` with `S_j ∈ L`;
- `Y = ⋃_j [b_j, ζ_j)` (each block up to its zero), and any `Y` with
  `Y ∩ I_j` a function of `ζ_j`;
- `Y = ⋃_j R_{j, ζ_j}` with disjoint finite regions `R_{j,v}` chosen by the
  zero position;
- any of the above with blocks replaced by finite groups of blocks.

Each is block-local or group-local, so Prop 1.4 applies at `T` and at every
`T↾s`.

**Scope.** Prop 1.4 is proved at `T` and its finite-stem restrictions,
which are product trees. Below a non-product `p ≤ T` the default pattern
may not be available on most blocks at once. In the examples we tried
(Pass 2), a default + one-deviation scheme adapted to `p` still works,
but we have no general proof. That is open item 2.

## 2. Pass 2: names with long-range dependence

### 2.1 Parity

Work below `T' = {y ∈ T : exactly one 0 in every block}`, a splitting tree
(`|I_j| ≥ 2`). Read `ζ_j` as an integer.

**Example 2.1. [proved]** Let `R_r` be disjoint finite regions with
`w(R_r) ≥ 1/2` and `min R_r > b_r`. Put `π_r = Σ_{j<r} ζ_j mod 2` and
`Y = ⋃{R_r : π_r = 1}`. The one-deviation tree of Prop 1.4 fails for every
`A`: a single deviation at block `j` flips `π_r` for **all** `r > j`. So if
the default gives `A ∩ Y = ∅`, a branch that deviates once pays
`Σ_{r>j} w(A ∩ R_r) = ∞`, and similarly for `i = 1`.

**Proposition 2.2 (pinning repairs it). [proved]** KL(T'↾s, Y, A₀) holds
for every `s` and positive `A₀`.

*Proof.* `A₀ ∩ ⋃_m R_{2m}` or `A₀ ∩ ⋃_m R_{2m+1}` is positive; say the
even one. Let `q = {y ∈ T'↾s : ζ_{2m} + ζ_{2m+1} even for every pair of blocks beyond the stem}`.
Every block is an interval of length `≥ 3`, so it contains both parities.
Each coordinate can take any value, with its partner adjusting parity, so
`q` is a full-projection tree. On `[q]`, `π_{2m}` is constant (fixed by the
stem) for large `m`. Take `A = A₀ ∩ ⋃_m R_{2m}` and `i` according to that
constant. Every branch then has `A ∩ Y` or `A ∖ Y` finite. ∎

The lesson: the defence (the "yes side") needs trees that *reset* the
information carried forward, not just trees that rarely deviate. The same
pinning works for any name with finitely many states that can be reset
in a bounded number of blocks without restricting any single block
**[sketch]**.

### 2.2 The finite-path game

For continuous `f`, positive `A`, `i ∈ 2` and a node `t`, let `cost_i(t)`
be the weight of the set of `n ∈ A` whose membership in `f(y) ⊕ i` is
decided as "in" by `t`. (Here `f(y) ⊕ 0 = f(y)` and `f(y) ⊕ 1 = ω ∖ f(y)`.)
The cost of a branch is the supremum along it.

**Lemma 2.3. [proved]** KL(p, f, A₀) holds iff there are a splitting
`q ≤ p`, a node `s ∈ q`, positive `A ⊆ A₀`, `i ∈ 2` and `M < ∞` such that
`cost_i(t) ≤ M` for every `t ∈ q` extending `s`. Equivalently, KL fails iff,
for every splitting `q ≤ p`, positive `A ⊆ A₀` and `i`, every node of `q` has
extensions in `q` of arbitrarily large cost (so the set of branches with
infinite cost is dense `G_δ`, hence comeager, in every `[q]`).

*Proof.* If `q`, `s`, `M` are as stated, every branch of `q↾s` has cost
`≤ M`, which is KL. Conversely, if every branch of `q` has finite cost,
the closed sets `C_M = {y ∈ [q] : cost ≤ M}` cover `[q]`. By Baire, some
`[q↾s] ⊆ C_M`, and every `t ⊇ s` in `q` extends to a branch in `C_M`. ∎

So a kill is a winning strategy for the attacker in the following game:
in any splitting subtree, from any node, walk to a node of large cost.

**Lemma 2.4 (full projection forces many histories). [proved]** If
`q ≤ T` is splitting, then `|F_k(q↾s)| ≥ |I_{k−1}|` whenever
`k − 1 ≥ thr(s)`.

*Proof.* The projection onto block `k − 1` contains `I_{k−1}`, and nodes
of `F_k` with different `ζ_{k−1}` are different. ∎

### 2.3 History-dependent names

**Definition.** A **history name** is given by disjoint finite intervals
`R_k ⊆ [m_k, 2m_k)` with `m_k > b_k` and `w(R_k) ∈ [1/4, 1]`, and maps
`W_k : ∏_{j<k}(I_j ∪ {∗}) → P(R_k)`. It is `Y = ⋃_k W_k(ζ↾k)`. It is
continuous, since `Y ∩ R_k` depends on `x↾b_k`.

Let `N_k = |I_{k−1}|` and `P_k = ∏_{j<k}(|I_j| + 1)`. Say `W_k` is
**`N_k`-independent** if for every family `C` of `N_k` distinct histories,

    w(R_k ∖ ⋃_{c∈C} W_k(c)) ≤ 2^{2−N_k} w(R_k)   and   w(R_k ∩ ⋂_{c∈C} W_k(c)) ≤ 2^{2−N_k} w(R_k).

**Lemma 2.5a (independent maps exist in `L`). [proved]** If
`|R_k| ≥ 2^{N_k + 6} N_k log₂ P_k`, an `N_k`-independent `W_k` exists, and
we take the `<_L`-least.

*Proof.* Put each point in each `W_k(c)` independently with probability
`1/2`. For a fixed `C`, the number of points of `R_k` outside all `W(c)`,
`c ∈ C`, is `Bin(|R_k|, 2^{−N_k})`. Weights on `R_k ⊆ [m, 2m)` differ by a
factor at most 2. So weight above `2^{2−N_k} w(R_k)` needs a count above
twice the mean, which has probability at most
`exp(−2^{−N_k}|R_k|/3)` (Chernoff). The same holds for the intersection.
There are at most `P_k^{N_k}` families, and
`2 P_k^{N_k} exp(−2^{−N_k}|R_k|/3) < 1` under the size assumption. ∎

**Proposition 2.5 (the common-complement defence fails). [proved]**
Suppose `|I_k| ≥ 2 log₂ k + 2` and `W_k` are `N_k`-independent. Let
`q ≤ T` be splitting and `s ∈ q`. Put
`A_k = R_k ∖ ⋃_{c∈F_k(q↾s)} W_k(c)` (the points that no history of `q↾s`
puts into `Y`). Then `Σ_k w(A_k) < ∞`, and the same holds for the common
intersection. So the strategy "keep only old points that every branch
avoids", which is free of cost, yields only sets in `I`.

*Proof.* For `k > thr(s)`, `F_k(q↾s)` contains `N_k` distinct histories
(Lemma 2.4), and `A_k` lies in their common complement, so
`w(A_k) ≤ 2^{2−|I_{k−1}|} ≤ 1/(k−1)²`. ∎

This is where the history name differs from Example 2.1. In the parity
example a tree can collapse all histories into one state. Here every
history is a different random set, and Lemma 2.4 forbids collapsing them
below `|I_{k−1}|` histories.

## 3. Pass 3: what a defence against the history name must look like

Fix a history name as in §2.3 and suppose the defence wins:
`q ≤ T`, `s`, positive `A`, `i = 0` (the case `i = 1` is symmetric) and
`M` as in Lemma 2.3. Write `a_k = w(A ∩ R_k)`, so `Σ a_k = ∞`. Call a
history `c` **cheap at `k`** if `w(A ∩ W_k(c)) < a_k/2`, and let `d_k` be
the number of cheap nodes in `F_k(q↾s)`.

**Proposition 3.1 (counting along distinct branches). [proved]** For
every `K > thr(s)`, with `n_K = |F_K(q↾s)| ≥ |I_{K−1}|`:

    Σ_{k ≥ K} (a_k / 2) · (1 − d_k / n_K)^+ ≤ M.

*Proof.* For each node `v` of level `K` pick one branch `b_v` of `q↾s`
through `v`. These `n_K` branches differ at every level `k ≥ K`, so at
most `d_k` of them are cheap at `k`, and each of the others pays at least
`a_k/2` there. So `Σ_v cost(b_v) ≥ Σ_{k≥K} (a_k/2)(n_K − d_k)^+`, while each
`cost(b_v) ≤ M`. ∎

**[unsupported; Codex J23 item 8, 2026-12-01]** The rest of this
subsection, from "To use this" to the end of "What (∗) rules out", is
kept for the record but is **not established**. Codex gives a
countertest to the inference: include each point of each `W(c)`
independently with probability `p = 1/2 − 1/(8N)`. All `N`-independence
bounds of Lemma 2.5a hold (both `p^N` and `(1−p)^N` are below
`4·2^{−N}`), yet on a region `R = [m, 2m)` with `m` large every history
is cheap while `a_k` stays near `log 2`, and this repeats at successive
regions with `N_k → ∞`. So "`D` cheap histories force `a_k ≤ C·2^{−cD}`"
does not follow from independence and cheapness alone. There is also a
scope gap from `D ≤ N_k` to the unrestricted `d_k ≤ b_k`. The countertest
does not identify the particular least `W_k` or give a winning defence;
it only shows the inference is missing. Nothing else in this note, in
Theorem 1.2, or in `KILLER-HUNT.md` uses (∗).

To use this, link `d_k` to `a_k`. **[sketch, unsupported]** A variant of Lemma 2.5a
(Chernoff plus a union bound over the candidate sets `A ∩ R_k` with many
points) gives: if `D ≤ N_k` histories are all cheap for `A ∩ R_k`, then
`a_k ≤ C·2^{−cD}` for absolute constants `c, C > 0`, except on levels
where `A ∩ R_k` has so few points that their total weight is summable.
Write `b_k = (1/c) log₂(C/a_k)`, so `d_k ≤ b_k`. With
`τ_K = C·2^{−c|I_{K−1}|/2}`, Prop 3.1 then gives, for every `K > thr(s)`:

    Σ_{k ≥ K, a_k ≥ τ_K} a_k ≤ 4M.                                  (∗)

**What (∗) rules out, and what it does not.** If the blocks grow fast,
say `|I_K| ≥ K`, then (∗) fails for every `A` whose weight grows at least
like `Σ_{k≤X} a_k ≳ log log X`. For example `a_k ≈ 1/(k log k)`: the
window `[K, 1/τ_K]` alone carries weight about `log K`. So against the
history name, the defence could win only with super-slowly divergent
old sets *(unsupported: depends on (∗))*. Sequences diverging like `ε · log* X` satisfy (∗), so (∗) is
not a contradiction in general. A defence would combine such an `A` with
a "lazy" tree. Its nodes branch rarely, so the attacker's walk from its
current node may meet few fresh histories before the next long stretch.
We could not show that such a defence exists, nor that the attacker can
always beat it.

**Remark 3.2. [source + inference]** Schilhan's Lemma 2.6 gives, below
any condition, a splitting subtree whose distinct branches are mutually
Cohen over a countable model containing the name. By Lemma 2.3 the
attacker needs every node to have high-cost extensions. Mutual genericity
does not supply this by itself (a single Cohen branch has infinite cost
only if the high-cost set is comeager, which is what we want to prove).
It may still be the right tool for the finite-path game.

## 4. Relation to Conjecture 11 and Schilhan's Question 7.1

- A yes to KL (densely below `T`, for all names and sets) refutes **local**
  Conjecture 11 at `a = 0` and answers the splitting test negatively
  (Theorem 1.2(a), Remark 1.3). It does not touch boldface Conjecture 11.
- A single failure of KL kills every summable twist that contains the
  relevant set, below a condition (Theorem 1.2(b)). The history name is
  the only remaining candidate we have for such a failure.
- *[Correction 2026-12-01: Question 7.1 is answered in print, Schilhan,
  J. Symb. Logic 87 (2022) Thm 1.3, and the one-real case is on his 2020
  seminar slides; see [NAMEABLE-ULTRAFILTERS-SYNTHESIS.md](NAMEABLE-ULTRAFILTERS-SYNTHESIS.md). The KL question below
  was answered yes by PR #109.]*
- For Schilhan's Question 7.1 (a `Π¹₁` ultrafilter base with `𝔲 > ℵ₁`), the
  summable-twist route would need an iteration as well. One step of `SP`
  is the necessary first test, and it is still open. Schilhan also says
  that P-points exist in the `ω₂`-iteration of `SP` (statement read; no
  proof given there). That is about P-points of the final model, not
  about old ultrafilters surviving modulo `I`.

## 5. Status

| item | status |
|---|---|
| Lemma 1.1: below `T`, `SP` = full-projection trees on zero positions | proved |
| Thm 1.2: KL dichotomy (survival via `CH` recursion / sharp kill) | proved (idealized-forcing step from source); lightface `Δ¹₂` with the convention after the proof (Codex J23 items 2–3) |
| Remark 1.3: a yes refutes *local* Conj 11, not boldface | proved |
| Prop 1.4: block-local and group-local names satisfy KL at `T↾s` | proved |
| Cor 1.5: zero-position killers all fail | proved |
| Block-local names below arbitrary `p ≤ T` | **open** |
| Ex 2.1 / Prop 2.2: parity defeats one-deviation trees; pinning repairs | proved |
| Lemma 2.3: KL ⇔ bounded cost below a node (finite-path game) | proved |
| Lemma 2.4: ≥ `|I_{k−1}|` histories at level `k` | proved |
| Lemma 2.5a / Prop 2.5: history names defeat the common-complement defence | proved |
| Prop 3.1: counting inequality along distinct branches | proved |
| (∗): winning defences need super-slowly divergent `A` | **unsupported** (Codex J23 item 8: the `d_k`–`a_k` link does not follow from independence; countertest) |
| KL for the history name (super-slow `A`, lazy trees) | **open**, the new target |
| Survival modulo `I` after `SP` below `T` | **open** here; proved in PR #109 (Cor 4, refereed J33) |

## Sources

- D. Schilhan, *Some combinatorial properties of splitting trees*, arXiv
  2106.07511. Full text read through a fetch on 2026-11-30 (PDF-to-text,
  short quotes and paraphrase): Defs 1.1–1.2, Thm 1.3 (Spinas), the
  idealized-forcing remark citing Zapletal Prop 2.1.6, continuous reading
  and minimality as cited facts, Lemma 2.6, Thm 2.8, §4 remark on
  P-points in the iteration. References [9], [14], [16] were not read.
- PR #76 (`SPLITTING-REAL-AND-ULTRAFILTERS.md`): Theorem 7, Prop 5.
- PR #77 (`SPLITTING-FORCING-AND-ULTRAFILTERS.md`): Lemma 1.1, Prop 2.4,
  Props 3.3–3.4.
