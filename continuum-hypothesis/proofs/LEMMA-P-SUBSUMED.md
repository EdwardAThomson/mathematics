# Lemma P: where it holds, where it fails, and why it is no longer needed

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-12-01. Follow-up to `KEY-LEMMA-ALL-NAMES.md` (PR #99, §4.1:
Lemma 4.1, Lemma P sketch, Example 4.2). Cross-checks the steering proof
in `KILLER-HUNT.md` (PR #109, Theorems J and 3) and its write-up in
`UNIFORM-KEY-LEMMA.md` (PR #108, §4). Checklist:
`LEMMA-P-SUBSUMED-CHECKLIST.md` (frozen, three passes). Codex row: J34.

## Plain-language summary

PR #99 proved the key lemma (KL) only at the product conditions `T↾s`.
To reach every condition it proposed Lemma P: below every condition there
is a smaller one that "looks like a product" after a change of
coordinates. Then any name on that condition becomes a name on a product.
This thread was asked to prove Lemma P.

1. **Lemma P holds when the links between blocks are finite.** If a
   condition only ties blocks together in finite clusters (like the
   parity pairs `{j, 2j}` of PR #99 Example 4.2), then it has a product
   change of coordinates. The "lag" in Example 4.2 is not a problem: each
   pair `{j, 2j}` becomes one coordinate (Theorem P1).
2. **The coordinate method cannot work in general.** Take the condition
   "no two neighbouring blocks both contain a zero". It has no lag at all,
   but its links form one infinite chain. No change of coordinates in
   which each coordinate controls its own blocks can work below it
   (Theorem P2). Any change of coordinates at all would need a strange
   structure that we describe but could not rule out (Prop P3).
3. **It does not matter any more.** While this thread ran, the parallel
   killer-hunt thread (PR #109) proved KL for every name below **every**
   condition directly. Its proof never changes coordinates. Each node gets
   its own default continuation (the leftmost branch through it), and
   each node is steered separately. We checked that proof line by line,
   and also on the chain condition of item 2, where the coordinate method
   fails. We found no gap. So Lemma P is **not needed**, and item 2 shows
   that the direct route was the right one.

**Verdict.** Lemma P is subsumed by PR #109 Theorem 3 (checked here,
§3). As a statement it is proved for finitely linked conditions and fails
for the coordinate method on chained conditions. Its truth in the
original weak form stays open, but nothing depends on it now. Everything
is **[paper]**: checked by its author only.

Tags: **proved** (self-checked only), **sketch**, **source**, **open**.

## 0. Set-up

As in PR #99 §0. Blocks `I_j`, `X_j = I_j ∪ {∗}`, `|X_j| ≥ 4`, `Σ 1/b_j < ∞`.
So `sup_j |I_j| = ∞` (if `|I_j| ≤ C` then `b_j ≤ b_0 + Cj`). `[T] ≅ ∏_j X_j`,
and a subtree of `T` is splitting iff above every node, for all but
finitely many `j`, the projection onto block `j` contains `I_j` (PR #85
Lemma 1.1). A subtree `r` of a product `∏_m Y_m` of finite sets is
**full** if above every node all but finitely many coordinates take every
value.

**Weak product-likeness.** PR #99 asked for a homeomorphism. Lemma 4.1
only needs less. Call `p ≤ T` **product-like** if there are finite sets
`Y_m` and a continuous `Φ : ∏_m Y_m → [p]` such that for every full `r`,
`Φ[[r]]` contains the branches of a splitting tree.

**Lemma 4.1′. [proved]** If `p` is product-like via `Φ` and KL holds for
every continuous name on `∏ Y_m`, then KL(p, f, A₀) for every `f`, `A₀`.
*Proof.* As PR #99 Lemma 4.1. KL for `f∘Φ` gives a full `r`, `A`, `i`. Let
`[q] ⊆ Φ[[r]]` be splitting. Each `y ∈ [q]` is `Φ(x)` with `x ∈ [r]`, so
`f(y) = (f∘Φ)(x)` has the required property. ∎

## 1. Pass 1: finitely linked conditions

**Definition.** A **scattered grouped product** below `T↾s` (stem fixing
blocks `< σ`) is a partition of `[σ, ∞)` into finite nonempty sets
`C_0, C_1, …` (not necessarily intervals), with sets
`W_k ⊆ ∏_{j∈C_k} X_j` whose projection onto each `j ∈ C_k` contains
`I_j`. Its branches are `{y ∈ [T↾s] : y↾C_k ∈ W_k for all k}`.

**Theorem P1. [proved]** Every scattered grouped product `q` is a
splitting tree and is product-like.

*Proof.* *Splitting.* A node `u` fixes the blocks `< L`. At most `L` of the
`C_k` meet `[0, L)`, and they are finite. Every block `j` in a component
with `min C_k ≥ L` takes every value of `I_j` above `u`: choose
`w ∈ W_k` with `w_j = v`, keep `u`'s branch elsewhere.

*Coordinates.* Let `Y_k = {(j, v) : j ∈ C_k, v ∈ I_j}` (pad with dummy
values if fewer than 4). Choose `w_k(j, v) ∈ W_k` with value `v` at `j`, and
put `Φ(x)↾C_k = w_k(x_k)`. `Φ` is continuous, since block `j` reads only
coordinate `k(j)`. Let `r` be full, and let `u′` be a node of the tree of
`Φ[[r]]`, say `u′ ⊆ Φ(x)↾L` with `x ∈ [r]`. `Φ(x)↾L` depends only on
`a = x↾N` for some `N`. Above `a`, all coordinates `≥ M′` take every value
in `r`. For a block `j` with `k(j) ≥ max(N, M′)` and `v ∈ I_j`, some
`x′ ∈ [r]` through `a` has `x′_{k(j)} = (j, v)`, so `Φ(x′) ⊇ u′` and
`Φ(x′)_j = v`. All but finitely many blocks are of this kind. `Φ[[r]]` is
closed, so it is the body of its tree, which is splitting. ∎

**Corollary P1′ (Example 4.2). [proved]** PR #99 Example 4.2,
`p = {ζ_{2j} ≡ ζ_j (mod 2) for odd j}`, is a scattered grouped product.
Components: `{j, 2j}` for odd `j`; singletons `{k}` for `k` divisible by 4.
(Every block is odd, twice an odd number, or divisible by 4.)
`W_{j,2j}` = the pairs of equal parity, which project onto both blocks
since each block has at least two values of each parity. So `p`, and
`p↾t` for each `t`, is product-like.

The lag `thr(t) ≈ 2|t|` of Example 4.2 does no harm, because the pair
`{j, 2j}` is one coordinate. That is what PR #99's "inherited obligations"
were reaching for. The general form is a batch construction: coordinate
`m` owns a finite batch `S_m` of blocks, and its value `(j, v)` sets block
`j` to `v` and fills in the rest of the batch from the current state. It
works whenever the batches can be chosen closed under the links. That
property is called *finite closure* in the checklist. We do not write it
out, because §2 shows that it fails for some conditions, and §3 shows
that we no longer need it.

**Remark P1″ (the PR #99 sketch). [proved]** The sketch identifies the
set `Z(t)` of extensions of each node `t` with `Y_m` in a way that depends
on `t`. That is not enough even for `p = T`. A full `r` may choose `x_m`
as a function of `x↾m` (one coordinate per node can be pinned). If the
index that gives value `v` at block `j` differs from node to node, `r` can
avoid it at every node and still be full. So the identification has to be
**uniform**: one index per pair `(j, v)`, as in Theorem P1.

## 2. Pass 2: the chain obstruction

**Definition.** `p_iso = {y ∈ [T] : no two neighbouring blocks j, j+1
both have ζ ≠ ∗}`. "The zeros of the generic real sit in isolated blocks."

**Lemma 2.1. [proved]** `p_iso` is a splitting tree, and above a node
fixing the blocks `< k`, every block `≥ k + 2` takes every value.
*Proof.* Put `v` at block `j ≥ k+2`, and `∗` at every other free block. ∎

So `p_iso` has almost no lag (`thr(t) ≤ |t| + 2`), unlike Example 4.2.

**Uniform forcing.** Say that `Φ : ∏ Y_m → [p]` **forces `(j, v)` by `(c, y)`**
if `Φ(x)_j = v` for every `x` with `x_c = y`. Say `Φ` has **uniform forcing**
if for all but finitely many blocks `j`, every `(j, v)` with `v ∈ I_j` is
forced by some `(c, y)`. Theorem P1's `Φ` has uniform forcing, and so does
every batch construction of the kind sketched after Corollary P1′.

**Theorem P2. [proved]** No continuous `Φ : ∏ Y_m → [p_iso]` has uniform
forcing. So no subtree of `p_iso` is a scattered grouped product, and no
batch construction works below `p_iso`.

*Proof.* Let `(j, v)` be forced by `(c, y)` and `(j+1, u)` by `(c′, y′)`,
with `v ∈ I_j`, `u ∈ I_{j+1}`. If `c ≠ c′`, take `x` with `x_c = y` and
`x_{c′} = y′`. Then `Φ(x)` has zeros in blocks `j` and `j+1`, so
`Φ(x) ∉ [p_iso]`. So `c = c′`. For large `j` this holds for all `v` and `u`,
so one coordinate `c` forces every `(j, v)` with `j ≥ J`. Two values of
the same block need two values of `x_c`, so `|Y_c| ≥ |I_j|` for every
`j ≥ J`. That contradicts `sup |I_j| = ∞`. ∎

The same holds below every node of `p_iso` and for every subtree of it,
since the proof only uses the neighbour constraint.

**Prop P3 (what a change of coordinates would need). [proved]** Suppose
`Φ : ∏ Y_m → [p_iso]` makes `p_iso` product-like (weak sense). For a node
`b` of `∏ Y_m` (a "prefix"), say that `(j, v)` is **forced over `b`** if some
`(c, y)` with `c ≥ |b|` has `Φ(x)_j = v` for every `x ⊇ b` with `x_c = y`.

(a) *(Cov)* For every prefix `b`, `Φ[[b]]` takes every value at all but
finitely many blocks. So each `(c, y)` forces only finitely many blocks
over `b`.

(b) *(D)* For every prefix `a` there is `M` such that for all large `j` and
all `v ∈ I_j`, `(j, v)` is forced over some `b ⊇ a` of length `M`.

(c) *(Pinching)* Over a prefix `b`, call a block `g` **pinched** if its
neighbours `g−1` and `g+1` are forced over `b` with different
coordinates. Then no value at `g` is forced over any extension of `b`
whose length stays below those coordinates. Every prefix has only
finitely many pinched blocks. More strongly, for every prefix and every
`K`, only finitely many gaps between differently-labelled forced runs
have length `≤ K`.

*Proof.* (a) The full tree that fixes `b` and is free above it maps into
`Φ[[b]]`, which must contain a splitting body. A `(c, y)` forcing
infinitely many blocks would give a prefix `b⌢…⌢y` whose image is
constant on infinitely many blocks.

(b) If (b) fails at `a`, build windows `[M_k, M_{k+1})` of coordinates and
pairs `(j_k, v_k)` with `(j_k, v_k)` forced over no `b ⊇ a` of length `M_k`.
Above each such `b`, let the window take the values `z` with
`Φ(b⌢z⌢…)_{j_k} ≠ v_k`. Not being forced means that every coordinate of
the window still takes every value. The resulting `r` is full. Every
branch of `Φ[[r]]` has a `1` at each of the infinitely many positions
`v_k` (no zero there), so no splitting tree fits inside.

(c) The pinching claim is Theorem P2's conflict, relative to `b`, plus
inheritance: a forcing `(c, y)` over `b` stays a forcing over longer
prefixes while their length is `≤ c`. For the gap claim, take such a gap
and the middle block `μ`. By (b), `μ` is forced over some extension `b′`,
by some coordinate `e`. Since `e` differs from the label on at least one
side, `b′` has a differently-labelled gap of at most half the length
inside one side. By pigeonhole over the finitely many `b′`, infinitely
many of the halved gaps sit over one `b′`. After `⌈log₂ K⌉ + 1` rounds we
reach one prefix with infinitely many pinched blocks, which contradicts
(b) at that prefix. ∎

So a change of coordinates for `p_iso` would need forced regions whose
gaps grow without bound at every prefix, and that are filled in from
both ends at deeper prefixes. We could not build one or rule one out.
**Question P (open, now moot):** is `p_iso` product-like in the weak
sense?

## 3. Pass 3: the steering proof makes Lemma P unnecessary

PR #109 (`KILLER-HUNT.md`, Theorems J and 3) proves KL(p, f, A₀) for every
splitting `p ≤ T`. PR #108 (`UNIFORM-KEY-LEMMA.md` §4) rewrites and checks
it. We checked the PR #109 text independently, step by step, and then
on `p_iso`.

**Check of Theorem J (steering). [proved, independent check]**

- *Recursion.* `θ_t = max thr_p` over the finite set `F_{k_t}(p)`. Calling
  the hypothesis with `K = max(k_t, θ_t)` makes every block of step
  `t + 1` free above every node at level `k_t`. `E_t` sends each node of
  `F_{k_t}(p)` to `E` of its least extension at level `K`. It is defined on
  all of `F_{k_t}(p)`, including nodes reached by free steps. All choices
  are made in `L`.
- *Protection.* A non-free step `t` puts the branch through some `E(w′)`,
  and (Steer) is a statement about every branch of `p↾E(w′)`. It uses no
  product structure and no default shared between nodes.
- *Splitting.* For `u ∈ q` and a block `j` in step `t + 1`, where steps `t`
  and `t + 1` lie in classes after `u`'s, the branch goes: through `u`
  along a branch of `q`, then canonical to level `k_t`, then along a branch
  `y′` of `p` with `ζ_j = v` (it exists since `j ≥ θ_t`), then canonical
  again. That makes two free steps (`t`, `t+1`) in classes `u` has not
  touched, which is allowed. The rule "two free steps per class" is
  exactly what makes this work. With one, a step into `y′` could not be
  followed by a return to the canonical paths.
- *Cost and size.* The `G_t` are disjoint, since their `ℓ`-ranges are
  disjoint. Each class adds weight `≥ 1` and costs a branch at most
  `2 · 2δ_c`. So `A = ⋃ G_t` is positive and every branch has cost `< 8`.

**Check of Theorem 3 (every condition). [proved, independent check]**

- `d(c)` = the leftmost branch of `p` through `c` is definable from the code
  of `p`. `ℓ = ℓ_p`, so a branch `y ∈ [p]` that agrees with `d(c)` up to
  `ℓ(n)` has `f(y)(n) = f(d(c))(n) = t_k(c)`.
- The types `t_k : F_k(p) → 2` are fixed in advance by pigeonhole. If
  `A₀ ∩ {ℓ > k}` were not positive, (R1) relative to `p` would already give
  KL. The case split (a)/(b) is an exact negation.
- Case (a): `E(w) = d(e(w))↾K′` is a node of `p` at level `K′` above `w`, and
  every branch through it reads `t_k(e(w)) = 0` on `G ⊆ B(k)`. Case (b): one
  node `w₀` serves infinitely many `k`. Below `p↾w₀` every extension `e` at
  those levels has `t_k(e) = 1`, and `d(e)` stays in `p↾w₀`. Theorem J
  applies below `p↾w₀`, and KL(p↾w₀) gives KL(p).
- The conclusion is exactly the hypothesis of PR #85 Theorem 1.2(a): KL for
  all `q ≤ T`, all continuous `f` on `[q]`, all positive `A₀`.

**Test on `p_iso`. [proved]** Where the coordinate method fails
(Theorem P2), steering has nothing to break. `F_k(p_iso)` is finite, the
leftmost branch through `c` is `c` followed by the least values allowed
(it may start with `∗`), and `thr ≤ |t| + 2`, so `θ_t ≤ k_t + 2`. A free step
from `z` to a branch `y′` with a zero at `j`, and the return to the
canonical path `E_{t+2}(y′↾k_{t+2})`, are both moves inside `p_iso`. No
step ever combines values chosen at different places, which is what
broke uniform forcing.

**Conclusion. [proved, given PR #109 Theorem 3]** Lemma P is not needed
for PR #85 Theorem 1.2(a). PR #99 Lemma 4.1, Lemma P and Prop 4.3 are
superseded. Theorem P1 and Theorem P2 remain as facts about the
structure of `SP` below `T`: product-like on finitely linked conditions,
and not reachable by any uniform change of coordinates on chained ones.

**Credit.** The steering argument is from PR #109 (killer-hunt thread).
Theorems P1, P2 and Prop P3 are from this thread.

## Status

| item | status |
|---|---|
| Lemma 4.1′ (weak product-likeness suffices) | proved |
| **Theorem P1**: scattered grouped products are splitting and product-like | **proved** |
| Cor P1′: Example 4.2 is a scattered grouped product | proved |
| Remark P1″: the PR #99 sketch needs a uniform identification | proved |
| Lemma 2.1: `p_iso` is splitting, lag ≤ 2 | proved |
| **Theorem P2**: no uniform forcing below `p_iso` | **proved** |
| Prop P3: (Cov), (D) necessary; pinching; gap growth | proved |
| Question P: is `p_iso` product-like in the weak sense? | open (moot) |
| PR #109 Theorems J and 3: independent check | **no gap found** |
| Lemma P needed for PR #85 Thm 1.2(a)? | **no** (subsumed by PR #109 Thm 3) |

## Sources

- PR #99 `KEY-LEMMA-ALL-NAMES.md` §4 (branch `claude/project-thread-2ikp0h`).
- PR #109 `KILLER-HUNT.md` §§0–3 (branch `claude/project-thread-96q5qk`).
- PR #108 `UNIFORM-KEY-LEMMA.md` §4 (branch `claude/project-thread-dg39vu`),
  read for its framing; the check in §3 above was done on the PR #109 text.
- PR #85 Lemma 1.1, Theorem 1.2. No outside sources.
