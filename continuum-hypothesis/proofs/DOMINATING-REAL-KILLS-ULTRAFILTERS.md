# One dominating real kills every nameable ultrafilter

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Status checklist: DOMINATING-REAL-KILLS-ULTRAFILTERS-CHECKLIST.md.
Follow-up 1 of `LAVER-COMPLEMENTATION.md` (PR #64). Written 2026-11-30,
three passes.

Tags as in the earlier notes: **[paper]** argued here, self-checked only;
**[source]** statement read in the named source on 2026-11-30;
**[classical]** standard, recalled and not re-read; **[open]**.

## 0. In plain language

PR #64 showed that a real which is *Laver-generic* over `L[a]` kills every
`Δ¹₂(a)` ultrafilter. Its "dominating" form (Cor 4) needed a real
dominating *every* `L[a]` at once, and it went through Brendle–Löwe and an
unread paper of Spinas. The question left open was whether **one** real
that merely dominates `L[a]` is already enough.

**It is (Theorem 3).** If some real eventually dominates every real of
`L[a]`, there is no `Δ¹₂(a)` nonprincipal ultrafilter, so no numerosity
named with parameter `a`. Equivalently: a nameable ultrafilter with
parameter `a` forces the reals of `L[a]` to stay unbounded.

The proof has three parts.

1. **A dichotomy for analytic sets (Theorem 1).** Every analytic set of
   reals either contains all branches of a Laver tree, or is "dominated
   along itself": there is one function `g` on finite sequences such that
   every member `x` has `x(n) ≤ g(x↾n)` for infinitely many `n`. The work
   is in the hidden witnesses of an analytic set; they are handled by
   letting the witness grow more slowly than the real (Miller's trick).
2. **Covering by ω₁ pieces (Theorem 3, main case).** When `L[a]` computes
   `ω₁` correctly, the set `F⁻¹(U)` from PR #64 and its complement split
   into `ω₁` analytic pieces, all coded in `L[a]`. If no piece held a
   Laver tree, each would be dominated along itself by a `g` in `L[a]`,
   the dominating real would beat all those `g` at once, and the pieces
   could not cover every real. So some piece holds a Laver tree, which
   PR #64's Lemma 1 forbids.
3. **The other case is easier.** If `L[a]` has only countably many reals,
   some real is Cohen over `L[a]`, and a Cohen real already kills the
   ultrafilter (Proposition 4).

So Cor 4 of PR #64 becomes local and self-contained: the Spinas 1994
dependency is gone. The same argument gives a lightface local version of
Brendle–Löwe's "dominating ⇒ Laver-measurable" direction (Proposition 5).

## 1. Pass 1: the analytic Laver dichotomy

Notation. `[s]` is the set of `x ∈ ω^ω` extending `s ∈ ω^{<ω}`. A
**Laver tree with stem `s`** is a tree whose nodes above `s` all have
infinitely many successors. For `g : ω^{<ω} → ω` put

```
D_g = {x : x(n) ≤ g(x↾n) for infinitely many n}.
```

Call `X ⊆ ω^ω` **dominated along itself** if `X ⊆ D_g` for some `g`.

**Lemma 0. [paper]** (a) No `D_g` contains the body of a Laver tree.
(b) The sets dominated along themselves form a σ-ideal. (c) If `g ≤ h`
at all but finitely many nodes, then `D_g ⊆ D_h`.

*Proof.* (a) In a Laver tree, choose each value above the stem larger than
`g` of the node so far. (b) Given `X_i ⊆ D_{g_i}`, put `g(u) = max_{i ≤
|u|} g_i(u)`. If `x(n) ≤ g_i(x↾n)` infinitely often, then `x(n) ≤ g(x↾n)`
for those `n ≥ i`. (c) The finitely many exceptional nodes have bounded
length, so along any `x` only finitely many `n` hit one. ∎

For a fixed stem `s`, call `σ : ω^{<ω} → ω` a **blocking rule at `s`**
for `X` if no `x ⊇ s` with `x(n) > σ(x↾n)` for all `n ≥ |s|` lies in `X`.
(The set of such `x` is the body of a Hechler tree with root `s`.) Write
`P(s, X)` for "no blocking rule at `s` exists for `X`".

**Theorem 1 (analytic Laver dichotomy). [paper; matches a source]** Let
`A = p[T]` for a tree `T` on `ω × ω`. Then either some Laver tree `R`
has `[R] ⊆ A`, or `A` is dominated along itself. This is provable in
ZF + countable choice for families of functions `ω^{<ω} → ω`.

This is Miller's Theorem 3 in *Hechler and Laver trees* (arXiv 1204.5198),
"either there exists a Hechler tree H with [H]∩A = ∅ or there exists a
Laver tree L with [L] ⊆ A" **[source: statement read through a fetch
2026-11-30]**, plus the bookkeeping of Lemma 0. Miller's write-up asserts
its last step briefly. The proof below is written out in full.

*Proof.* For `s, t` with `|t| ≤ |s|` let

```
A_{s,t} = {x ⊇ s : ∃y ⊇ t, (x, y) ∈ [T]}.
```

So `A_{∅,∅} = A`, `A_{s,t} ∩ [s⌢n] = A_{s⌢n,t}`, and `A_{s,t} = ⋃_m
A_{s,t⌢m}` when `|t| < |s|`. Write `P(s,t)` for `P(s, A_{s,t})`.

*Step 1 (branching, labels fixed).* If `P(s,t)`, then `P(s⌢n, t)` for
infinitely many `n`. Otherwise there is `N` and, for each `n > N`, a
blocking rule `σ_n` at `s⌢n` for `A_{s⌢n,t}`. Let `σ(s) = N` and `σ(u) =
σ_n(u)` for `u ⊇ s⌢n`, `n > N`. An `x ⊇ s` obeying `σ` has `x(|s|) = n >
N` and then obeys `σ_n`, so `x ∉ A_{s⌢n,t}`, so `x ∉ A_{s,t}`. Thus `σ`
blocks `A_{s,t}` at `s`, contradicting `P(s,t)`.

*Step 2 (labels grow, with a rank).* Suppose `P(s,t)` with `|t| < |s|`.
Let `E_0 = {r ⊇ s : ∃m P(r, t⌢m)}`, `E_{β+1} = E_β ∪ {r ⊇ s : r⌢n ∈ E_β
for infinitely many n}`, and unions at limits. Claim: `s ∈ E_β` for some
`β`.

If not, let `K` be the nodes above `s` in no `E_β`, and `β*` the stage
where the `E_β` stop growing. Every `r ∈ K` has only finitely many
children outside `K` (else `r ∈ E_{β*+1}`), say all below `κ(r)`. Every
`r ∈ K` is outside `E_0`, so for each `m` there is a blocking rule
`σ_{r,m}` at `r` for `A_{r,t⌢m}`. Put

```
σ(u) = max( κ(u), max{ σ_{r, |r|−|s|}(u) : s ⊆ r ⊆ u, r ∈ K } )   for u ∈ K,
σ(u) = 0                                                          for u ∉ K,
```

a finite maximum, since `u` has finitely many prefixes. (Codex J17 item 6:
`κ` and the `σ_{r,m}` are only defined on `K`, so `σ` is made total by
setting it to `0` off `K`, which includes every node off the cone above
`s`; each blocker `σ_{r,m}` is extended arbitrarily, say by `0`, away from
its own cone `[r]`. The values off `K` are never consulted: the induction
below shows every prefix `x↾k`, `k ≥ |s|`, of an `x` obeying `σ` is in
`K`. `K` itself need not be prefix closed as a set of nodes; only the
prefixes along compliant branches are needed.) Let `x ⊇ s` obey `σ` from `|s|` on. Then every
`x↾k` (`k ≥ |s|`) lies in `K`, by induction using `κ`. Fix `m` and let `r =
x↾(|s|+m) ∈ K`. Then `x` obeys `σ_{r,m}` from `|r|` on, so `x ∉ A_{r,t⌢m}
= A_{s,t⌢m} ∩ [r]`, so `x ∉ A_{s,t⌢m}`. This holds for every `m`, so `x ∉
A_{s,t}`. So `σ` blocks `A_{s,t}` at `s`, contradicting `P(s,t)`.

So `s` has an ordinal rank. Unfolding the ranks gives a well-founded tree
`W(s,t)` above `s`: a node in `E_0` is a leaf `r`, and we fix `m_r` with
`P(r, t⌢m_r)`; any other node of rank `β+1` keeps infinitely many
children of rank `≤ β`. Every non-leaf of `W(s,t)` has infinitely many
successors, and every branch of it ends at a leaf after finitely many
steps. To make the unfolding canonical (Codex J17 item 6), keep
*every* child of rank `≤ β`, and take `m_r` to be the least `m` with
`P(r, t⌢m)`; then the only choice used is the countable family of
blocking rules above.

*Step 3 (building the Laver tree).* Suppose `P(s₀, ∅)` for some `s₀`.
Build trees `R_0 ⊆ R_1 ⊆ …` with labelled leaves. `R_0` is `{s₀}` and its
initial segments, with leaf `s₀` labelled `t = ∅`. Given a leaf `r` of
`R_k` labelled `t` with `P(r, t)` and `|t| ≤ |r|`:
by Step 1 pick infinitely many `n` with `P(r⌢n, t)`, and above each
`r⌢n` graft `W(r⌢n, t)`, labelling its leaves `r'` by `t⌢m_{r'}`. (Here
`|t| < |r⌢n|`, so Step 2 applies.) Let `R = ⋃_k R_k`.

Every node of `R` above `s₀` is either an inner node of some grafted
`W`, which has infinitely many successors, or a leaf of some `R_k`, which
gets infinitely many successors from Step 1 at stage `k+1`. So `R` is a
Laver tree with stem `s₀`. Each stage adds at least one coordinate to
the real and exactly one to the label, so labels never outrun reals:
`|t| ≤ |r|` at every leaf.

Let `x ∈ [R]`. Each branch of each `W` is finite, so `x` passes through
leaves `r_0 ⊊ r_1 ⊊ …`, one per stage, with labels `t_0 ⊊ t_1 ⊊ …`,
`|t_k| = k`. `P(r_k, t_k)` implies `A_{r_k,t_k} ≠ ∅` (a Hechler body is
nonempty), so some `(x', y') ∈ [T]` has `x' ⊇ r_k`, `y' ⊇ t_k`. Hence
`(x↾k, t_k) = (r_k↾k, t_k) ∈ T`. With `y = ⋃_k t_k` this gives `(x, y)
∈ [T]`, so `x ∈ A`. So `[R] ⊆ A`.

*Step 4 (the other side).* Suppose instead `P(s, ∅)` fails for every
`s`: each `s` has a blocking rule `σ_s` at `s` for `A ∩ [s]`. Let `g(u) =
max_{s ⊆ u} σ_s(u)`. If `x ∉ D_g`, there is `k` with `x(n) > g(x↾n) ≥
σ_{x↾k}(x↾n)` for all `n ≥ k`, so `x` obeys the blocking rule at `x↾k`,
so `x ∉ A`. Thus `A ⊆ D_g`. ∎

The labels were the hard part. A rank on pairs `(s, t)` with labels
growing as fast as the real gives a bound `g(s, t)` that depends on the
label, which is useless (§3, remark (i)). Letting the label lag, and
quantifying over all labels inside `A_{s,t}`, is what removes the
dependence.

**Absoluteness. [paper]** For a tree `T` in an inner model `M`, the two
outcomes go up from `M` to `V`. "`[R] ⊆ p[T]`" is `Π¹₂` in codes, so
Shoenfield-absolute. (In fact the labels of Step 3 witness it directly.)
"`p[T] ⊆ D_g`" is `Π¹₁`.

## 2. Pass 2: one dominating real

**Classical facts used.** (Sh) Shoenfield absoluteness and the Shoenfield
tree: for a `Σ¹₂(a)` formula `ψ` there is a tree `T_ψ ∈ L[a]` on `ω × κ`,
for any uncountable `κ` of `L[a]`, such that in any model `N ⊇ L[a]`,
`p[T_ψ] ⊆ {y : ψ(y)}`, with equality when `κ ≥ ω₁^N`. (C) Cohen forcing
is ccc, and for an analytic `B` coded in `M`, `s ⊩_M ċ ∈ B` iff `B` is
comeagre in `[s]` in `M` (analytic sets have the Baire property).
(A) PR #63 Thm A and PR #64 Thm 2 step 1: "`φ` defines a nonprincipal
ultrafilter" is `Π¹₃(a)`, so it holds in every inner model containing
`a`.

`F` is PR #64's interval coding, and by PR #64 Lemma 1 **no Laver tree
has its whole body inside `F⁻¹(U)` or inside its complement**, for any
nonprincipal ultrafilter `U`.

**Lemma 2 (covering). [paper]** Let `M` be an inner model with `ω₁^M =
ω₁`, and let `A ⊆ ω^ω` be such that both `A` and `ω^ω ∖ A` are `Σ¹₂(a)`
with `a ∈ M`. If some real `d` dominates `ω^ω ∩ M`, then a Laver tree
`R ∈ M` has `[R] ⊆ A` or `[R] ∩ A = ∅`.

*Proof.* Let `T, T' ∈ M` be the Shoenfield trees on `ω × ω₁` of `A` and
its complement (κ = `ω₁^M = ω₁`). By (Sh), `p[T] = A` and `p[T'] =
ω^ω ∖ A` in `V`. A witness in `ω₁^ω` has countable range, so

```
ω^ω = ⋃_{α<ω₁} ( p[T↾α] ∪ p[T'↾α] ).
```

For `α < ω₁ = ω₁^M`, `T↾α` is countable in `M`, so `p[T↾α]` is an
analytic set coded in `M`, and so is `p[T'↾α]`. Apply Theorem 1 inside
`M` to each piece. If some piece contains a Laver body in `M`, that
containment holds in `V` too (absoluteness remark), and the piece is
inside `A` or inside its complement. Done.

Otherwise every piece `p[T↾α]` is contained in some `D_{g_α}` with `g_α
∈ M`, and likewise every `p[T'↾α]` in some `D_{g'_α}`. These inclusions
also hold in `V` (`Π¹₁`). Code nodes by numbers and let `ĝ(u) =
d(⌜u⌝)`. Then `ĝ` dominates each `g_α` and `g'_α` at all but finitely
many nodes, so by Lemma 0(c) every piece is inside `D_ĝ`. So `ω^ω ⊆ D_ĝ`.
But `x(n) = ĝ(x↾n) + 1` defines a real outside `D_ĝ`. Contradiction. ∎

**Theorem 3 (one dominating real suffices). [paper]** If some real
dominates `ω^ω ∩ L[a]`, there is no `Δ¹₂(a)` nonprincipal ultrafilter on
`ω`. Equivalently: if `U` is a `Δ¹₂(a)` nonprincipal ultrafilter, then
`ω^ω ∩ L[a]` is unbounded in `V` (in particular `ω₁^{L[a]} = ω₁`).

*Proof.* Let `φ(X, a)` be `Σ¹₂` and define a nonprincipal ultrafilter
`U`. Then `A = F⁻¹(U) = {x : φ(F(x))}` and its complement `{x : φ(ω ∖
F(x))}` are both `Σ¹₂(a)`.

*Case `ω₁^{L[a]} = ω₁`.* Lemma 2 with `M = L[a]` gives a Laver tree whose
body is inside `A` or inside its complement. PR #64 Lemma 1 forbids both.

*Case `ω₁^{L[a]} < ω₁`.* Then Proposition 4 below applies. ∎

**Proposition 4 (the small case). [paper, classical ingredients]** If
`ω₁^{L[a]} < ω₁`, then some real is Cohen-generic over `L[a]`, and a
Cohen real over `L[a]` kills every `Δ¹₂(a)` nonprincipal ultrafilter.

*Proof.* `L[a] ⊨ 2^ω = ω₁`, so `L[a]` has only countably many reals in
`V`. The dense subsets of Cohen forcing in `L[a]` are coded by those
reals, so there are countably many, and a generic `c` exists.

Now the kill, which is Schilhan's Cohen case written out in the style of
PR #64 Thm 2. Let `M = L[a]` and read `c` as a subset of `ω`. In `V`
either `c ∈ U` or `ω ∖ c ∈ U`; let `ψ(y)` be `φ(y)` or `φ(ω ∖ y)`
accordingly. By (Sh), `M[c] ⊨ ψ(c)`. Cohen forcing is ccc, so `ω₁^{M[c]}
= ω₁^M`, the Shoenfield tree `T_ψ ∈ M` on `ω × ω₁^M` computes `ψ` in
`M[c]`, and `c ∈ B_α = p[T_ψ↾α]` for some `α < ω₁^M`. `B_α` is analytic
and coded in `M`. By the forcing theorem and (C), some `s ⊆ c` has `B_α`
comeagre in `[s]`, in `M`.

Work in `M`. The map `h` that flips every bit beyond `|s|` is a
homeomorphism of `[s]` that preserves comeagreness, so `B_α ∩ h⁻¹(B_α)`
is comeagre in `[s]` and has a member `y`. Then `y` and `h(y)` both lie
in `B_α ⊆ {z : ψ(z)}`. By (A), `φ` defines a nonprincipal ultrafilter
`U^M` in `M`. If `ψ = φ`, then `y, h(y) ∈ U^M`, but they are disjoint
beyond `|s|`. If `ψ = φ(ω ∖ ·)`, their complements are in `U^M`, but the
complements are disjoint beyond `|s|` too. Either way `U^M` is not a
nonprincipal ultrafilter. ∎

**Corollary 3′ (PR #64 Cor 4, now local). [paper]** If every `L[a]` has a
real dominating it, there is no boldface `Δ¹₂` nonprincipal
ultrafilter. This is now proved from Theorem 3 alone, without Brendle–Löwe
Thm 4.1 or Spinas 1994.

The two sides of the dichotomy line up with the earlier notes. Laver,
Hechler and Mathias reals over `L[a]` all dominate it, so PR #63 Thm E and
PR #64 Thm 2 are special cases of Theorem 3. Cohen reals do not dominate,
and Proposition 4 handles them separately. Sacks and Miller reals neither
dominate nor kill, which matches PR #64 Cor 7.

## 3. Pass 3: checks and the measurability form

**Proposition 5 (local Laver measurability). [paper]** Suppose `ω₁^{L[a]}
= ω₁` and some real dominates `ω^ω ∩ L[a]`. Let `A` be `Σ¹₂(a)` with
`Σ¹₂(a)` complement. Then for every Laver tree `q ∈ L[a]` there is a
Laver tree `r ⊆ q`, `r ∈ L[a]`, with `[r] ⊆ A` or `[r] ∩ A = ∅`.

*Proof.* A Laver tree `q` with stem `s` has a recursive-in-`q`
homeomorphism `π_q : ω^ω → [q]`. It sends `z` to the branch whose `n`-th
value above the stem is the `z(n)`-th element of the successor set
reached so far. `π_q` maps Laver trees onto Laver subtrees of `q`. Apply
Lemma 2 to `π_q⁻¹(A)` and its complement, which are
`Σ¹₂(a ⊕ q)`, with `a ⊕ q ∈ L[a]`. Push the Laver tree forward by `π_q`. ∎

This is the lightface, local form of the direction of Brendle–Löwe
Thm 4.1 that PR #64 could not check, for trees in `L[a]` and in the case
`ω₁^{L[a]} = ω₁`. Their boldface (i)⇒(ii) follows from it when every
`L[b]` computes `ω₁` correctly. For trees outside `L[a]`, or when `ω₁` is
collapsed, I have not reproved their theorem. Theorem 3 doesn't need it.

**Checks. [paper]**

(i) *Why the naive rank fails.* Ranking pairs `(s, t)` whose labels grow
in step with the real gives, along a branch `(x, y)`, infinitely many `n`
with `x(n) ≤ g(x↾n, y↾n)`. The bound depends on `y↾n`, and labels range
over infinitely many values, so it cannot be maximised away. Domination
cannot rescue this either: `y` can grow faster than anything in `L[a]`.
Theorem 1 avoids the problem because each `A_{s,t}` already quantifies
over all labels extending `t`.

(ii) *Theorem 1 is sharp in the expected way.* Miller (same paper, Thm 11)
shows that in `L` some `Π¹₁` set meets every Hechler tree but contains
no Laver body **[source: statement read]**. So Theorem 1 fails one level
up, which is why Lemma 2 needs the `ω₁`-covering plus domination, not
Theorem 1 alone. GRSS 1995 Lemma 2.3 is the Borel case, in the form
"contains a Laver body ⇔ strongly dominating ⇔ GOOD wins the domination
game" **[source: statement read]**. It agrees with Theorem 1 on Borel
sets.

(iii) *Sanity in known models.* In `L`, `ω^ω ∩ L` is unbounded, and there
is a `Δ¹₂` ultrafilter: consistent. After one Cohen real over `L`, `ω^ω
∩ L` is still unbounded, but Proposition 4 kills `Δ¹₂` ultrafilters: so
the converse of Theorem 3 fails, as expected. After one Sacks or Miller
real over `L`, `L`'s reals stay unbounded and `L`'s `Δ¹₂` P-point still
generates: consistent with Theorem 3 and with PR #64 Cor 7. In the `ω₁`
and `ω₂` Laver models, Theorem 3 reproves PR #64 Cor 3 and NUMEROSITY
Thm 18.

(iv) *What `d` must dominate.* Only the `ω₁` functions `g_α, g'_α ∈
L[a]` from the pieces are used. So "dominates `ω^ω ∩ L[a]`"
could be weakened to "dominates the `ω₁` functions the covering
produces". I don't see a useful form of that.

(v) *Where `U` is used.* The main case never pulls `U` down to `L[a]`. It
uses only that `F⁻¹(U)` and its complement are `Σ¹₂(a)` in `V`, plus
Lemma 1 in `V`. Only the Cohen case uses (A).

**What this does to Conjecture 11. [paper]** Conjecture 11 says a `Δ¹₂`
ultrafilter exists iff some `L[b]`-ultrafilter generates. Prop 16 of
`NUMEROSITY-AND-CH.md` says a generating `L[b]`-ultrafilter forces `ω^ω
∩ L[b]` unbounded. Theorem 3 now gives the same conclusion from a
`Δ¹₂(b)` ultrafilter, locally, for the same `b`. So the "only if"
direction is reduced to the gap between "`L[b]`'s reals unbounded, and no
Cohen real over `L[b]`" and "some `L[b]`-ultrafilter generates". Proposition
4 says the Cohen half of that gap is also closed for the same `b`.

## 4. Status

| item | status |
|---|---|
| Lemma 0: `D_g` sets form a σ-ideal with no Laver body | proved |
| Thm 1: analytic Laver dichotomy, labels handled | proved; statement matches Miller 2012 Thm 3 (read) |
| Lemma 2: covering when `ω₁^M = ω₁` and `d` dominates `M` | proved |
| Thm 3: one real dominating `L[a]` kills every `Δ¹₂(a)` ultrafilter | proved |
| Prop 4: `ω₁^{L[a]} < ω₁` ⇒ Cohen real over `L[a]` ⇒ kill | proved (classical ingredients) |
| Cor 3′: PR #64 Cor 4 without Brendle–Löwe or Spinas | proved |
| Prop 5: local lightface Laver measurability for trees in `L[a]` | proved (case `ω₁^{L[a]} = ω₁`) |
| Brendle–Löwe (i)⇒(ii) in full boldface | not reproved when some `ω₁^{L[b]} < ω₁`; not needed |
| Conj 11 "only if": unbounded + no Cohen over `L[b]` vs a generating `L[b]`-ultrafilter | open |

## 5. Sources

- A. W. Miller, *Hechler and Laver trees*, arXiv 1204.5198: Def 1,
  Thm 3 (analytic Hechler/Laver dichotomy), Prop 13 (Game 1), Thm 11 (`Π¹₁`
  counterexample in `L`), Thm 12 (`Σ¹₂` under MA). **[source, read
  through a fetch of the ar5iv HTML 2026-11-30]**. Theorem 1 above is his
  Thm 3, with the proof written out and repackaged with Lemma 0.
- Goldstern, Repický, Shelah, Spinas, *On tree ideals*, PAMS 123 (1995),
  arXiv math/9311212: Def 2.1, Def 2.2, Lemma 2.3 (Borel sets only).
  **[source, read 2026-11-30]**. It contains no `L[a]` statement.
- Brendle–Löwe 1999, Thm 4.1: as read for PR #64. No longer used.
- Shoenfield absoluteness, Cohen forcing and the Baire property:
  **[classical]**. PR #64 Lemma 1 and Thm 2 step 1; PR #63 Thm A.

Novelty: Theorem 1 is Miller's. Theorem 3 and Proposition 5 follow a
standard pattern (Judah–Shelah, Brendle–Löwe, Ikegami's quasi-generic
reals) and may well be folklore in the lightface local form. Treat novelty
as unclaimed.

Literature priority: **not checked** (Codex J17 item 10, verdict NOT
CHECKED). Codex compared Miller 2012, Brendle–Löwe Thms 4.1 and 5.2,
Schilhan arXiv 1912.09138 Cor 6.4 and Ikegami's Example 2.5 and Thm 4.1,
and found none stating the one-dominating-real form exactly, but that was
not an exhaustive priority search (Spinas in particular was not read). No
claim that Theorem 3 or Proposition 5 is new should be made from this note.
