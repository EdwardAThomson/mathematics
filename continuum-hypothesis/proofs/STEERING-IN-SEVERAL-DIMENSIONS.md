# Steering in several dimensions (ultrafilter Thread A)

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-12-01. Thread A of `ULTRAFILTER-PROGRAMME-PLAN.md` §6 (PR
#114), tracked as §3 and the §7 box of `CH-MASTER-STATUS.md`. Checklist:
`STEERING-IN-SEVERAL-DIMENSIONS-CHECKLIST.md` (frozen). Builds on
`KILLER-HUNT.md` (PR #109, Theorems J and 3) and
`SUMMABLE-TWIST-AFTER-SPLITTING.md` (PR #85, Lemma 1.1, Theorem 1.2).

## Plain-language summary

**The stop rule fired in the reading pass.** The plan said: read Schilhan
first, and "if the model or an obstruction is already in print, stop and
report". The model is in print.

1. **Q1 is answered in print, by Schilhan himself.** J. Schilhan, *Tree
   forcing and definable maximal independent sets in hypergraphs*, J.
   Symb. Logic 87 (2022) 1419–1458, arXiv 2009.06445, Theorem 1.3: it is
   consistent that `𝔯 = 𝔲 = 𝔦 = ω₂` while there is a `Δ¹₂` ultrafilter
   (with a `Π¹₁` maximal independent family and a `Δ¹₂` Hamel basis). The
   model is the `ω₂`-length countable-support iteration of splitting
   forcing over `L`. The introduction says this solves the questions of
   *Coanalytic ultrafilter bases* (his Question 7.1, which this programme
   has called Q1) and of Brendle–Fischer–Khomskii. **[source: abstract
   and introduction read; the proof section was not read]**
2. **So the programme's main question is closed, and boldface Conjecture
   11 is refuted in print.** In Schilhan's model a `Δ¹₂` ultrafilter
   exists while `𝔲 = ℵ₂`, so no ultrafilter of any `L[b]` (which has
   `ℵ₁` generators) generates it. This is exactly the "yes" the plan
   expected from Threads A and B. Our notes from PR #70 on said Q7.1 was
   open "as far as a search on 2026-11-30 found". That search missed a
   paper that appeared before it. **Thread B is not needed** and should
   not start.
3. **Schilhan's ultrafilter is built differently from ours.** He
   preserves the union of `ℵ₁` ground-model compact (Borel) sets, chosen
   in `L`, through the whole iteration, and his 2020 seminar slides say
   the result is a `Δ¹₂` P-point. Our route generates the ultrafilter
   from an `L`-ultrafilter **modulo the summable ideal** `I`, through the
   key lemma (KL). So the PR #109 counterexample (one splitting real,
   `F_I(U₀)` survives modulo `I`) is still our own result, and it is a
   different mechanism. What is not new is the consistency statement it
   was aimed at.
4. **A side result of Pass 1, kept because it was already done.** The
   key lemma holds for every finite product of splitting forcing below
   `T` (Theorem 2ᵈ). The proof is the PR #109 steering argument with one
   new ingredient: the two-tree (`d`-tree) case split is exactly the
   Halpern–Läuchli theorem in its "somewhere dense" form. In one
   dimension that theorem is the case split of PR #109 Theorem 2. The
   countable product `SP^ω` is **not** done: Halpern–Läuchli fails for
   infinitely many trees, and the fusion below meets that wall (§3). With
   Q1 settled in print, there is no reason to push it.
5. **The pair-partition warning does not bite** (§2.4). Schilhan's
   colouring of pairs of branches of *one* splitting tree is about
   homogeneity inside one tree. A product condition can give the two
   coordinates different stems, and then any name that reads the pair
   only through its first disagreement is decided outright.

**Verdict.** Stop per the plan. Q1 is in print (Schilhan 2022, Thm 1.3).
Our local result (PR #109 Cor 4) stands and is a different construction.
KL for `SP^d` is proved on paper as a by-product. Recommended next step for
the line: Thread C only (synthesis), with Schilhan 2022 as its headline
source and the corrections listed in §4.

Tags: **source** (statement read in a published paper), **paper**
(proved here, checked by its author only), **sketch**, **open**.

## 1. Pass 0: reading

### 1.1 Schilhan, *Some combinatorial properties of splitting trees*

arXiv 2106.07511 (Bull. Pol. Acad. Sci. Math. 70 (2022)), full text read
through a fetch. **[source]**

- **Thm 3.1.** If a splitting tree `T` satisfies `T →_cont (SP)²_2`, then
  `wSacks_cont(T)` holds.
- **Thm 3.2.** Every splitting tree has a splitting subtree `S` with
  `S ↛_cont (SP)²_2`. The colouring in the proof of 3.1 is
  `c(x, y) = 0` iff `Δ(x, y)` lies in an interval `[i_{2k}, i_{2k+1})`,
  where `Δ(x, y)` is the first place where `x` and `y` differ. This is the
  "pair-partition warning" of the plan.
- **Thm 3.3.** For every Baire-measurable `c : [2^ω]² → j` there is a
  splitting tree whose branches are `c`-homogeneous.
- **Thm 2.8.** `SP` lacks the weak Sacks property below every condition.
- **Thm 4.1.** In the `ω₂` countable-support iteration of `SP`:
  `ℵ₁ = cof(M) = 𝔞 < 𝔯 = non(N) = c = ℵ₂`.
- **Remark 4.4.** Some condition forces the ground reals to be null.
- **After Remark 4.4.** P-points exist in that model, citing the thesis
  (§4.5.2) and "the technique developed in [9]" (= arXiv 2009.06445): the
  iteration "can preserve the union of ℵ₁ many ground model Borel sets to
  be reinterpreted as a P-point in the extension".
- The paper has **no** §§5–7 and no Question 7.1. Question 7.1 is in
  *Coanalytic ultrafilter bases* (arXiv 1912.09138, Arch. Math. Logic 61
  (2022)), as PR #70 already cited correctly. No product of `SP` is
  discussed, and no fusion or Axiom A is stated.

### 1.2 Schilhan, *Tree forcing and definable maximal independent sets in hypergraphs*

J. Symb. Logic 87(4) (2022) 1419–1458, doi:10.1017/jsl.2022.36, arXiv
2009.06445 (v2, 2022-04-25). Abstract and introduction read through a
fetch. The proof sections (§§4–5) were cut off by the fetch tool and were
**not** read. **[source]**

- **Thm 1.2.** After the `ω₂`-length countable-support iteration of Sacks
  or splitting forcing over `L`, every analytic hypergraph on a Polish
  space has a `Δ¹₂` maximal independent set. The abstract also covers
  finite products of Sacks or splitting forcing.
- **Thm 1.3.** It is consistent that `𝔯 = 𝔲 = 𝔦 = ω₂` while there is a
  `Δ¹₂` ultrafilter, a `Π¹₁` maximal independent family and a `Δ¹₂` Hamel
  basis. Also `𝔦_B, 𝔲_B < 𝔯, 𝔦, 𝔲` there.
- Immediately after Thm 1.3, the introduction says it "solves the above
  mentioned questions from [22] and [4]", where [22] is *Coanalytic
  ultrafilter bases* and [4] is Brendle–Fischer–Khomskii.
- **Seminar slides** (KGRC, 2020-10-01, read in full by a fetch): the
  corollary "a `Π¹₁` mif, a `Δ¹₂` ultrafilter and a `Δ¹₂` Hamel basis while
  `ℵ₁ < 𝔦, 𝔲, c`", proved by "Force with SP in a ω₂-length countable
  support iteration"; and "There is a (`Δ¹₂`) P-point after iterating SP
  or S over L", because the Borel sets `⟨B_α : α < ω₁⟩` can be chosen
  compact.
- Thesis (Univ. Wien 2020, utheses 58686), §4.5.2: **not accessed** (bot
  check). Its abstract says that after countable-support iterations over
  `L` of a large class of posets, most kinds of maximal families have
  `Δ¹₂` witnesses.

A search for later papers citing *Coanalytic ultrafilter bases* found no
other answer to Question 7.1, and nothing on Miller or Laver versions.

### 1.3 What this does to the programme

| item | before | now |
|---|---|---|
| Q1: `Δ¹₂` UF with `𝔯 = 𝔲 = ℵ₂` | open; Threads A, B aimed at it | **in print**: Schilhan JSL 2022 Thm 1.3 (CS iteration of `SP` over `L`) |
| Schilhan Q7.1, both halves | "open as far as a search found" (PR #70) | **answered** by Schilhan JSL 2022 (`𝔲_B < 𝔲`; `Π¹₁` UF base with `𝔲 = ℵ₂` via his Thm 1.4) |
| boldface Conjecture 11 | open | **false** in Schilhan's model (`𝔲 = ℵ₂` rules out generation by an `L[b]`-UF) |
| local Conjecture 11 / splitting test (PR #109 Cor 4) | our result | **unchanged**, ours; one real, generated modulo `I` |
| Q2 (Conjecture 11′: generated modulo an analytic P-ideal) | open | open; Schilhan's P-point is a natural test case (is it generated modulo some analytic P-ideal by an `L`-ultrafilter?) |
| Q3 (other invariants in Q1's model) | open | partly in print: `𝔦 = ω₂`, `𝔞 = cof(M) = ℵ₁`, `non(N) = ℵ₂` (Thm 4.1 of 2106.07511, Thm 1.3 of 2009.06445) |
| Q4 (lightface vs boldface) | open | Schilhan's ultrafilter is built in `L` with no parameter, so lightface; **not checked** against his §5 |
| Thread B (CS product of `SP`) | next | **not needed** |
| Thread B′ (iteration) | fallback | **done in print** by Schilhan |

O1 of the plan (`𝔯 ≤ |B| · sup non*(I↾A)`) explains why our `F_I(U₀)`
route needed `non*(I) = ℵ₂`. Schilhan's P-point avoids the question,
since it is not generated by `ℵ₁` sets modulo `I`.

## 2. Pass 1: the key lemma for finite products

Done before the reading result above came back, and kept because the
argument is complete. It does not bear on Q1 any more.

### 2.0 Set-up

As in PR #109 §0. Blocks `I_j`, `X_j = I_j ∪ {∗}`; below `T` the generic real
is a point of `∏_j X_j` (PR #85 Lemma 1.1). For a splitting `p ≤ T`, `p(n)
= F_n(p)` is the finite set of nodes fixing the blocks `< n`; so `p` is a
finitely branching tree with no terminal nodes, with level `n` = block
`n`, and every node has two incomparable extensions.

Fix `d ≥ 1`, splitting `p_0, …, p_{d−1} ≤ T`, a continuous
`f : ∏_i [p_i] → 2^ω` in `L`, and `I`-positive `A₀`. Let `ℓ(n)` be the least
`k` such that `f(ȳ)(n)` depends only on `(y_i↾k)_{i<d}`.

**KLᵈ(p̄, f, A₀).** There are splitting `q_i ≤ p_i`, a positive `A ⊆ A₀` and
`i ∈ 2` with `A ∩ f(ȳ) ∈ I` (if `i = 0`) or `A ∖ f(ȳ) ∈ I` (if `i = 1`) for
every `ȳ ∈ ∏_i [q_i]`.

**(R1ᵈ). [paper]** If `A₀ ∩ {ℓ ≤ K}` is positive, KLᵈ holds: fix one node
`u_i ∈ p_i(K)` for each `i`; on `∏_i [p_i↾u_i]` the values `f(ȳ)(n)`,
`ℓ(n) ≤ K`, are constant, and one of the two value classes is positive.
So assume `w(A₀ ∩ {ℓ ≤ K}) < ∞` for all `K`.

### 2.1 Product steering

**Theorem Jᵈ. [paper]** Suppose there is `i ∈ 2` such that for every `K`
there are `K′ > K`, a finite `G ⊆ A₀` with `ℓ(n) ∈ (K, K′]` on `G` and `w(G)`
at least any prescribed `δ > 0`, and maps `E_i : p_i(K) → p_i(K′)` with
`E_i(w) ⊇ w`, such that

    (Steerᵈ)   f(ȳ)(n) = i   for all n ∈ G, all (w_0, …, w_{d−1}) ∈ ∏_i p_i(K),
               and all ȳ with y_i ∈ [p_i↾E_i(w_i)].

Then KLᵈ(p̄, f, A₀) holds with this `i`, with cost at most `Σ_c 4d·δ_c`
on every branch tuple.

*Proof.* The PR #109 recursion, run once with all coordinates together.
At step `t` use `K = max(k_t, θ_t)`, where `θ_t` is the largest threshold
`thr_{p_i}(w)` over all `i` and `w ∈ p_i(k_t)`. Extend each `E_i` to all of
`p_i(k_t)` through the `<_L`-least extension in `p_i(K)`. Let `q_i` be the
set of `y ∈ [p_i]` that take at most two free steps per class (steps where
`y↾k_{t+1} ≠ E_{i,t}(y↾k_t)`). Each `q_i` is a splitting tree by the
splitting argument of PR #109 Theorem J, run in coordinate `i` alone. If
no coordinate of `ȳ ∈ ∏ [q_i]` is free at step `t`, (Steerᵈ) protects all
of `G_t`. A tuple has at most `2d` steps per class at which some
coordinate is free, each costing at most `w(G_t) ≤ 2δ_c`. ∎

The maps `E_i` act **coordinate by coordinate**. That is the only new
constraint compared with PR #109: one canonical path per node of each
tree, and a single bit for every tuple of nodes. So steering in `d`
dimensions is a statement about rectangles (products), not about single
nodes.

### 2.2 The `d`-dimensional case split is Halpern–Läuchli

Default types as in PR #109 Theorem 3. For `c ∈ p_i` let `d_i(c)` be the
leftmost branch of `p_i` through `c`. For `n` with `ℓ(n) > m`, the type of
`n` at level `m` is

    τ_m(n) : ∏_i p_i(m) → 2,   τ_m(n)(c̄) = f(d_0(c_0), …, d_{d−1}(c_{d−1}))(n).

There are finitely many types at level `m`, and `A₀ ∩ {ℓ > m}` is positive,
so the `<_L`-least type `t_m` with a positive class
`B(m) = {n ∈ A₀ : ℓ(n) > m, τ_m(n) = t_m}` exists. If `n ∈ B(m)` and each
`y_i` agrees with `d_i(c_i)` up to `ℓ(n)`, then `f(ȳ)(n) = t_m(c̄)`.

The sequence `(t_m)` is a 2-colouring of the level product
`⊗p̄ = ⋃_m ∏_i p_i(m)`.

**Halpern–Läuchli, dense-set form (called SDᵈ here; DS_d in Unger's
notes). [source: checked against Unger, *A short proof of
Halpern–Läuchli* (the DS_d form with level matrices, his Claim 2), and
Halpern–Läuchli, Proc. AMS 1966, Theorem 1; Todorcevic, *Introduction to
Ramsey Spaces*, §3.1, not re-read]** The hypotheses in all these sources
are only: rooted, finitely branching, no terminal nodes. Nodes with one
immediate successor are allowed, so splitting trees qualify. Let `T_0, …, T_{d−1}` be rooted, finitely
branching trees with no terminal nodes, and let `⊗T̄ = P_0 ∪ P_1`. There
are `j ∈ 2` and a tuple `t̄` of nodes of equal height such that for every
`m` there are `n` and sets `X_i ⊆ T_i(n)`, each `m`-dense above `t_i` (every
node of `T_i` at height `|t_i| + m` above `t_i` has an extension in `X_i`),
with `∏_i X_i ⊆ P_j`.

**Theorem 2ᵈ. [paper]** For every `d ≥ 1`, all splitting
`p_0, …, p_{d−1} ≤ T`, every continuous `f` in `L` and every positive `A₀`,
KLᵈ(p̄, f, A₀) holds. In particular the key lemma holds for every finite
product `SP^d` below `T^d`.

*Proof.* Apply SDᵈ (in `L`) to the trees `p_i` and the colouring
`P_j = {c̄ : t_m(c̄) = j}`. Get `j` and `t̄`. Put `p_i′ = p_i↾t_i`; the
leftmost branches through nodes of `p_i′` are unchanged, so the types are
the same. We check (Steerᵈ) for `p̄′` with `i = j`. Given `K ≥ |t̄|` and `δ`,
let `m = K − |t̄|`, and take `n` and the `m`-dense sets `X_i ⊆ p_i(n)` from
SDᵈ. For `w ∈ p_i′(K)` choose `x_i(w) ∈ X_i` extending it. Let `G ⊆ B(n)` be
finite with weight in `[δ, 2δ]` (possible by (R1ᵈ): points of `B(n)` with
large `ℓ` have small `1/n`), put `K′ = max_{n∈G} ℓ(n)`, and
`E_i(w) = d_i(x_i(w))↾K′`. If `y_i ∈ [p_i′↾E_i(w_i)]` for every `i`, then
`y_i` agrees with `d_i(x_i(w_i))` up to `K′`, so for `n ∈ G`,
`f(ȳ)(n) = t_n(x̄(w̄)) = j`, since `∏_i X_i ⊆ P_j`. Theorem Jᵈ gives
KLᵈ(p̄′, f, A₀), hence KLᵈ(p̄, f, A₀). ∎

For `d = 1`, SD¹ is the case split of PR #109 Theorem 2 ("either every
node reaches 0, or some node is stuck at 1 and colour 1 is dense above
it"). So the one-dimensional steering argument was the `d = 1` case of
Halpern–Läuchli all along. This answers, for the summable-ideal key
lemma, the plan's request (§4) for a check of steering against the
Ramsey literature: steering is a fusion on top of a Halpern–Läuchli case
split.

**Corollary 2.1. [paper, given PR #85 Thm 1.2(a) with products]**
The CH recursion of PR #85 Theorem 1.2(a), run over pairs (condition of
`SP^d` below `T^d`, continuous name), gives a lightface `Δ¹₂` ultrafilter
`U₀` of `L` such that `F_I(U₀)` is a `Δ¹₂` ultrafilter in `L[G]` for
`SP^d`-generic `G`. *Sketch:* the recursion of Thm 1.2(a) uses only KL
for all conditions and names, continuous reading of names, and the
absoluteness of "for every branch of `q`". Continuous reading and
properness for `SP^d` are **not checked** here (finite products of
`SP` are among the forcings in Schilhan's 2009.06445 abstract, which
suggests they hold). This only gives `d` splitting reals, so `𝔯 = ℵ₁`
still; it is not a route to Q1.

### 2.3 The test names of the plan

All are special cases of Theorem 2². Direct steering shows why each
loses.

- **Swap name** `Y = ⋃{R_k : ζ_k < η_k}`. Give both coordinates the same
  canonical value at block `k`; then `ζ_k = η_k` on all canonical tuples,
  and `Y` misses `R_k`. (This is O3(ii) of the plan, now a proof.)
- **Joint parity** `Q_k = ζ_k ⊕ η_k` (as bits `α(ζ_k) ⊕ α(η_k)`). This is
  separable (a sum of a function of `ζ` and a function of `η`), so steer
  each coordinate to a fixed bit.
- **Block-additive names** `Q_k = Σ_{j<k} β_j(ζ_j, η_j) mod 2`, for any
  `β_j`. Below a pair of cones the current matrix `Q_K(w, w′)` is a sum of
  `β`-matrices. A block where `x(w₁) = x₁`, `y(w₁′) = y₁`, and all other
  nodes take `x₀`, `y₀`, adds a rectangular matrix plus a single entry at
  `(w₁, w₁′)` (whenever `β_j` is not of the form `a(x) ⊕ b(y)`), so the
  defender can clear any matrix one entry at a time and then fix the
  rectangular remainder. If only finitely many `β_j` are non-separable,
  pass below them; the rest is separable. **[paper; a special case of
  Theorem 2², recorded because it shows what HL is doing]**

### 2.4 The pair-partition warning

Schilhan's Thm 3.2 colouring `c(x, y)` depends only on `Δ(x, y)`. Its
natural names in `SP²` (for instance `Y = ⋃{R_k : Δ(ζ, η) < k and c = 0}`)
are decided outright below any product condition `(p↾u, q↾u′)` with
`u ⊥ u′`, since then `Δ(ζ, η)` is fixed. **[paper]** More to the point,
SDᵈ is about **different** trees and asks only for density, while Thm 3.2
is about pairs from **one** tree and asks for homogeneity. Thm 3.2 shows
that splitting trees fail the one-tree Ramsey property; it says nothing
against SD² for two splitting trees, which holds because SD² holds for all
finitely branching trees.

## 3. Where the countable product stops

Not pursued past this point, because of §1.3. Recorded so that nobody
repeats it.

In `SP^ω` a point `n` reads finitely many coordinates, but the number of
coordinates grows with `ℓ(n)`. In a diagonal fusion (coordinate `i` a
single path until class `i`, then active), the points protected in class
`c` read `c + 1` active coordinates, and SD^{c+1} gives a colour and a cone
tuple **for those coordinates**. Restricting an already active coordinate
to a cone at every later class would leave it a single branch. So each
new dimension would need a dense set **above the current trees**, not
above some cone, and SDᵈ only gives "somewhere". **[sketch]**
Halpern–Läuchli does fail for infinitely many trees: for `T_i = 2^{<ω}`
colour a level-`n` tuple by `Σ_{i<n} t_i(i) mod 2`; changing the one
coordinate that splits at the matrix's base level flips the parity, so
no product matrix is even 1-dense and monochromatic. The original
Halpern–Läuchli Theorem 1 is the stronger dichotomy "either `P_0` is
dense above the root at every depth, or `P_1` is somewhere dense" (the
level-matrix form needs a compactness step). A Laver-style fusion over
`SP^ω` might use that dichotomy. This was not tried.
A "lagged" cost model (charge a branch whenever an earlier free step
changed a block that a later protected point reads) handles the simplest
attacker of this kind, but no general argument was written. **[open; not
needed for Q1]**

## 4. Corrections for other notes (route through Thread C)

1. `NAMEABLE-ULTRAFILTER-CICHON.md` (PR #70) §4: "both readings are open
   as far as a search on 2026-11-30 found" is **wrong**. Schilhan JSL
   2022 (arXiv 2009.06445, Thm 1.3) answers Question 7.1. The same
   wording or "published open problem" appears in
   `SPLITTING-REAL-AND-ULTRAFILTERS.md` §"Relation to Schilhan's Question
   7.1", `SPLITTING-FORCING-AND-ULTRAFILTERS.md` §4,
   `SUMMABLE-TWIST-AFTER-SPLITTING.md` §4, `KILLER-HUNT.md` §3.2,
   `ULTRAFILTER-PROGRAMME-PLAN.md` (summary, Q1, O2) and
   `CH-MASTER-STATUS.md` §3 (fixed in this PR).
2. `ULTRAFILTER-PROGRAMME-PLAN.md` summary: "A yes refutes the boldface
   Conjecture 11" — the yes is Schilhan's, so boldface Conjecture 11 is
   refuted in print.
3. PR #70 Prop 3 (`𝔲` forced to `ℵ₁` ⇔ Q7.1, second half): now answered
   "no, not forced".
4. `FUTURE-WORK.md` line ~173 ("then iterate to `ω₂` for Schilhan Q7.1"):
   done by Schilhan.

## 5. Status

| item | status |
|---|---|
| Q1 / Schilhan Q7.1 | **in print**, Schilhan JSL 87 (2022) Thm 1.3; proof section not read |
| boldface Conjecture 11 | **false** (same source) |
| Theorem Jᵈ (product steering criterion) | **paper** |
| Theorem 2ᵈ (KL for `SP^d`, every finite `d`, every product condition) | **paper**; SDᵈ checked against Unger's notes and HL 1966 |
| Cor 2.1 (`F_I(U₀)` survives `SP^d`) | **sketch**; continuous reading for `SP^d` not checked |
| Swap, joint parity, block-additive names | **paper** (special cases) |
| pair-partition warning | does not apply (§2.4) |
| KL for `SP^ω` | **open**, not needed (§3) |
| Thread B, B′ | **not needed** |

## Sources

- J. Schilhan, *Some combinatorial properties of splitting trees*, arXiv
  2106.07511; Bull. Pol. Acad. Sci. Math. 70 (2022) 1–12. Full text read
  through a fetch.
- J. Schilhan, *Tree forcing and definable maximal independent sets in
  hypergraphs*, J. Symb. Logic 87(4) (2022) 1419–1458, arXiv 2009.06445.
  Abstract and introduction read; §§4–5 not read.
- J. Schilhan, *Definability of maximal families of reals in forcing
  extensions*, KGRC seminar slides, 2020-10-01. Read in full.
- J. Schilhan, *Coanalytic ultrafilter bases*, Arch. Math. Logic 61
  (2022) 567–581, arXiv 1912.09138 (Thm 1.4, Question 7.1; as cited in
  PR #70).
- J. Schilhan, PhD thesis, Univ. Wien 2020, §4.5.2: not accessed.
- J. D. Halpern, H. Läuchli, *A partition theorem*, Trans. AMS 124
  (1966); R. Laver, *Products of infinitely many perfect trees*, J.
  London Math. Soc. (1984); S. Todorcevic, *Introduction to Ramsey
  Spaces* (2010), Ch. 3 (not accessible). S. Unger, *A short proof of
  Halpern–Läuchli* (notes, Toronto): SD_d, DS_d and level matrices, read
  through a fetch. HL 1966 Theorem 1 read from a scan. Laver 1984 not
  read.
- Laguzzi–Mildenberger–Stuber-Rousselle (arXiv 2004.10840): **not read**;
  the stop rule fired first.
