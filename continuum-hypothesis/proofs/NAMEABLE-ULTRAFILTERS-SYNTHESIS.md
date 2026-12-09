# Nameable ultrafilters: synthesis and close-out

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

> Closing note of the ultrafilter line (line 3 of
> CH-MASTER-STATUS.md). The line stops when this
> merges. Later ideas go to `FUTURE-WORK.md`, not to new threads.

Written 2026-12-01. Thread C of `ULTRAFILTER-PROGRAMME-PLAN.md` §6 (PR
#114). Checklist: `NAMEABLE-ULTRAFILTERS-SYNTHESIS-CHECKLIST.md` (frozen,
one pass). Covers PRs #56, #61, #63, #64, #66, #67, #70, #76, #77, #85,
#92, #99, #105, #108, #109, #111, #114 and the Thread A note
`STEERING-IN-SEVERAL-DIMENSIONS.md`. No new mathematics beyond the short
absoluteness remark in §2.

Tags: **[source]** statement read in a published paper or the author's
slides; **[x-checked]** on paper and refereed (Codex) or checked by a
second thread; **[paper]** on paper, checked by its author only;
**[sketch]**; **[open]**.

## Plain-language summary

**The question of the line.** If a nonprincipal ultrafilter on `ω` can be
*named* (is `Δ¹₂`), how much of the size of the continuum does that fix?

**The answer, as it now stands.**

1. **The left half of Cichoń's diagram is forced down to `ℵ₁`**:
   `add(N) = add(M) = cov(N) = cov(M) = 𝔟 = ℵ₁`. The bare numbers already
   follow from Schilhan's 2022 papers (`𝔲_B = ℵ₁` and `𝔟, cov(M), cov(N)
   ≤ 𝔲_B`). Our contribution is the local form: the witnesses all come
   from the one inner model `L[a]` the ultrafilter is named in.
2. **Everything else is free**: the right half of Cichoń, `c`, `𝔰`, and,
   by Schilhan (JSL 2022, Thm 1.3), also `𝔯 = 𝔲 = 𝔦 = ℵ₂`. So the
   definability of an ultrafilter speaks about growth, category and
   measure over `L[a]`, and not about splitting, reaping or the size of
   the continuum.
3. **Schilhan's Question 7.1 is answered in print, by Schilhan.** Our
   notes from PR #70 on called it open. That was wrong, and this PR
   corrects every note that said so (the PR #76 and PR #77 notes are left
   to the J21/J22 fix thread, §5).
4. **The local counterexample is in print too.** Schilhan's 2020 seminar
   slides state that after adding **one** splitting real over `L` there
   is a ground-coded `Δ¹₂` maximal independent set for every analytic
   hypergraph, so in particular a `Δ¹₂` ultrafilter while the new real
   splits `L`. That is the consistency statement of our PR #109 Cor 4.
   It also follows from his Thm 1.3 by a two-line absoluteness argument
   (§2).
5. **What is still ours** (§3): the *mechanism*. In our model the
   ultrafilter is an old ultrafilter `U₀` of `L` that survives modulo the
   summable ideal (`F_I(U₀)`). This rests on the steering theorem, the key
   lemma (KL) for splitting forcing below `T`, which is refereed (Codex
   J33, J23). The key lemma for finite products `SP^d` (paper) and the
   local form of the Cichoń left half are also ours. Schilhan's theorems
   imply none of these. His ultrafilter is built along the forcing, as a
   union of `ℵ₁` compact sets chosen against names. Ours is a prescribed
   old ultrafilter, cut down by one ideal.

**Verdict.** The line is closed. Its main question is settled in print,
and the counterexample we built is a second, more explicit construction
of a statement Schilhan already had. The open ends worth keeping are
listed in §6 and moved to `FUTURE-WORK.md`.

## 0. What was read for this note

**Schilhan, *Tree forcing and definable maximal independent sets in
hypergraphs*, JSL 87(4) (2022) 1419–1458, arXiv 2009.06445.** Read
through a fetch tool, in three copies (arXiv v1, arXiv v2 of 2022-04-25,
and the Cambridge PDF). The tool's text extraction stops at about 66 000
characters, which is the start of §4.1 ("Splitting forcing"). So **§§1–3
were read verbatim, and §4 onward (the splitting-forcing section, the
proof of Thm 1.3 and the concluding questions) could not be reached.**
The thesis (Univ. Wien 2020) came back as binary and was not read.
**[source, §§1–3 only]**

- Thm 1.3 is introduced as "an immediate corollary of Theorem 1.2",
  applied to the hypergraph `E_u = {A ∈ [P(ω)]^{<ω} : |⋂A| < ω}`. A
  maximal `E_u`-independent set is exactly a nonprincipal ultrafilter.
- **Main Lemma 3.4** (finite products, any `k`, analytic
  `E ⊆ [(2^ω)^k]^{<ω}`): either every mutually Cohen generic (mCg) tuple
  over a countable model `M` is `E`-independent, or there are `N`,
  continuous `φ_0, …, φ_{N−1}` and a node tuple `s̄` such that the
  `φ`-images of mCg tuples through `s̄` are independent while
  `{x̄_0} ∪ {φ_j(x̄_0) : j < N} ∈ E`. The proof uses Erdős–Rado and is
  described as a forcing proof of Halpern–Läuchli (after Harrington).
- **Main Lemma 3.14**: the same dichotomy for countable iterations, with
  "strongly mCg" tuples. Lemma 2.2 (good master conditions) handles the
  countable-support iteration, with a fusion at limits.
- Definition 4.1: `SP` is the forcing of splitting trees (every `T_s` is
  "fat"). This matches our usage.
- No ideal (summable, density zero, or other) appears in §§1–3.

**Schilhan, *Definability of maximal families of reals in forcing
extensions*, KGRC seminar slides, 2020-10-01.** Read in full (37 pages).
**[source, slides: statements and sketches, not proofs]**

- p. 15–16: the construction enumerates pairs (name, condition) as
  `⟨ẏ_α, p_α : α < ω₁⟩` and builds Borel sets `B_α` recursively; the
  independent set is `Y = ⋃_{α<ω₁} B_α`.
- **p. 20**: "For any `Σ¹₁(r)` hypergraph `E`, there is a (ground model
  coded) `Δ¹₂(r)` maximal `E`-independent set after adding a single Sacks
  or a single splitting real (via SP)" (over `L`).
- p. 21–22: the same for finite products `S^k`, `SP^k` ("Key Lemma 2"),
  "much more complicated than before", using Harrington's forcing proof
  of Halpern–Läuchli.
- **p. 25**: the countable *product* of `S` or `SP` has **no** `Δ¹₂`
  `E₁`-transversal; p. 26: iterations are needed.
- p. 35: after a countable-support iteration of Sacks or splitting
  forcing over `L`, every analytic hypergraph has a `Δ¹₂` maximal
  independent set.
- p. 36: the `B_α` can be chosen compact, so "there is a (`Δ¹₂`)
  P-point after iterating SP or S over L". Corollary: a `Π¹₁` mif, a
  `Δ¹₂` ultrafilter and a `Δ¹₂` Hamel basis with `ℵ₁ < 𝔦, 𝔲, c`, by "force
  with SP in a ω₂-length countable support iteration".
- p. 36–37, open questions: Miller forcing (csi) for the hypergraph
  theorem; Laver forcing and `G_δ` hypergraphs; which hypergraphs work
  for countable-support products.

Already on file from Thread A: Schilhan, *Some combinatorial properties
of splitting trees* (arXiv 2106.07511), Thm 4.1: in the `ω₂` CS iteration
of `SP`, `ℵ₁ = cof(M) = 𝔞 < 𝔯 = non(N) = c = ℵ₂`. And *Coanalytic
ultrafilter bases* (arXiv 1912.09138): Thm 1.4 (`Δ¹_{n+1}` ultrafilter
iff `Π¹_n` base), Thm 7.1 (`cov(M), cov(N), 𝔟 ≤ 𝔲_B`), Cor 6.4, Question
7.1.

**Not done from the plan.** The creature-forcing literature check for
steering (Rosłanowski–Shelah, Kellner–Shelah) was dropped: the relevant
comparison turned out to be Schilhan's Main Lemma 3.4, which is in §3.

## 1. Theorem list for the whole line

`U` is a nonprincipal ultrafilter on `ω`, `a` a real, `I` the summable
ideal, `SP` splitting forcing, `T` the "at most one zero per block" tree
of PR #77, `F_I(U₀) = {X : ∃A ∈ U₀ (A ∖ X ∈ I)}`.

### 1.1 Kills: one real over `L[a]` destroys every `Δ¹₂(a)` ultrafilter

| result | where | firmness | in print? |
|---|---|---|---|
| Cohen real over `L[a]` | #66 Prop 4 | [paper] | yes, Schilhan 1912.09138 Thms 6.1–6.3 |
| Random real over `L[a]` (`Σ¹₂(a)` UFs); in `L[a][r]` no UF definable from `L[a]` parameters | #67 Thms 1, 2 | Thm 1 [source]; Thm 2 [paper] | Thm 1 = Schilhan Cor 6.4 |
| **Any real dominating `L[a]`** | #66 Thm 3 (with Miller arXiv 1204.5198 Thm 3) | [paper] | not found for arbitrary dominating reals; slides p. 13 cover dominating-real *forcings* |
| Laver real; `ω₁` Laver model `W₁` has none | #64 Lemma 1, Thm 2, Cor 3 | [paper] | not found |
| Mathias real; `ω₁`/`ω₂` Mathias models have none | #63 Thm E, Cor F | [paper] | not found |
| Flip symmetry kills (Cohen, random, Silver, Mathias) | #76 Thm A | [paper], Codex J21 reported (FIXes pending) | mechanism = Schilhan Thms 6.1–6.3 |
| `ω₂` Laver model has none | #61 Thm 18 | [paper] from Schilhan Thm 1.4, 7.1 | essentially (via `𝔟 ≤ 𝔲_B`) |
| After any real splitting `L[a]`, no positive-density ground family generates modulo density zero | #77 Thm B | [paper], Codex J22 reported (FIXes pending) | not found |

### 1.2 What a nameable ultrafilter forces

| result | where | firmness | in print? |
|---|---|---|---|
| `add(N) = add(M) = cov(N) = cov(M) = 𝔟 = ℵ₁` | #70 Thm 1 | [paper] | **yes, as numbers**: Schilhan 1912.09138 Thm 1.4 gives `𝔲_B = ℵ₁`, Thm 7.1 gives `𝔟, cov(M), cov(N) ≤ 𝔲_B`; adds are classical below `𝔟` (noted in #70 Remark 1a) |
| … **with local witnesses**: `L[a]`'s reals unbounded, `L[a]`-coded meagre and null sets each cover `2^ω`, `ω₁^{L[a]} = ω₁` | #70 Thm 1 (1)–(4) | [paper] | `ω₁^{L[a]} = ω₁`: Schilhan Cor 6.4 remark; the rest not found |
| A generating ground P-point is lightface `Δ¹₂` | #70 Lemma 2 | [paper] | classical in spirit |

### 1.3 What is not forced (the boundary)

| invariant | model with a `Δ¹₂` UF where it is `ℵ₂` | firmness |
|---|---|---|
| `𝔡`, `cof(M)`, `cof(N)`, `c` | Miller model (#70 Thm 2) | classical, recalled |
| whole right half | `𝔲 < 𝔰` model (#70 Thm 2, model C) | [source, statement] |
| `𝔰` | model C | [source, statement] |
| **`𝔯`, `𝔲`, `𝔦`, `non(N)`, `c`** | **`ω₂` CS iteration of `SP` over `L`** (Schilhan JSL 2022 Thm 1.3; 2106.07511 Thm 4.1). There `𝔞 = cof(M) = 𝔡 = ℵ₁`. | [source, statement; proof section not reached] |

So **the boundary is: left half of Cichoń `= ℵ₁`; right half, `c`, `𝔰`,
`𝔯`, `𝔲`, `𝔦` free.** Not settled here: whether `𝔞 = ℵ₂` is possible with
a `Δ¹₂` UF (no model was checked).

### 1.4 The splitting line

| result | where | firmness |
|---|---|---|
| Twisted survival: `U₀` modulo an analytic ideal gives a `Δ¹₂` UF; shape of any counterexample | #76 Thm 7, Prop 5 | [paper], J21 reported 0 FAILS, FIXes pending |
| `SP` adds no Cohen, random or dominating reals; tree `T`; `SP` below `T` adds an `I`-small set hitting every ground set | #77 Props 1.2, 2.4, 3.3, 3.4 | [paper], J22 reported 0 FAILS, FIXes pending |
| KL dichotomy: KL everywhere ⇒ a lightface `Δ¹₂` `U₀ ∈ L` with `F_I(U₀)` a UF in `L[x]`; one failure ⇒ a sharp kill | #85 Lemma 1.1, Thm 1.2 | **[x-checked]** (Codex J23, 0 FAILS, FIXes applied) |
| **Steering: KL for every continuous name below every splitting `p ≤ T`** | #109 Thms J, 2, 3 (Thm 1 derived from Thm 2) | **[x-checked]** (Codex J33, 0 FAILS, FIXes applied) |
| **Local Conjecture 11 fails at `a = 0`** via `F_I(U₀)` | #109 Cor 4 | [x-checked] |
| KL for every finite product `SP^d` below `T^d`; the `d`-dim case split is Halpern–Läuchli | Thread A Thms Jᵈ, 2ᵈ | [paper] |
| `F_I(U₀)` survives `SP^d` | Thread A Cor 2.1 | [sketch] |
| KL for `SP^ω` | Thread A §3 | [open], dropped |

### 1.5 Refuted

| claim | refuted by |
|---|---|
| **Boldface Conjecture 11** (`Δ¹₂` UF ⇔ some `L[b]`-UF generates) | **Schilhan JSL 2022 Thm 1.3** (`𝔲 = ℵ₂`, so no `L[b]`-UF with `ℵ₁` generators generates) [source] |
| **Local Conjecture 11 / the splitting test** | Schilhan slides p. 20 [source, slides]; Schilhan Thm 1.3 + §2 below [paper]; **independently** #109 Cor 4 [x-checked] |
| "Unbounded + no Cohen over `L[a]` suffices" | #67 Cor 5 |
| `𝔰 = ℵ₁` forced | #70 model C |
| PR #99 Conj 5.2; uniform Lemma P; every named candidate killer | #105, #111, #109 |

## 2. The one-real case follows from Thm 1.3 (absoluteness remark)

**Remark 2.1. [paper, given the shape of Schilhan's ultrafilter as on
slides p. 15–16 and 36]** Let `⟨P_α : α ≤ ω₂⟩` be the CS iteration of `SP`
over `L` and `G` generic. Suppose (as the slides describe) the `Δ¹₂`
ultrafilter of `L[G]` is `U = ⋃_{α<ω₁} B_α^{L[G]}` for a sequence of
Borel codes `⟨B_α⟩ ∈ L` that is `Σ¹₂`-definable in `L`. Then in
`L[G↾1] = L[x]`, with `x` a single `SP`-generic real (so `x` splits
every infinite set in `L`), `U' = ⋃_α B_α^{L[x]}` is a lightface `Δ¹₂`
nonprincipal ultrafilter.

*Proof.* For `y ∈ L[x]`, "`y ∈ B_α`" is absolute between `L[x]` and
`L[G]`, so `U' = U ∩ L[x]`. Being in `U`, finite sets are not, and `U` is
closed under finite intersections and supersets; all three facts restrict
to `L[x]`. For `y ∈ L[x]`, `y` or `ω ∖ y` lies in `U`, hence in `U'`.
`y ∈ U' ⇔ ∃c (c ∈ L ∧ c` is a code in the `L`-sequence `∧ y ∈ B_c)` is
`Σ¹₂`, and an ultrafilter that is `Σ¹₂` is `Δ¹₂`. ∎

Neither `U'` nor `U` can be generated by an ultrafilter of `L`: `x`
splits every ground infinite set, so neither `x` nor `ω ∖ x` contains
one. So Schilhan's work already contains a counterexample to local
Conjecture 11 at `a = 0`, by two routes (slide p. 20 directly; Thm 1.3
plus Remark 2.1). This is the consistency statement of #109 Cor 4.

## 3. What is still ours, and what Schilhan's theorems imply

| our item | status | implied by Schilhan? |
|---|---|---|
| **Survival of one splitting real modulo the summable ideal**: a prescribed old ultrafilter `U₀ ∈ L` such that `F_I(U₀)` is a `Δ¹₂` UF in `L[x]` (#109 Cor 4 with #85 Thm 1.2) | [x-checked] | **The consistency statement, yes** (§2). **The mechanism, no.** His ultrafilter is a union of `ℵ₁` compact sets chosen against names. Ours is one `L`-ultrafilter, cut down by one fixed `F_σ` ideal: every piece `{X : A ∖ X ∈ I}`, `A ∈ U₀`, is an `I`-cone above a ground set. Both are unions of `ℵ₁` `L`-coded Borel sets (every `Σ¹₂` set is), but nothing in §§1–3 or the slides says his ultrafilter contains some `F_I(U₀)`, or is generated modulo any ideal. So "an old ultrafilter of `L` survives a splitting real modulo `I`" is ours. |
| **Steering** (KL below `T` for all continuous names) | [x-checked] | **No.** His Main Lemma 3.4 is an independence dichotomy for mutually Cohen generic tuples and their continuous images. KL is a decision for a *prescribed* `I`-positive set: a positive `A ⊆ A₀` and one side, uniformly on all branches of some `q ≤ p`. No derivation from one to the other was found. The two share a tool: both finite-product cases run through Halpern–Läuchli (his via Harrington's forcing proof; ours via the dense-set form SDᵈ). |
| **KL for finite products `SP^d`** (Thread A Thm 2ᵈ) | [paper] | **No**, for the same reason. His finite-product lemma (slides p. 21–22) gives `Δ¹₂` maximal independent sets after `SP^k`; our Cor 2.1 sketch gives the same *existence* for ultrafilters, so Cor 2.1's consistency content is in print, and only the `F_I(U₀)` mechanism is ours. |
| **Cichoń left half** (#70 Thm 1) | [paper], Codex J19 not sent | **The numbers, yes** (1912.09138 Thms 1.4 and 7.1; #70 Remark 1a already said so). **The local witnesses, no**: that `L[a]`'s reals are unbounded and `L[a]`'s meagre and null sets cover `2^ω` uses our dominating-real kill (#66 Thm 3) and the Cohen and random kills. |
| Dominating-real kill for an *arbitrary* real dominating `L[a]` (#66 Thm 3) | [paper], J17 not sent | **No**, as far as read. |
| Laver, Mathias kills; `W₁` has no `Δ¹₂` UF (#63, #64) | [paper] | No. |
| Density-zero obstruction (#77 Thm B) | [paper] | No. |

**One warning from the slides that bears on our plan.** Slide p. 25 says
the countable *product* of `SP` has no `Δ¹₂` `E₁`-transversal. That is a
different hypergraph, so it does not refute O2 of the plan (products for
ultrafilters), but it shows Thread B's product route was not the safe
choice we took it to be. Schilhan used the iteration. Thread A §3 found
our own wall for `SP^ω` independently.

## 4. Lightface or boldface (old Q4)

Settled at the level of statements: Schilhan's Thm 1.3 and slide p. 36
state the ultrafilter with no parameter, and the recursion runs in `L`,
so it is lightface `Δ¹₂`. [source, statement] Our `F_I(U₀)` is lightface
by #85 Thm 1.2(a) with the convention added after Codex J23. [x-checked]

## 5. Corrections made in this PR, and one hand-off

Every note from PR #70 on that called Q7.1 open now carries a dated
correction pointing here (per `STEERING-IN-SEVERAL-DIMENSIONS.md` §4):

1. `NAMEABLE-ULTRAFILTER-CICHON.md` (#70): §0, §3 (after Prop 3, and the
   "next concrete attack"), §4 table; and its checklist.
2. `SUMMABLE-TWIST-AFTER-SPLITTING.md` (#85) §4 and the stale status row
   "Survival modulo `I` after `SP` below `T`: open" (answered by #109).
3. `KILLER-HUNT.md` (#109) §3.2 "What it does not give".
4. `ULTRAFILTER-PROGRAMME-PLAN.md` (#114): a status banner, the summary,
   §1.2 row, Q1, O2.
5. `NUMEROSITY-AND-CH.md` (#56) Conjecture 11 statement: marked refuted
   (boldface) in print.
6. `FUTURE-WORK.md`: the Q7.1 line, and the remaining open items below.
7. `reviews/CODEX-REVIEW-QUEUE.md` row J19: Prop 3 is answered in print.
8. `CH-MASTER-STATUS.md`: line 3, §3, Thread C box.

**Hand-off (not edited here, because the J21/J22 fix thread is editing
them):** `SPLITTING-REAL-AND-ULTRAFILTERS.md` (§"Relation to Schilhan's
Question 7.1", about line 370), its checklist (lines 44, 53), and
`SPLITTING-FORCING-AND-ULTRAFILTERS.md` §4 (lines 315–325, 360). Each
should get the same one-line correction: Q7.1 is answered by Schilhan,
JSL 87 (2022) Thm 1.3, and the one-real case is on his 2020 slides p. 20;
see this note.

## 6. Open ends, moved to `FUTURE-WORK.md`

None of these starts a thread. They are recorded so the line can stop.

1. **Conjecture 11′** (Q2 of the plan): a `Δ¹₂(a)` UF exists iff some
   `L[b]`-ultrafilter generates an ultrafilter modulo some analytic
   P-ideal. Schilhan's P-point is the natural test: is it of the form
   `F_J(W)` for an `L`-ultrafilter `W` and an analytic P-ideal `J`?
2. **Does `F_I(U₀)` itself survive the `ω₂` iteration of `SP`?** That
   would give our mechanism in Schilhan's model. Needs "KL inside `F`"
   and a limit-stage argument (old Thread B′).
3. **KL for `SP^ω`**: blocked where Halpern–Läuchli fails for infinitely
   many trees (Thread A §3).
4. **`𝔞`**: is `𝔞 = ℵ₂` consistent with a `Δ¹₂` ultrafilter?
5. **Read Schilhan JSL 2022 §4 onward and the thesis §4.5.2** for the
   proof of Thm 1.3, the P-point claim, and whether his ultrafilter is
   built stage by stage. The fetch tool could not reach them; a human
   with the PDF can.
6. Codex rows still unsent for this line: J17, J18, J19 (left half),
   J14–J16, J32. J21/J22 FIXes are with their own thread.

## Sources

- J. Schilhan, *Tree forcing and definable maximal independent sets in
  hypergraphs*, J. Symb. Logic 87(4) (2022) 1419–1458,
  doi:10.1017/jsl.2022.36, arXiv 2009.06445. §§1–3 read verbatim
  (arXiv v1, v2 and the Cambridge PDF); §4 onward not reached.
- J. Schilhan, *Definability of maximal families of reals in forcing
  extensions*, KGRC seminar slides, 2020-10-01. Read in full.
- J. Schilhan, *Coanalytic ultrafilter bases*, Arch. Math. Logic 61
  (2022) 567–581, arXiv 1912.09138 (as cited in PR #70).
- J. Schilhan, *Some combinatorial properties of splitting trees*, Bull.
  Pol. Acad. Sci. Math. 70 (2022), arXiv 2106.07511 (read by Thread A).
- J. Schilhan, PhD thesis, Univ. Wien 2020: not readable by the tool.
- The project notes listed at the top, and the Codex reports J21, J22,
  J23, J33 (`reviews/reports/`).
