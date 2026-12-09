# What a nameable ultrafilter forces on Cichoń's diagram

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Status checklist: NAMEABLE-ULTRAFILTER-CICHON-CHECKLIST.md.
Follow-up to `DOMINATING-REAL-KILLS-ULTRAFILTERS.md` (PR #66) and
`RANDOM-REAL-AND-ULTRAFILTERS.md` (PR #67). Written 2026-11-30, three
passes, then written up.

Tags as in the earlier notes: **[paper]** argued here, self-checked only;
**[source]** statement read in the named source on 2026-11-30;
**[classical]** standard, recalled and not re-read; **[open]**.

Throughout, `a` is a real and `U` is a nonprincipal ultrafilter on `ω`
that is `Δ¹₂(a)`, i.e. "nameable with parameter `a`". (A `Σ¹₂(a)`
ultrafilter is automatically `Δ¹₂(a)`, since `X ∉ U ⇔ ω ∖ X ∈ U`.)

## 0. In plain language

Cichoń's diagram lists ten ways of asking "how many reals does it take?"
(to be unbounded, to cover the line by meagre or null sets, and so on).
Under CH all ten answers are `ℵ₁`. Without CH they can be pulled apart.

**Result.** A nameable ultrafilter splits the diagram cleanly in half.

- **The left half is forced down to `ℵ₁`** (Theorem 1):
  `add(N) = add(M) = cov(N) = cov(M) = 𝔟 = ℵ₁`. And this is witnessed by
  the nameable world itself: the `ℵ₁` reals of `L[a]` are unbounded, and
  the `ℵ₁` meagre sets and `ℵ₁` null sets coded in `L[a]` each cover the
  whole line. So "CH holds for the left half" in the strongest possible
  form: `L[a]`, which satisfies CH, is already big enough for every
  left-hand question.
- **The right half is left free** (Section 2). `non(M)`, `non(N)`, `𝔡`,
  `cof(M)`, `cof(N)` and the continuum itself can all be `ℵ₁` (in `L`, or
  the Sacks model), or `𝔡 = cof = ℵ₂` with the `non`'s at `ℵ₁` (Miller
  model), or all of them `ℵ₂` (the `𝔲 < 𝔰` model), always with a nameable
  ultrafilter present.
- **The ultrafilter number `𝔲` is the open edge** (Section 3). In every
  model where we know a nameable ultrafilter exists, `𝔲 = ℵ₁`. Whether
  that is forced is exactly an open question that Schilhan asked in 2019
  (his Question 7.1). What is forced is the Borel shadow `𝔲_B = ℵ₁`.
  `𝔯` reduces to the "splitting test" left open by PR #67. `𝔰` is not
  forced: it can be `ℵ₂`.

> **Correction (2026-12-01, synthesis note).** Question 7.1 is **not**
> open: Schilhan answered it himself in *Tree forcing and definable
> maximal independent sets in hypergraphs*, J. Symb. Logic 87 (2022),
> Thm 1.3 (arXiv 2009.06445): after the `ω₂` countable-support iteration
> of splitting forcing over `L`, `𝔯 = 𝔲 = 𝔦 = ℵ₂` and there is a `Δ¹₂`
> ultrafilter. So `𝔲` and `𝔯` are **not** forced to `ℵ₁`, and boldface
> Conjecture 11 is false. The search of 2026-11-30 missed this paper. See
> [NAMEABLE-ULTRAFILTERS-SYNTHESIS.md](NAMEABLE-ULTRAFILTERS-SYNTHESIS.md).

**Bearing on "CH is meaningless".** The nameable ultrafilter does not
decide CH. What it pins down is a precise CH-shaped fragment: the
statements that say "the nameable world `L[a]` is not small compared
to `V`" (left half). Every statement that says "`V` has many reals"
(right half, and `c` itself) stays free. So the definability assumption
speaks only about the *gap between `L[a]` and `V`*, not about the size
of the continuum. That fits the reading that CH as such is not
determined by anything natural at this level: the part of "CH" that
definability can reach is a statement about one inner model's reals
being sufficient, and it holds equally well with `c = ℵ₂`.

## 1. Pass 1: the left half is `ℵ₁`

**Ingredients.**

- (K1) PR #66 Thm 3 **[paper]**: if a real dominates `ω^ω ∩ L[a]`, there
  is no `Δ¹₂(a)` ultrafilter.
- (K2) PR #66 Prop 4 **[paper]**: if a real is Cohen over `L[a]`, there is
  no `Δ¹₂(a)` ultrafilter. The proof works in any `V` containing the Cohen
  real. Also: if `ω₁^{L[a]} < ω₁`, a Cohen real over `L[a]` exists.
- (K3) PR #67 Thm 1 **[paper; = Schilhan Cor 6.4, source]**: if a real is
  random over `L[a]`, there is no `Σ¹₂(a)` ultrafilter. (PR #67 was still
  open on 2026-11-30. The statement is Schilhan's Cor 6.4, read in full
  text, so K3 does not depend on PR #67 merging.)
- (CH) `L[a] ⊨ 2^ω = ω₁` **[classical]**.
- (Cichoń) `add(N) ≤ add(M) ≤ 𝔟` and `add(M) ≤ cov(M)` **[classical:
  Miller 1981 for add(M) ≤ 𝔟; Bartoszyński / Raisonnier–Stern for
  add(N) ≤ add(M)]**.

**Theorem 1 (left half). [paper, from K1–K3]** If there is a `Δ¹₂(a)`
nonprincipal ultrafilter, then

1. `ω₁^{L[a]} = ω₁`, so `L[a]` has exactly `ℵ₁` reals in `V`;
2. `ω^ω ∩ L[a]` is unbounded, so `𝔟 = ℵ₁`;
3. the meagre Borel sets coded in `L[a]` cover `2^ω`, so `cov(M) = ℵ₁`;
4. the null Borel sets coded in `L[a]` cover `2^ω`, so `cov(N) = ℵ₁`;
5. `add(M) = add(N) = ℵ₁`;
6. consequently `𝔭 = 𝔱 = 𝔥 = ℵ₁` (all `≤ 𝔟`) and `MA_{ℵ₁}` fails.

*Proof.* (1) If `ω₁^{L[a]} < ω₁`, K2 gives a Cohen real over `L[a]`,
which kills `U`. So `ω₁^{L[a]} = ω₁`, and by (CH) in `L[a]` its reals
have size `ℵ₁` in `V`.

(2) By K1 no real dominates `ω^ω ∩ L[a]`, so this family is unbounded,
and it has size `ℵ₁` by (1).

(3) A real `x` is Cohen over `L[a]` iff it avoids every meagre Borel set
coded in `L[a]` (the dense open sets of Cohen forcing in `L[a]` are
exactly the complements of the closed nowhere dense sets coded there,
and every meagre set is inside a countable union of those). By K2 no real
is Cohen over `L[a]`, so these `ℵ₁` meagre sets cover `2^ω`.

(4) Same with random reals and null `G_δ` sets coded in `L[a]`, using K3.

(5) `add(M) ≤ 𝔟 = ℵ₁` and `add(N) ≤ add(M)`.

(6) `𝔭 ≤ 𝔱 ≤ 𝔥 ≤ 𝔟` **[classical]**, and `MA_{ℵ₁}` implies `𝔭 > ℵ₁`. ∎

**The case `ω₁^{L[a]} < ω₁`.** It is vacuous: Theorem 1(1) says no
`Δ¹₂(a)` ultrafilter exists there at all. So, e.g., if `ω₁` is
inaccessible in `L[a]` for every real `a` (as after Lévy-collapsing an
inaccessible), there is no boldface `Δ¹₂` ultrafilter. This also
re-derives Schilhan's remark in Cor 6.4 ("a `Δ¹₂(r)` ultrafilter implies
`ω₁ = ω₁^{L[r]}`") from the Cohen case alone.

**Remark 1a (comparison with NUMEROSITY Cor 19).** Cor 19 of
`NUMEROSITY-AND-CH.md` already had `𝔟 = cov(M) = cov(N) = ℵ₁`, through
Schilhan's Thm 7.1 (`cov(M), cov(N), 𝔟 ≤ 𝔲_B`) and his Thm 1.4 (a `Δ¹₂`
ultrafilter gives a `Π¹₁` ultrafilter base, so `𝔲_B = ℵ₁`). Theorem 1 is
the *local* version: it names the `ℵ₁`-sized witnesses (all from `L[a]`,
the same model the parameter lives in) and adds the two additivity
numbers. The two proofs are independent: Theorem 1 uses only the three
kill theorems K1–K3.

**Remark 1b (what the left half "is").** Each left-hand invariant
measures how much `V` adds over a small model in a *uniform* way: a
dominating real, a Cohen real, a random real. Each of those, over
`L[a]`, has a homogeneity (bit flips, tail flips, the Laver
interleaving of PR #64) that lets it confuse a definable ultrafilter.
So the left half is exactly what the "kill" theorems reach.

## 2. Pass 2: the right half is free

**Lemma 2 (ground P-points stay nameable). [paper]** Let `W ∈ L` be a
`Δ¹₂` P-point of `L`, defined there by a `Σ¹₂` formula `φ`. Suppose
`V ⊇ L` and `W` generates an ultrafilter `Ŵ` in `V`. Then `Ŵ` is a
lightface `Δ¹₂` ultrafilter in `V`. The same holds relative to `a`
with `L[a]` in place of `L`.

*Proof.* `x ∈ Ŵ ⇔ ∃y (y ∈ L ∧ φ(y) ∧ y ⊆ x)`. "`y ∈ L`" is `Σ¹₂`
**[classical]**, and for `y ∈ L`, `φ(y)` has the same truth value in `L`
and `V` (Shoenfield). So `Ŵ` is `Σ¹₂`, hence `Δ¹₂` since it is an
ultrafilter. ∎

`L` has a `Δ¹₂` P-point: build it along the `Σ¹₂`-good well-order of
`L`'s reals **[classical]**; Schilhan Thm 1.1 even gives a `Π¹₁` base
**[source]**.

**Model A: `L` and the `ω₂` Sacks model.** All ten invariants `ℵ₁`;
`c = ℵ₁` in `L`, `c = ℵ₂` in the Sacks model. A nameable ultrafilter
exists in both: in `L` trivially, in the Sacks model by Lemma 2
**[NUMEROSITY Thm 3.3; one step checked there, iteration recalled]**.

**Model B: the `ω₂` Miller model** (countable-support iteration of
rational perfect set forcing over `L`).

- Miller forcing preserves P-points (Miller 1984, *Rational perfect set
  forcing*) **[classical, recalled; Guzmán–Kalajdzievski §4 cite it the
  same way, read only in summary]**, and countable-support iterations of
  proper P-point-preserving forcings preserve P-points (Blass–Shelah 1987
  **[classical; Bräuninger–Mildenberger cite "[8, Lemma 3.2]" for the
  one-step form, source]**). So every `L`-P-point generates an
  ultrafilter, and by Lemma 2 **there is a lightface `Δ¹₂` ultrafilter**.
- `𝔡 = c = ℵ₂`: each Miller real is unbounded over the previous stage,
  and every `ℵ₁`-sized family of reals appears at a stage `< ω₂`
  **[classical]**. So `cof(M) = cof(N) = ℵ₂`.
- `non(M) = non(N) = ℵ₁`: Miller forcing preserves non-meagre and
  positive-outer-measure ground sets (Bartoszyński–Judah §7.3)
  **[classical, recalled]**.
- Also `𝔲 = 𝔯 = 𝔰 = ℵ₁` (by the generating P-point and `𝔰 ≤ non(M)`)
  and `𝔤 = ℵ₂` (Blass) **[classical, recalled]**.

**Verdict on the steering session's recalled claim:** confirmed at the level
of recalled classical theorems plus Lemma 2, which is new here and
short. A nameable ultrafilter is compatible with `𝔡 = c = ℵ₂`.

**Model C: a `𝔲 < 𝔰` model.** Guzmán–Kalajdzievski (*The ultrafilter
and almost disjointness numbers*, arXiv 2012.02306) give "a simple proof
of a result of Blass and Shelah that the inequality `𝔲 < 𝔰` is
consistent", and say of their iterations: "we will prove that the
forcings preserve all P-points of the ground model" **[source, abstract
and introduction read verbatim; proofs not read; §5 Prop 55 and Cor 56
checked by Codex J19]**. Bräuninger–
Mildenberger's iteration likewise "preserves any P-point from the ground
model" (their Lemma 3.2(A), CH ground) **[source, statement]**. Starting
over `L`:

- an `L`-P-point generates an ultrafilter, so a lightface `Δ¹₂`
  ultrafilter exists (Lemma 2);
- `𝔰 = ℵ₂`, and `𝔰 ≤ non(M), non(N), 𝔡` **[classical]**, so the whole
  right half is `ℵ₂ = c`.

*Why `𝔰 = ℵ₂` in each construction* (added after Codex J19 item 5, which
asked for the argument rather than the citation alone):

- *Guzmán–Kalajdzievski.* Their §5 (Prop 55: one step preserves ground
  P-points; Cor 56: so does the countable-support iteration) is an
  `ω₂`-length CS iteration of proper forcings over a GCH ground, here
  `L`, in which stage `α` adds a pseudointersection `x_α` of an
  ultrafilter `U_α` of the intermediate model `L[G_α]` **[source, via
  Codex J19; we have not read the proofs]**. *Absorption:* each
  intermediate model satisfies CH and the iteration has the `ℵ₂`-c.c.,
  so any family `F` of `ℵ₁` reals of the final model already lies in
  some `L[G_α]`, `α < ω₂` **[classical]**. *Unsplit:* for each `f ∈ F`
  one of `f`, `ω ∖ f` is in `U_α`, so `x_α ⊆* f` or `x_α ⊆* ω ∖ f`; thus
  no member of `F` splits `x_α`, and `F` is not a splitting family. So
  `𝔰 ≥ ℵ₂ = c`.
- *Bräuninger–Mildenberger.* Their main theorem (Thm 1.1) gives, over a
  CH ground, a model with `c = ℵ₂` and a simple `P_{ℵ₂}`-point `W`, that
  is, an ultrafilter with a `⊆*`-descending base `⟨w_ξ : ξ < ω₂⟩`; their
  Lemma 3.2(A) gives preservation of every ground P-point **[source:
  statements read, via Codex J19]**. The preservation lemma is what makes
  the `L`-P-point generate; it is the simple `P_{ℵ₂}`-point that makes
  `𝔰` large. Let `F` be a family of fewer than `ℵ₂` sets. For each `f ∈ F`
  pick the side `c_f ∈ {f, ω ∖ f}` that lies in `W`, and `ξ_f < ω₂` with
  `w_{ξ_f} ⊆* c_f`. As `ℵ₂` is regular, `ξ* = sup_f ξ_f < ω₂`, and
  `w_{ξ*} ⊆* c_f` for every `f`. So `w_{ξ*}` is split by no member of
  `F`, and `𝔰 = ℵ₂`. **[paper]**

Either construction over `L` gives the row, with the lightface
ultrafilter from Lemma 2. This supports the four listed patterns only;
it is not a claim that every right-half pattern is attainable.

**Theorem 2 (the right half is free). [paper, from the models]** Each of
these patterns occurs together with a `Δ¹₂` nonprincipal ultrafilter:

| model | `non(M)` | `non(N)` | `𝔡` | `cof(M)`, `cof(N)` | `c` | `𝔰` | `𝔲` |
|---|---|---|---|---|---|---|---|
| `L` | ℵ₁ | ℵ₁ | ℵ₁ | ℵ₁ | ℵ₁ | ℵ₁ | ℵ₁ |
| `ω₂` Sacks | ℵ₁ | ℵ₁ | ℵ₁ | ℵ₁ | ℵ₂ | ℵ₁ | ℵ₁ |
| `ω₂` Miller | ℵ₁ | ℵ₁ | ℵ₂ | ℵ₂ | ℵ₂ | ℵ₁ | ℵ₁ |
| `𝔲 < 𝔰` (GK / BM) | ℵ₂ | ℵ₂ | ℵ₂ | ℵ₂ | ℵ₂ | ℵ₂ | ℵ₁ |

The left half is `ℵ₁` in every row (Theorem 1). So with a nameable
ultrafilter, Cichoń's diagram is: left column and `𝔟` at `ℵ₁`; right
column and `𝔡` free in at least these four patterns.

*Not covered* **[open, not attempted]**: right-half patterns where
`non(M)` and `non(N)` differ, or `non(M) = ℵ₂ > 𝔡`; and `c ≥ ℵ₃`
(the side-by-side Sacks product is the natural candidate, recalled to
preserve P-points, unchecked).

## 3. Pass 3: `𝔲`, `𝔯` and `𝔰`

**`𝔰`: not forced.** Model C has a `Δ¹₂` ultrafilter and `𝔰 = ℵ₂`.

**`𝔲`: equivalent to Schilhan's open question.**

**Proposition 3. [paper, from Schilhan Thm 1.4, source]** The following
are equivalent:

1. there is a boldface `Δ¹₂` nonprincipal ultrafilter and `𝔲 > ℵ₁`;
2. there is a boldface `Π¹₁` ultrafilter base and `𝔲 > ℵ₁`.

*Proof.* (2 ⇒ 1): if `B` is a `Π¹₁(a)` base, `x ∈ U ⇔ ∃y ∈ B (y ⊆ x)` is
`Σ¹₂(a)`, so `U` is `Δ¹₂(a)`. (1 ⇒ 2): Schilhan Thm 1.4 (`Δ¹_{n+1}(r)`
ultrafilter iff `Π¹_n(r)` ultrafilter base; the base is for a different
ultrafilter, `U ⊗ U`, which does not matter here). ∎

Schilhan's Question 7.1 **[source, verbatim]**: "Is it consistent that
`𝔲_B < 𝔲`? Is it consistent that there is a `Π¹₁` ultrafilter base while
`ℵ₁ < 𝔲`?" By Proposition 3 the second half is exactly our question
"does a nameable ultrafilter force `𝔲 = ℵ₁`?" (the boldface version of
his question; his statement is ambiguous between lightface and boldface,
and both readings are open as far as a search on 2026-11-30 found).
So item (3) of the brief is a **published open problem** and is not
settled here. **[Correction 2026-12-01: wrong. Both halves are answered
"yes, consistent" by Schilhan, JSL 87 (2022) Thm 1.3, lightface. See
the correction in §0 and the synthesis note.]** What is forced:

- `𝔲_B = ℵ₁` (Schilhan's remark plus Thm 1.4) **[source]**, which is the
  "Borel shadow" of `𝔲 = ℵ₁`.
- If the local Conjecture 11 holds (`U` is generated by an ultrafilter of
  some `L[b]`), then `𝔲 = ℵ₁`, since `L[b] ⊨ CH` and `ω₁^{L[b]} = ω₁` by
  Theorem 1(1). So **a model with a `Δ¹₂` ultrafilter and `𝔲 = ℵ₂` would
  refute Conjecture 11** and answer Schilhan's question at the same time.

**`𝔯`: reduces to the splitting test.**

**Proposition 4. [paper]** Suppose that, for every real `a`, a real
splitting every infinite set in `L[a]` kills every `Δ¹₂(a)` ultrafilter
(the "splitting test" of PR #67 Remark 6, with a positive answer). Then a
`Δ¹₂(a)` ultrafilter forces `𝔯 = ℵ₁`.

*Proof.* With `U` given, no real splits all of `[ω]^ω ∩ L[a]`, i.e. that
family is reaping. It has size `ℵ₁` by Theorem 1(1). So `𝔯 ≤ ℵ₁`. ∎

Conversely, any model with a `Δ¹₂(a)` ultrafilter and `𝔯 = ℵ₂` would
have a real splitting `L[a]` (since `|[ω]^ω ∩ L[a]| = ℵ₁ < 𝔯`) and so
answer the splitting test negatively and refute local Conjecture 11.
Since `𝔟, cov(M), cov(N) ≤ 𝔯 ≤ 𝔲` **[classical]**, Theorem 1 is
consistent with either answer.

**What blocks a direct proof (why three passes did not settle `𝔯`).**
For `x` splitting `L[a]`, `U ∩ L[a][x]` is ordinal-definable from `a` in
`L[a][x]` (Shoenfield), using `a` as its only parameter. The Cohen, random and Silver kills use that `L[a][x]` is a
*homogeneous* extension of `L[a]`, so `OD_a` sets cannot tell `x` from a
flipped copy. A bare splitting real carries no homogeneity: `L[a][x]` is
a Vopěnka extension of `HOD_a^{L[a][x]}`, and the Vopěnka algebra is not
homogeneous in general. Every known kill needs some symmetry of this
kind. **[paper, heuristic]**

**Next concrete attack.** *[Superseded 2026-12-01: Schilhan JSL 2022
Thm 1.3 built this model, by an `ω₂` CS iteration of splitting forcing
over `L`, with no coding step. See the synthesis note.]* Build the counterexample side: a
countable-support iteration over `L` that preserves *no* ground P-point
(so adds splitting reals over every `L[a]`) yet carries a `Π¹₁`
ultrafilter base whose members are added along the iteration, with the
base made definable by coding it into the iteration, the way
projective witnesses for other invariants are built over `L` (the
Fischer–Friedman–Zdomskyy style of construction used in PR #53).
Schilhan's Thm 5.1 does not help directly: there the ultrafilter is
still generated by `U^L`. If such a construction works,
it refutes Conjecture 11 and answers Schilhan 7.1. The positive side
(proving `𝔯 = ℵ₁`) needs a symmetry argument for arbitrary splitting
reals, which no known method supplies.

## 4. Status

| item | status |
|---|---|
| Thm 1: `add(N) = add(M) = cov(N) = cov(M) = 𝔟 = ℵ₁`, local witnesses in `L[a]` | proved from PR #66 Thm 3, Prop 4 and Schilhan Cor 6.4 / PR #67 Thm 1 |
| `ω₁^{L[a]} < ω₁` case | vacuous: no `Δ¹₂(a)` ultrafilter there |
| Lemma 2: generating ground P-point is `Δ¹₂` | proved |
| Miller model: `Δ¹₂` ultrafilter with `𝔡 = c = ℵ₂` | confirmed (classical preservation theorems, recalled) |
| Thm 2: right half free in four patterns | proved from the models; `𝔲 < 𝔰` row now with the absorption/unsplit (GK) and simple `P_{ℵ₂}`-point (BM) arguments for `𝔰 = ℵ₂` (Codex J19 FIX) |
| `𝔰` forced `ℵ₁`? | no (model C) |
| `𝔲` forced `ℵ₁`? | **no** (corrected 2026-12-01): Schilhan JSL 2022 Thm 1.3 answers Question 7.1; was listed as open |
| `𝔯` forced `ℵ₁`? | **no** (same source); the splitting test is answered negatively (PR #109 Cor 4; Schilhan's 2020 slides) |

## 5. Sources

- J. Schilhan, *Coanalytic ultrafilter bases*, arXiv 1912.09138 (Arch.
  Math. Logic 2022): Def 7.1 and Thm 7.1 (`𝔲_B`), Thm 1.4, Thm 1.1,
  Thm 5.1, Cor 6.4, Question 7.1. Full text read via agent on 2026-11-30.
- O. Guzmán, D. Kalajdzievski, *The ultrafilter and almost disjointness
  numbers*, arXiv 2012.02306: abstract and introduction read; §5 Prop 55
  and Cor 56 checked by Codex (J19).
- Bräuninger, Mildenberger, *A simple P_{ℵ1}-point and a simple
  P_{ℵ2}-point* (preprint, revised 2026-06): §1–3 statements read; main
  theorem (Thm 1.1), Lemma 3.2 and quoted Thm 3.3 checked by Codex (J19).
- A. Miller, *Rational perfect set forcing* (1984); A. Blass, S. Shelah,
  *There may be simple P_{ℵ1}- and P_{ℵ2}-points…* (1987);
  Bartoszyński–Judah, *Set Theory: On the Structure of the Real Line*
  §7.3: recalled, not re-read.
- PR #66 (`DOMINATING-REAL-KILLS-ULTRAFILTERS.md`), PR #67
  (`RANDOM-REAL-AND-ULTRAFILTERS.md`, branch `claude/project-thread-fiy7wq`),
  `NUMEROSITY-AND-CH.md` §2.4, §5b.
