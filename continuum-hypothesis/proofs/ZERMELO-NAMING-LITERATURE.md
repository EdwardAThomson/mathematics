# Literature check: naming over `V_{ω+ω}` and CH-and-naming §3

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-11-27. Checks `ZERMELO-UNIVERSE-NAMING.md` and
`CH-AND-NAMING.md` §3 (both from PR #40) against the literature. It does
not change either note.

How sure each source is:

- **[read]** means I read the statement in the source text.
- **[read, summary]** means an automated reader of the source reported it,
  and I did not see the sentence myself.
- **[standard]** means textbook material I did not look up for this note.

## 0. Verdict

- **The naming results themselves are not in the literature as far as I
  found.** That covers `Z(n)` as a rung, Theorems 1–3, 5 and 7, Corollary
  8, and all of the naming statements in CH §3: Propositions 2–7 read as
  facts about records. No source studies naming functions, Busy Beaver
  comparisons or records over `V_{ω+ω}`, or how forcing moves them. The
  same was true of the earlier rungs (`LITERATURE-SURVEY.md` §9).
- **The set-theoretic ingredients are known**, often in a stronger or more
  general form. These are the Takahashi hierarchy and its relation to
  Lévy's hierarchy, the failure of Collection in `V_{ω+ω}`, Zermelo not
  proving that `V_{ω+ω}` exists, the absoluteness and forcing facts in CH §3,
  and Woodin's `Σ²₁` absoluteness. The notes mostly tag these
  **[classical]** already, which is right. A few untagged steps are known,
  and the notes should cite them (§1 and §2 below).
- **Some intermediate results look like routine adaptations that I did not
  find stated anywhere.** These are the two-hierarchies lemma over
  `V_{ω+ω}` without Collection, Proposition 4 (Lévy-`Σ₁` over `V_{ω+ω}` =
  `Σ¹₁`) and Theorem 6 (`Δ₁^P` = computable from `Th_ω`). I would call them
  "apparently unstated, routine", not "new". A set theorist would not be
  surprised by any of them.
- **"Levels are not jumps".** The first version of §5a explained this by
  the failure of Collection. §5b of the current note withdraws that
  explanation and replaces it with nameability (Proposition 9). Both the
  old mechanism and the new one rest on classical facts. A bounded
  quantifier is absorbed only with Collection, which is why KP needs
  `Δ₀`-Collection (Barwise) [standard]. In a universe where every element
  is `Σ₁`-definable from a number (`Σ₁`-projectum `ω`), each Lévy level is
  c.e. in the truth set of the level below, which is fine-structure
  folklore [standard]. Over `HC` the `Σ_n` sets of numbers are the
  `Σ¹_{n+1}` sets, and over `L_{ω₁^CK}` the `Σ₁` sets are the `Π¹₁` sets
  (Spector–Gandy) [standard]. I did not find Proposition 9 stated in this
  form. Its content is close to known facts. What is new is the comparison
  table read as statements about naming.

## 1. `ZERMELO-UNIVERSE-NAMING.md`, item by item

| Item in the note | Status | Source |
|---|---|---|
| `V_{ω+ω}` is the least `V_λ` modelling Zermelo with choice; Z cannot prove `V_{ω+ω}` exists (§6) | known | [standard]. Related: Mathias, *Slim models* (2001), shows by a new method that Z cannot prove the hereditarily finite sets form a set, and gives other failures of Replacement [read, abstract] |
| Mac Lane set theory has the strength of finite-order arithmetic (bears on the "rung above all finite orders" reading, §5) | known as a consistency-strength fact | McLarty (2011) §2: "Equiconsistency of finite order arithmetic and all these named set theories follows from Mathias (2001)." The same section cites Mathias for MAC not proving "∀n ∈ ℕ, Pⁿ(ℕ) exists" [read] |
| Power-set-bounded hierarchy `Δ₀^P`, `Σ_n^P` (§5a, "Levels") | known definition | Takahashi (1972). Definitions as in Rathjen, *Power KP*, §2 [read]. The note's classes close only under number-bounded quantifiers, which is not quite Takahashi's `Σ^P` (closed under `∀x ∈ a`, `∀x ⊆ a`). The note says this. Cite Takahashi and say what differs. |
| Lemma: `Σ_n^P` = Lévy `Σ_{n+1}` over `V_{ω+ω}` | known over ZFC; over `V_{ω+ω}`, one direction known and the other apparently unstated | Takahashi (1972): `(Σ_n^P)^{ZFC} = Σ_{n+1}^{ZFC}` for `n ≥ 1`. McKenzie (2019), Thm 2.16, refines the base theories: `Σ_n^P ⊆ Σ_{n+1}` over S₁, which holds in `V_{ω+ω}`, and `Σ_{n+1} ⊆ Σ_n^P` over MOST = Mac + strong `Δ₀`-Collection (Cor. 2.5), which fails in `V_{ω+ω}` [read]. So the note's collapse argument for the second direction is the part that needs proving. I found no statement for `V_{ω+ω}`. |
| `Δ₀^P` formulas are absolute between `V_{ω+j}` and `V_{ω+ω}` (used in Thm 6) | known | [standard] absoluteness for "supertransitive" (transitive and closed under subsets) classes. Mathias (2001) uses this notion. I did not read the exact statement there. |
| `V_{ω+ω}` fails Collection (§5a, "not jumps") | known, and easy | Even `Δ₀`-Collection fails: `∀n ∈ ω ∃y (y` is the ordinal `ω+n)` has no bounding set. [standard] McKenzie (2019) and Mathias (2001) study exactly which fragments separate Mac from MOST/KP [read, McKenzie] |
| Prop 4: Lévy-`Σ₁` sets of numbers over `V_{ω+ω}` = `Σ¹₁` | apparently unstated, routine | The model is the classical fact that `Σ₁` over `H(ω₁)` is `Σ¹₂`, and `Σ₁` over `L_{ω₁^CK}` is `Π¹₁` (Spector–Gandy) [standard]. The bounded rank is the only change. The proof sketch looks right to me. |
| Thm 6: `Δ₁^P` over `V_{ω+ω}` = computable from `Th_ω` | apparently unstated, routine | follows from the absoluteness row above. Not found. |
| Thm 1, `Z` above all finite orders | naming form not found | The truth-theoretic core (`Th_ω` is definable over `V_{ω+ω}`) is [standard] |
| Thm 2 / vacuity remark / Thm 7 / Cor 8, the internal shape of the rung | not found | — |
| "Levels are not jumps"; §5b Prop 9 (nameable universes have jump levels) and the `V_ω` / `L_{ω₁^CK}` / `HC` table | ingredients classical, naming form not found | see §0. The note's §5b already tags the HC and KP facts **[classical]**, which is right. |
| Open item: `Δ_n` sets for `n ≥ 2`; guess under `V = L`: reals of `L_{σ_n}` | not found; guess has good precedent | In `L`, the reals at each projective level of definability form initial segments of `L`'s reals, by the good `Σ¹₂` well-order (e.g. the `Δ¹₂` reals of `L` are `L_{δ¹₂} ∩ ℝ`) [standard]. Kanovei–Lyubetsky (2020) is the nearest work on *sets of definable reals at finite orders* (Tarski's `D^k_m`). Their Theorem 2: there is a forcing extension of `L` where the reals definable in `M`-th order arithmetic are exactly `P(ω) ∩ L`. Their Theorem 3 relates `D¹_m` to `∈`-definability over `H_{ω_m}` [read, summary]. Their results show the *finite-order* definable reals can be moved around freely by forcing. That supports the note's "without `V = L`, no description by ordinals alone". Nothing there is about `V_{ω+ω}` itself. |

## 2. `CH-AND-NAMING.md` §3

| Item | Status | Source |
|---|---|---|
| Weakly homogeneous forcing: the trivial condition decides sentences with ground parameters; forcing relation definable by recursion on formulas | known | [standard] Kunen, Jech (forcing theorem; homogeneity lemma) |
| Linear size of the forcing translation | folklore, not found written with a size bound | The recursive definition of `⊩` adds a bounded amount per connective, which is clear from any textbook presentation. No source states a symbol count. Open item 3 of the note stands. |
| Prop 2 ingredients: countable conditions → σ-closed, no new reals, forces CH | known | [standard] Jech, *Set Theory*, ch. 15 |
| Prop 3 ingredients: Cohen reals, ccc, nice names | known | [standard] Kunen ch. VII |
| Props 2–3 as bounds on naming functions (order goes up by 0 or 1) | not found | the counting of name orders is elementary, but nobody states it for naming |
| Prop 4 / 6: `L`'s reals are `Σ¹₂` in `L[G]`; `L`'s third-order structure is definable in `L[G]`'s | ingredients known | Shoenfield absoluteness [standard]. Ground-model definability in general: Laver (2007), Woodin; set-theoretic geology (Fuchs–Hamkins–Reitz 2015) [standard] |
| Prop 4 / 6 as "records change" | not found | — |
| Prop 5 last remark (truth of `V_{ω+ω}^L` not definable over `V_{ω+ω}^{L[G]}`) | not found; argument looks right | uses homogeneity plus Tarski. The forcing relation has to be definable from the truth of `V_{ω+ω}^L` at the same level. That is true because the names live in `V_{ω+ω}` (as Prop 5 says). |
| Prop 7, first bullet: projective (second-order) truth is forcing-invariant with a proper class of Woodin cardinals | known | Woodin. Written up in Larson, *The Stationary Tower* (2004) [standard] |
| Prop 7, second bullet: `Σ²₁` absoluteness among CH models with measurable Woodins | known | Woodin's `Σ²₁` absoluteness theorem. Larson (2004) [standard]. The precise hypothesis should be checked against Larson before the note relies on "proper class of measurable Woodins". Some statements use a measurable Woodin cardinal and restrict to forcing extensions of size below it. |
| Prop 7, third bullet: `2^ℵ₀ ≤ ℵ₂` is `Σ²₁` and not absolute | known in substance | [standard] |
| "With large cardinals, CH stabilises the first third-order level" | known as set theory, new as a naming statement | This is the standard reading of Woodin's theorem, that CH is a maximal `Σ²₁` theory. The naming version is the note's. |

## 3. What looks new

Everything that is a statement about **naming records or naming
functions**, in both notes, as before in this project:

1. `Z` as a rung strictly between "all finite orders" and Rayo, with the
   fine ladder of truth steps inside it.
2. The decomposition `Z_1 ≈ BB^{Th_ω} < U⁺ < … < Z_2 < Z_3 < …`, and the
   §5b comparison of level structure across `V_ω`, `L_{ω₁^CK}`, `HC` and
   `V_{ω+ω}` as naming rungs. One consequence is that naming over the KP
   universe is the `Π¹₁` rung followed by `ω` jumps.
3. The forcing bounds on `N_k`, `Z` and Rayo (Props 2, 3, 5) and the
   record-change results (Props 4, 6).
4. The CH-dependent naming formula of 1,147 symbols (CH §1). This is not
   covered by the steering session's brief, but I also saw nothing like it.

The intermediate set-theoretic lemmas listed as "apparently unstated,
routine" in §1 should be presented as adaptations of Takahashi and of the
classical `H(ω₁)` argument, not as new results.

## 4. Suggested citations to add (for the CH thread)

- Zermelo note §5a, Lemma: cite Takahashi (1972) and McKenzie (2019) Thm
  2.16. Say the direction `Σ_{n+1} ⊆ Σ_n^P` is proved in the literature
  over MOST, which `V_{ω+ω}` does not satisfy, so the collapse argument is
  needed.
- Zermelo note §5a, Prop 4: say it is the `V_{ω+ω}` analogue of
  "`Σ₁(H(ω₁)) = Σ¹₂`".
- Zermelo note §5 / §7: cite Mathias (2001) and McLarty (2011) §2 for Mac
  Lane set theory ≈ finite-order arithmetic in strength.
- Zermelo note §8 item 1: cite Kanovei–Lyubetsky (2020) as related work on
  definable reals at finite orders.
- CH note Prop 7: cite Larson (2004) and check the exact hypothesis of
  `Σ²₁` absoluteness.

## 5. Limits of this check

- Mathias, *The strength of Mac Lane set theory* (APAL 110, 2001,
  107–234) is behind a paywall. I did not read it, and know it only through
  McLarty, McKenzie and Rathjen. It is long (128 pages) and is the most
  likely place for a `V_{ω+ω}` definability fact I missed, especially in
  §9 on Mac Lane and type theory.
- *Slim models* was read only as its abstract.
- Mathias, *Weak systems of Gandy, Jensen and Devlin*, was read for about
  half its length. It has models of weak systems inside `V_{ω+ω}` (Model 11
  is `V_{ω+ω} ∩ HC`), but nothing on definable sets of numbers.
- Googology wiki pages are unreachable from here, as in earlier surveys.
  A "Rayo over `V_{ω+ω}`" variant may have been discussed informally
  there.
- No searching was done in MathSciNet or zbMATH.

## Sources

- M. Takahashi, "Δ̃₁-definability in set theory", in *Conference in
  Mathematical Logic, London '70*, LNM 255, Springer (1972), 281–304
  (cited via McKenzie and Rathjen).
- A. R. D. Mathias, "The strength of Mac Lane set theory", *Ann. Pure
  Appl. Logic* 110 (2001), 107–234 (not read).
- A. R. D. Mathias, "Slim models of Zermelo set theory", *J. Symbolic
  Logic* 66(2) (2001), 487–496.
  <https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/slim-models-of-zermelo-set-theory/5E6B141EDAA3999AB0642F0EA8F9288C>
- A. R. D. Mathias, "Weak systems of Gandy, Jensen and Devlin", preprint.
  <https://ddd.uab.cat/pub/prepub/2005/hdl_2072_2150/pr614.pdf>
- Z. McKenzie, "On the relative strengths of fragments of collection",
  *Math. Logic Quarterly* (2019), arXiv:1806.08500.
  <https://arxiv.org/pdf/1806.08500>
- M. Rathjen, "Power Kripke–Platek set theory and the axiom of choice",
  arXiv:1801.01897. <https://arxiv.org/pdf/1801.01897>
- C. McLarty, "The large structures of Grothendieck founded on finite order
  arithmetic", arXiv:1102.1773. <https://arxiv.org/pdf/1102.1773>
- V. Kanovei, V. Lyubetsky, "On the 'definability of definable' problem of
  Alfred Tarski", *Mathematics* 8(12) (2020), 2214.
  <https://mdpi.com/2227-7390/8/12/2214>
- P. Larson, *The Stationary Tower: Notes on a Course by W. Hugh Woodin*,
  AMS University Lecture Series 32 (2004) (not reread here).
- FOM posts: Mathias, 6 Mar 2006
  <https://cs.nyu.edu/pipermail/fom/2006-March/010157.html>; Forster, 21
  Dec 2009 <https://cs.nyu.edu/pipermail/fom/2009-December/014260.html>.
