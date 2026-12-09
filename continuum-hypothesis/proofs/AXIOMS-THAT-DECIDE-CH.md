# What it costs to decide the continuum hypothesis

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-11-27. A survey that places the axioms which decide CH on the
axes of `ASSUMPTION-COST-SCALE.md`. It follows `CONTINUUM-HYPOTHESIS-NOTES.md`
§3, which says *what* each programme decides (on PR #40's branch,
`claude/project-thread-kwwtzb`, unmerged when this was written), and
`LARGE-CARDINALS-AND-THE-LADDER.md` §2.4 and §3, which place CH and the large
cardinals on the ladder. This note adds what those leave out: what each axiom
costs, with lower as well as upper bounds, what value it gives the
continuum, and what it does to naming. The naming consequences build on
`CH-AND-NAMING.md` (also PR #40).

Tags as elsewhere, with one refinement:

- **[checked]** a published result whose statement we read in the source
  named, on 2026-11-27 (sometimes in a later paper that restates it, which we
  say);
- **[classical]** a published result cited from memory, not re-read;
- **[paper]** argued here, not independently checked;
- **[expected]**, **[open]**, **[opinion]** as elsewhere.

## 0. In plain language

- **Deciding CH costs nothing.** `V = L`, CH itself, ¬CH itself, and
  Martin's Axiom with ¬CH are all exactly as safe as ZFC. Any of them
  settles the question with no extra belief in large infinities.
- **Even the answer "the continuum is ℵ₂" is cheap.** The bounded proper
  forcing axiom (BPFA) gives exactly ℵ₂ and is as strong as a "reflecting"
  cardinal, which is below a Mahlo cardinal, low on the large-cardinal
  ladder.
- **What costs is deciding CH while keeping everything else we want.**
  `V = L` is cheap but rules out measurable cardinals. The axioms that are
  meant to be *right*, not just consistent (Woodin's (\*), the forcing
  axioms PFA and MM⁺⁺, `V = Ultimate L`) carry large cardinals with them:
  (\*) costs exactly infinitely many Woodin cardinals; PFA and MM⁺⁺ are known
  consistent only from a supercompact, with a huge gap to the best lower
  bound; `V = Ultimate L` contains a proper class of Woodin cardinals by
  definition, and nobody knows an upper bound.
- **The two serious camps agree on everything below CH.** Both the
  forcing-axiom side (2^ℵ₀ = ℵ₂) and `V = Ultimate L` (CH) imply that
  every projective set behaves (projective determinacy). Their first
  disagreement is CH itself, the first third-order rung.
- **For naming:** each axiom fixes the value of the 1,147-symbol
  CH-dependent formula of `CH-AND-NAMING.md` (1 on the CH side, 0 on the
  other). Each serious axiom also pins down a *fragment* of third-order
  naming, as Woodin cardinals pin down second-order naming. Neither moves a
  rung: provable naming stays Busy Beaver class in every row **[Lean]**.

## 1. The table

"Strength" is consistency strength over ZFC. "Lower" is the strongest
hypothesis known to follow (in an inner model) from the axiom; "upper" is
the weakest hypothesis from which the axiom is known to be consistent.

| axiom | 2^ℵ₀ | lower bound | upper bound | compatible with large cardinals? |
|---|---|---|---|---|
| `V = L` | ℵ₁ (and GCH) | ZF | ZF (Gödel 1938) | no: refutes a measurable (Scott 1961) |
| CH alone | ℵ₁ | ZF | ZF (Gödel) | yes, all standard ones (Lévy–Solovay) |
| ¬CH alone | any κ with cf κ > ω | ZF | ZF (Cohen) | yes |
| MA_{ℵ₁} + ¬CH | any regular κ > ℵ₁ | ZFC | ZFC (Solovay–Tennenbaum 1971) | yes [expected] |
| BPFA | ℵ₂ (Moore) | Σ₁-reflecting cardinal | Σ₁-reflecting cardinal (Goldstern–Shelah 1995) | yes [expected] |
| Woodin's (\*) | ℵ₂ | ω Woodin cardinals | ω Woodin cardinals | yes |
| PFA | ℵ₂ | inner model of AD_ℝ + "Θ regular" and beyond (Sargsyan; Sargsyan–Trang) | supercompact (Baumgartner) | yes [expected] |
| MM, MM⁺⁺ | ℵ₂ (Foreman–Magidor–Shelah 1988) | at least PFA's | supercompact (Foreman–Magidor–Shelah) | yes [expected] |
| `V = Ultimate L` | ℵ₁ | proper class of Woodin cardinals | unknown (Ultimate L Conjecture) | conjectured: all of them |

Strength order, weakest first: `V = L` = CH = ¬CH = MA (all ZFC level) <
BPFA < (\*) < PFA ≤ MM ≤ MM⁺⁺, with `V = Ultimate L` placed only from below
(at least a proper class of Woodins, which is above (\*)). The comparison
of PFA's *true* strength with (\*) is settled (PFA proves more), but where
PFA sits between "Woodin limit of Woodins" and "supercompact" is **[open]**.

## 2. Row by row

### 2.1 `V = L`, CH, ¬CH

- `ZF + V = L` proves AC and GCH, and is consistent if ZF is (Gödel 1938).
  **[classical]** So CH is consistent with ZFC; Cohen (1963) gives ¬CH.
  **[classical]**
- `V = L` refutes a measurable cardinal (Scott 1961), so it is incompatible
  with most of the large-cardinal ladder. **[classical]**
- Under ¬CH the continuum can be any κ of uncountable cofinality: Kőnig's
  theorem forbids cofinality ω (so not ℵ_ω), and Cohen-style forcing
  (Solovay; Easton 1970 for the general pattern) realises every other
  value. **[classical]**

**A finer conservativity fact [paper, from classical ingredients].**
`CONTINUUM-HYPOTHESIS-NOTES.md` §2 shows both are conservative for
arithmetic. They differ one level up:

- *ZFC + CH proves no new statement about sets of numbers (no new projective
  sentence).* CH can be forced by a σ-closed forcing, which adds no reals,
  so every projective sentence keeps its truth value.
- *ZFC + ¬CH proves a new `Σ¹₃` sentence:* "there is a non-constructible
  real". If every real were in `L`, then ℝ = ℝ ∩ `L`, which has size
  `ℵ₁^L ≤ ℵ₁`, so CH would hold. ZFC does not prove it (it fails in `L`),
  and the statement is `Σ¹₃` because "x ∈ L" is `Σ¹₂` for reals.
- *ZFC + ¬CH is conservative for `Σ¹₂` and `Π¹₂`.* Force ¬CH by adding Cohen
  reals; Shoenfield absoluteness carries `Σ¹₂` truth between the two
  universes.

(§4a turns this into a statement about naming, with an explicit formula.)

So the first projective sentence that ¬CH settles sits exactly at the
boundary in `LARGE-CARDINALS-AND-THE-LADDER.md` §2.4, where second-order
truth stops being the same in every universe. On our ladder: the ¬CH side,
taken bare, already reaches down into the `Σ¹₃` rung's naming relation; the
CH side does not touch any second-order rung.

### 2.2 Martin's Axiom

- MA_{ℵ₁} + ¬CH is consistent relative to ZFC (Solovay–Tennenbaum, Annals
  1971). **[classical]**
- MA_κ for all κ < 2^ℵ₀ gives 2^κ = 2^ℵ₀ for those κ, so the continuum is
  regular; any regular κ > ℵ₁ can be the continuum. **[classical]**
- MA_{ℵ₁} makes every `Σ¹₂` set Lebesgue measurable (it makes a union of
  ℵ₁ null sets null, and each `L[a]` has only ℵ₁ reals) **[classical,
  Martin–Solovay 1970, from memory]**, which `V = L` refutes.

MA decides CH (false) but not the value of the continuum. It is the
cleanest example that "deciding CH" and "fixing 2^ℵ₀" are different
achievements.

### 2.3 BPFA

- **Strength, exactly:** "the consistency strength of the bounded proper
  forcing axiom is exactly the existence of a Σ₁-reflecting cardinal
  (which is less than the existence of a Mahlo cardinal)." **[checked:
  Goldstern–Shelah, "The bounded proper forcing axiom", J. Symbolic Logic
  60(1) (1995) 58–73, abstract; arXiv math/9501222]** Upper bound:
  their Theorem 2.11. Lower bound: Theorem 4.1, "If BPFA holds, then the
  cardinal ℵ₂ (computed in V) is Σ₁-reflecting in L". A Σ₁-reflecting
  cardinal κ is regular, and every `Σ₁` fact about a parameter in `H(κ)`
  true in some `H(χ)` is already true in some `H(δ)`, δ < κ; such κ is
  inaccessible (their Remark 2.4) and Mahlo cardinals have many below
  them (Remark 2.5).
- **Value:** "The Bounded Proper Forcing Axiom implies that 2^ω = ω₂."
  **[checked: Moore, "Set mapping reflection", Theorem 1.3; the venue,
  J. Math. Logic 5 (2005), is from memory]** Goldstern and Shelah had
  left this open. Todorcevic earlier showed that BMM gives 2^ℵ₀ = ℵ₂
  (Math. Res. Letters 9 (2002)) **[checked as cited by Moore]**.

BPFA is the cheapest known axiom that pins the continuum at exactly ℵ₂:
inaccessible-level, below Mahlo. On the cost scale this is the main
surprise of the survey. The expense of PFA is not the price of the answer
ℵ₂.

### 2.4 Woodin's (\*)

- **Definition:** (\*) says that (i) AD holds in `L(ℝ)`, and (ii) there is a
  `ℙ_max`-generic `g` over `L(ℝ)` with `P(ω₁) ⊆ L(ℝ)[g]`. **[checked:
  Asperó–Schindler, §2, citing Woodin's book, Definition 5.1]**
- **Value:** (\*) proves "that there are ℵ₂ reals". **[checked:
  Asperó–Schindler, introduction]**
- **What it maximises:** if AD holds in `L(ℝ)`, the structure `H(ω₂)` of the
  `ℙ_max` extension of `L(ℝ)` satisfies every `Π₂` sentence (with predicates
  for the nonstationary ideal on ω₁ and for sets of reals in `L(ℝ)`) that
  can be forced over a model with enough Woodin cardinals. **[checked:
  Larson, "Forcing over models of determinacy", Handbook of Set Theory
  draft, introduction; and Larson's 2009 notes, Theorem 1, attributed to
  Woodin's 1999 book]**
- **Strength, exactly: ZF + AD, i.e. infinitely many Woodin cardinals.**
  - Lower: (\*) includes AD in `L(ℝ)`, and ZF + AD is equiconsistent with
    ZFC + "there are infinitely many Woodin cardinals". **[classical:
    Woodin; from memory]**
  - Upper: start from a model of AD in `L(ℝ)` and force with `ℙ_max` over
    `L(ℝ)`. The extension satisfies AC **[checked: Larson 2009 notes, §6]**
    and `V = L(P(ω₁))` **[checked: Larson, Handbook chapter, Lemma 2.7]**,
    and it has the same reals, so its `L(ℝ)` is the old one. Both clauses
    of (\*) then hold by definition. **[paper, from the checked facts]**
  - So ZFC + (\*) is equiconsistent with ZF + AD. **[paper, assembled from
    the facts above; we expect it is stated in Woodin's book but did not
    find the statement]**
- **Relation to the forcing axioms:** "Assume Martin's Maximum⁺⁺. Then
  Woodin's `ℙ_max`-axiom (\*) holds true." **[checked: Asperó–Schindler,
  "MM⁺⁺ implies (\*)", Annals of Math. 193(3) (2021), Theorem 2.1; arXiv
  1906.10213]** The converse fails in strength: (\*) is much cheaper than
  any known model of MM⁺⁺. Larson showed MM^{+ω} is consistent with ¬(\*)
  relative to a supercompact limit of supercompacts **[checked as cited by
  Asperó–Schindler]**, so the weaker forcing axioms do not imply (\*).

### 2.5 PFA, MM, MM⁺⁺

- **Value:** PFA gives 2^ℵ₀ = ℵ₂ **[classical: Todorcevic; Veličković
  1992]**, and in fact BPFA already does (§2.3). MM gives 2^ℵ₀ = ℵ₂
  **[classical: Foreman–Magidor–Shelah, Annals 127 (1988)]**, and MM⁺⁺(𝔠)
  gives 2^ℵ₁ = ℵ₂ **[checked as cited by Caicedo et al., "Square principles
  in ℙ_max extensions", arXiv 1205.4275, §1]**.
- **Upper bound:** a supercompact cardinal. Baumgartner's consistency proof
  of PFA collapses a supercompact to ω₂ **[checked as described by Blue–
  Larson–Sargsyan 2026; Baumgartner's own paper, in the Handbook of
  Set-Theoretic Topology (1984), from memory]**; Foreman–Magidor–Shelah do
  the same for MM **[classical]**, and MM⁺⁺ holds in the same models
  **[expected]**.
- **"Known methods need a supercompact":** in any model resembling the
  known models of PFA, ω₂ is strongly compact in an inner model, and
  supercompact if the model comes from a proper forcing iteration.
  **[checked as described by Blue–Larson–Sargsyan 2026: Viale–Weiß,
  Advances in Math. 228 (2011)]** Friedman–Holy give a related
  "quasi-lower bound" (Trans. AMS 366 (2014)). **[checked]** This is
  evidence that the true strength is a supercompact, not a proof.
- **Lower bounds actually proved:**
  - PFA implies ¬□_κ for every uncountable κ **[checked as cited:
    Todorcevic]**, and from this one builds inner models.
  - PFA implies AD in `L(ℝ)` **[classical: Steel, JSL 2005]**, so PFA is
    above (\*) in strength.
  - PFA gives an inner model containing all ordinals and reals that
    satisfies AD_ℝ + "Θ is regular", hence a model with a proper class of
    Woodin and strong cardinals. **[checked: Sargsyan, "The core model
    induction beyond L(ℝ): non-tame mouse from PFA", arXiv 1206.2714,
    Corollaries 0.6 and 0.7]**
  - The best bound to date is Sargsyan–Trang's, from the Largest Suslin
    Axiom, still "in the short extender region ... below a Woodin cardinal
    which is a limit of Woodin cardinals". **[checked as described by
    Blue–Larson–Sargsyan, arXiv 2602.13077, Feb 2026]**
- **A barrier to closing the gap:** every lower bound so far comes from the
  failure of square principles, and Blue–Larson–Sargsyan (2026, Corollary
  1.5) show that "□(γ) fails for all γ of cofinality > ω₁" is strictly
  weaker than a Woodin limit of Woodins. So this route cannot reach a
  supercompact. **[checked]**

So the gap for PFA runs from roughly "below a Woodin limit of Woodins" to
"supercompact", the widest bracket in the table. **[open]** MM and MM⁺⁺ sit
at or above PFA, with the same upper bound.

### 2.6 `V = Ultimate L`

- **Definition** (Woodin): (1) there is a proper class of Woodin cardinals;
  (2) every `Σ₂` sentence true in V is true in `HOD^{L(A,ℝ)}` for some
  universally Baire set of reals `A`. **[checked only in secondary sources:
  Bagaria–Ternullo, arXiv 2011.14724, Def. 5.1; Müller–Sargsyan, arXiv
  2412.07325, Def. 5.8; the primary text, Woodin, "In search of
  Ultimate-L", Bull. Symbolic Logic 23 (2017), we could not read in full]**
- **Value:** it implies CH. **[same caveat: stated by both secondary
  sources; Woodin's theorem]** The idea: CH is `Σ₂`-expressible, and CH
  holds in each `HOD^{L(A,ℝ)}` under the Woodin cardinals, so clause (2)
  cannot make ¬CH true. One secondary source also lists `V = HOD` as a
  consequence, the other does not; we leave that unclaimed.
- **Lower bound:** a proper class of Woodin cardinals, by clause (1).
- **Upper bound:** none known. The Ultimate L Conjecture says, roughly,
  that given enough large cardinals (an extendible, or a supercompact,
  depending on the formulation) there is an inner model close to V that
  satisfies `V = Ultimate L`; if true, `V = Ultimate L` is consistent with
  every standard large cardinal. Woodin describes it as three linked
  conjectures and as work in progress. **[checked: Woodin 2017, §1]**
  **[open]**
- It contradicts MM⁺⁺, (\*), PFA and BPFA outright, since they give ¬CH.
- By clause (1) it implies AD in `L(ℝ)` **[checked: Steel and Woodin, as
  stated in Müller–Sargsyan, Thm 3.4]**, so it agrees with the forcing-axiom
  side on projective determinacy.

## 3. On the cost-scale axes

`ASSUMPTION-COST-SCALE.md` prices *naming schemes* by two coordinates read
in order: the truth consulted, then the termination ordinal. These axioms
are not naming schemes; they are additions to the theory. They act on the
ladder in three separate ways, and the table splits accordingly.

| axiom | rung 0: new computable functions proved total? | second-order rungs: what is made definite | third-order: CH bit, and what else is pinned |
|---|---|---|---|
| `V = L` | no (arithmetically conservative) | the `L` answers, including a `Δ¹₂` well-order of ℝ | CH; everything, as computed in `L` |
| CH | no | nothing (projectively conservative, §2.1) | CH only |
| ¬CH | no | one `Σ¹₃` fact (a non-constructible real) | ¬CH only |
| MA + ¬CH | no [expected: forced by ccc] | `Σ¹₂` sets measurable | ¬CH, value not fixed |
| BPFA | yes: proves Con(ZFC + an inaccessible) and more [paper] | `Σ¹₂` sets measurable (BPFA implies MA_{ℵ₁}) | 2^ℵ₀ = ℵ₂ |
| (\*) | yes: proves Con(ZFC + n Woodins) for each n [expected] | projective determinacy | 2^ℵ₀ = ℵ₂; the `Π₂` theory of `(H(ω₂), ∈, NS_{ω₁})` maximal |
| PFA, MM⁺⁺ | yes, more than (\*) | projective determinacy | 2^ℵ₀ = ℵ₂; MM⁺⁺ gives all of (\*) |
| `V = Ultimate L` | yes: proves Con(ZFC + n Woodins) for every n [paper: `V_δ` for a Woodin δ above n others] | projective determinacy; the theory of `L(ℝ)` fixed under forcing | CH; with measurable Woodins added, `Σ²₁` truth fixed |

The rung-0 column: an axiom proves more functions total exactly when it
proves new `Π⁰₂` facts, and the large-cardinal ones do because they prove
consistency statements (for example, if δ is a Woodin cardinal with n Woodin
cardinals below it, `V_δ` is a model of ZFC + n Woodins). For BPFA: ω₂ is
Σ₁-reflecting in `L`, so `L` has an inaccessible below it, and the levels of
`L` give the model. The four ZFC-level rows are arithmetically
conservative, by the arguments of `CONTINUUM-HYPOTHESIS-NOTES.md` §2 for CH
and ¬CH, absoluteness of arithmetic to `L` for `V = L`, and ccc forcing for
MA. **[paper, from classical facts]**

The `Σ²₁` entry in the last row is `LARGE-CARDINALS-AND-THE-LADDER.md` §2.4
(Woodin's `Σ²₁` absoluteness under CH and a proper class of measurable
Woodins), applied to universes where `V = Ultimate L` holds together with
those cardinals. Whether that combination is consistent is part of the
Ultimate L programme. **[open]**

**Three readings [paper / opinion where marked].**

1. **The CH bit is horizontal, its company is not.** Lévy–Solovay says CH
   is independent of the vertical (consistency-strength) axis
   **[classical]**, and the table shows it: both answers occur at ZFC
   strength, and both occur next to large cardinals. What moves up the
   vertical axis is the *package*: compatibility with large cardinals
   (`V = L` fails this), how much of `H(ω₂)` is fixed ((\*)), or a claim to
   be the canonical universe (`V = Ultimate L`).
2. **The price of the ℵ₂ package splits in two.** BPFA buys the value ℵ₂
   for a reflecting cardinal; (\*) buys ℵ₂ *plus* a maximal `Π₂` theory of
   `H(ω₂)` for ω Woodins; MM⁺⁺ buys all of that plus more for (at most) a
   supercompact. The extra over (\*) is not needed to decide CH. **[paper,
   from the cited results]**
3. **The two serious camps share the second-order rungs.** Both sides imply
   AD in `L(ℝ)`, so they agree that every projective set is measurable,
   has the perfect set property, and so on. Their first point of
   disagreement is CH, on the first third-order rung. In ladder terms: the
   "must accept" column of `LARGE-CARDINALS-AND-THE-LADDER.md` §2.4 is
   settled the same way by both up to the end of second order, and splits
   exactly where that table says large cardinals stop helping.
   **[opinion: that this is a natural place for the split; the facts are
   classical]**

## 4. What this does to naming

All of these are additions to a computably axiomatised theory, so
`BoolosBig_T` for `T` = ZFC + any row is Busy Beaver class **[Lean, lower
bound; `GENERAL-NAMING-THEOREM.md`]**, and only rung 0 and the definiteness
of the higher rungs can change. Rung by rung:

- **The CH-dependent formula.** The 1,147-symbol formula "x = 1 if CH,
  else 0" of `CH-AND-NAMING.md` §1 names 1 under `V = L`, CH and
  `V = Ultimate L`, and 0 under ¬CH, MA + ¬CH, BPFA, (\*), PFA and MM⁺⁺.
  **[paper, immediate]**
- **A formula naming the continuum's index.** "x = n if 2^ℵ₀ = ℵ_n" names
  1 on the CH side and 2 on the forcing-axiom side, and is undefined or
  arbitrary (any n ≥ 2, or none) under ¬CH alone. Its size in Rayo's
  language is not computed here; it needs a definition of ℵ_n for numeral
  n, so it is longer than the CH formula by more than a constant per n.
  **[open: size]**
- **Fragments of third-order naming are pinned, as second-order naming is
  by Woodin cardinals.**
  - Under (\*) with enough Woodin cardinals, any third-order naming formula
    whose content is a `Π₂` statement about `(H(ω₂), ∈, NS_{ω₁})` takes the
    value it has in the `ℙ_max` model, which forcing cannot change.
    **[paper, from the `Π₂` maximality theorem in §2.4]**
  - Under CH with a proper class of measurable Woodins, any `Σ²₁` naming
    formula takes the same value in every such universe **[paper, from
    Woodin's `Σ²₁` absoluteness]**. `V = Ultimate L` is the axiom meant to
    put us in that case.
  - These two fragments overlap (CH is in both) and are decided
    differently there. Neither pins all of third-order naming.
- **The record is still open.** As `CH-AND-NAMING.md` §2 says, nothing shows
  that the *largest* number nameable in `n` symbols differs between a
  universe of (\*) and one of `V = Ultimate L`. The forcing bounds there do
  not apply: these universes are not related by a homogeneous forcing
  (§4 item 3 of that note). **[open]**
- **Rayo's rung.** Every row is a statement about V, so Rayo-style naming
  can express each one and use it; none of them bounds Rayo's function or
  fixes its values. **[paper]**

## 4a. Using the asymmetry: CH tells you nothing about second-order naming, ¬CH tells you something

Can the one-sided behaviour in §2.1 be used to
prove something? Yes. It gives a method (assume CH for free) and a small
theorem about naming. Setting and sizes are as in `SECOND-ORDER-RUNGS.md` §1:
`ℒ₂` formulas, truth in `(ℕ, 𝒫(ℕ))`, and `N_Γ(n)` is the largest number
named by a `Γ` formula of size `≤ n`.

**In plain language.** Whether a second-order formula names 7 depends only
on which sets of whole numbers exist. Adding CH can be done without creating
any new sets of whole numbers, so CH cannot change, or help you prove,
anything about second-order naming. Adding ¬CH can't be done that way: it
always brings in a set of whole numbers that Gödel's `L` lacks, and some
short formula notices that.

**Everything here is a sentence of `ℒ₂`.** For a formula `φ(x)` and a number
`m`, "`φ` names `m`" is the sentence `φ(m̄) ∧ ∀y (φ(y) → y = m̄)`. For fixed
`n` and `m`, "`N_{Σ¹_k}(n) ≥ m`" and "`N_{Σ¹_k}(n) = m`" are finite Boolean
combinations of such sentences, one for each of the finitely many formulas
of size `≤ n` (up to renaming variables). So both the naming *relation* and
each *record value* are second-order statements.

**Proposition A (CH adds no second-order naming knowledge).** For every
`ℒ₂` sentence `σ`: if `ZFC + CH ⊢ σ` then `ZFC ⊢ σ`. In particular, if
ZFC + CH proves that a formula names `m`, or that `N_{Σ¹_k}(n) = m`, or any
bound on a second-order record, then ZFC proves it. The same holds with CH
replaced by any statement that σ-closed forcing can make true, such as `◊`.

*Proof.* Suppose `ZFC ⊬ σ`, so some model `M` of ZFC has `M ⊨ ¬σ`. Force over
`M` with countable partial functions from `ω₁` to `𝒫(ω)`. This forcing is
σ-closed, so it adds no subsets of `ω`, and it makes CH true. So
`M[G] ⊨ CH`, and `M[G]` has the same structure `(ℕ, 𝒫(ℕ))` as `M`, so
`M[G] ⊨ ¬σ`. Hence `ZFC + CH ⊬ σ`. (Countable transitive models or
Boolean-valued models make this formal in the usual way.) ∎ **[paper;
every ingredient classical]**

*The method this gives.* In any argument about second-order naming (any
rung up to and including full second-order arithmetic), CH may be assumed
for free and removed at the end. A classical instance of the same move
outside our project: Ax and Kochen's first proof of their theorem on
p-adic fields used CH to build saturated ultraproducts, and absoluteness
removed it, since the conclusion is arithmetic. **[classical, from memory]**

**Proposition B (¬CH does add some).** Let `Constr(Y)` be the standard
`Σ¹₂` formula saying that the set of numbers `Y` is constructible (in `L`).
Let

```
ρ(x) :≡ ( x = 1 ∧ ∃Y ¬Constr(Y) )  ∨  ( x = 0 ∧ ∀Y Constr(Y) ).
```

Then:

1. In every universe `ρ` names exactly one of 0 and 1: it names 1 if some
   set of numbers is not constructible, and 0 otherwise.
2. `ZFC + ¬CH ⊢ "ρ names 1"`.
3. ZFC proves neither "`ρ` names 1" nor "`ρ` names 0".

*Proof.* (1) is immediate. (2): if every set of numbers is in `L`, then
`𝒫(ℕ) = 𝒫(ℕ) ∩ L`, which has size `ℵ₁^L ≤ ℵ₁`, so CH holds. (3): in `L`,
`ρ` names 0; after adding one Cohen real to `L`, `ρ` names 1. ∎ **[paper;
ingredients classical: `Constr` is `Σ¹₂` by Gödel and Addison, and the
Cohen real is not constructible]**

*Where it sits.* The first disjunct is `Σ¹₃` and the second is `Π¹₃`, so
`ρ` is a Boolean combination of `Σ¹₃` formulas, in both liberal `Σ¹₄` and
`Π¹₄`. The one-sided formula `x = 1 ∧ ∃Y ¬Constr(Y)` is `Σ¹₃`. It names 1
or nothing, and ¬CH makes it name 1. No `Σ¹₂` or `Π¹₂` formula can do
this job: Shoenfield absoluteness makes ZFC + ¬CH conservative for those
(§2.1). That is
the boundary on the ladder where second-order truth stops being the same
in every universe (`SECOND-ORDER-RUNGS.md` §7).

*Worked example: three universes.*

| universe | CH? | a non-constructible set of numbers? | `ρ` names |
|---|---|---|---|
| `L` | yes | no | 0 |
| `L` plus one Cohen real | yes | yes | 1 |
| `L` plus `ℵ₂` Cohen reals | no | yes | 1 |

The middle row matters. `ρ` does not detect ¬CH. It detects
non-constructibility, which ¬CH forces but CH does not rule out. Every
second-order consequence of ¬CH has this form, because by Proposition A
none of them can be a second-order *equivalent* of ¬CH. If it were, CH
would prove its negation, and so would ZFC. **[paper]**

*Size.* Writing `Constr` out means coding "there is a countable
well-founded model of `V = L` containing `Y`": an existential set
quantifier, then a `Π¹₁` well-foundedness clause and an arithmetic
description of a fragment of ZF. We have not counted it. We expect a few
thousand symbols, the same order as the CH formula in Rayo's language
(`CH-AND-NAMING.md` §1). **[expected, not computed]**

**What this does to the records.** By Proposition A, CH never helps prove a
value or bound for any second-order record. ¬CH settles the naming
relation for `ρ`, but that is not yet a new record bound. ZFC already
proves that a formula of about the same size names 1, for example
`x = 1`, which is much shorter. A real gain would need a formula conditional
on non-constructibility that beats every number ZFC can certify at that
size. Whether ¬CH proves any second-order record bound that ZFC does not
is **[open]**. By the general naming theorem it cannot change the growth
class of what is provable: `BoolosBig_{ZFC+¬CH}` is Busy Beaver class,
like `BoolosBig_ZFC`. **[Lean, lower bound; `GENERAL-NAMING-THEOREM.md`]**

*Follow-up (2026-11-28).* `SECOND-ORDER-RECORDS-ACROSS-UNIVERSES.md` asks
which changes of universe do move second-order records. Adding a Cohen real
to `L` does not change their growth. A universe containing `0#` out-names
all of `L`'s second-order naming at the `Σ¹₃` level. Both comparisons are
between universes satisfying CH.

## 5. Corrections and additions to the earlier notes

- `CONTINUUM-HYPOTHESIS-NOTES.md` §3 says forcing axioms "need a
  supercompact cardinal" for their known consistency proofs. That is right,
  but the cost of the *answer* ℵ₂ is much lower: BPFA (a reflecting
  cardinal) and (\*) (ω Woodins) both give ℵ₂ (§2.3, §2.4).
- `LARGE-CARDINALS-AND-THE-LADDER.md` §3 lists the supercompact row as
  "consistency of forcing axioms such as PFA". Correct as an upper bound;
  the lower bounds are far below a supercompact (§2.5).
- The CH side and the ¬CH side are not symmetric beyond arithmetic: CH is
  conservative for all of second-order arithmetic, ¬CH is not (§2.1). The
  CH notes state only arithmetic conservativity, which is true for both.

These are additions, not errors; the earlier notes are left unchanged
because PR #40 is still being edited.

## 6. Sources checked on 2026-11-27

- Goldstern, Shelah, "The bounded proper forcing axiom", JSL 60(1) (1995);
  arXiv math/9501222. Abstract, Def. 2.2, Thm 2.11, Thm 4.1.
- Moore, "Set mapping reflection" (author's PDF). Theorem 1.3; Todorcevic's
  BMM result as cited there.
- Friedman, "BPFA and inner models" (author's PDF, 2010). Restates the
  Goldstern–Shelah equiconsistency.
- Asperó, Schindler, "Martin's Maximum⁺⁺ implies Woodin's axiom (\*)",
  arXiv 1906.10213; Annals 193(3) (2021). Definition of (\*), Thm 2.1, Thm
  2.6, introduction.
- Larson, "Forcing over models of determinacy" (Handbook draft, 2006),
  Lemma 2.7 and introduction; "An introduction to ℙ_max forcing" (notes,
  2009), Thm 1 and §6.
- Sargsyan, arXiv 1206.2714. Cor. 0.6, 0.7, Thm 0.8.
- Blue, Larson, Sargsyan, "The failure of square at all uncountable
  cardinals is weaker than a Woodin limit of Woodin cardinals", arXiv
  2602.13077 (Feb 2026). Cor. 1.5; their account of Baumgartner,
  Viale–Weiß, Todorcevic and Sargsyan–Trang.
- Friedman, Holy, "A quasi-lower bound on the consistency strength of PFA",
  Trans. AMS 366(8) (2014). Abstract.
- Woodin, "In search of Ultimate-L", BSL 23 (2017), §1 only;
  Bagaria–Ternullo, arXiv 2011.14724, and Müller–Sargsyan, arXiv
  2412.07325, for the definition of `V = Ultimate L` and the CH theorem.
- Caicedo, Larson, Sargsyan, Schindler, Steel, Zeman, "Square principles in
  ℙ_max extensions", arXiv 1205.4275, §1.

Everything tagged **[classical]** above was not re-read: Gödel, Cohen,
Scott, Solovay–Tennenbaum, Easton, Martin–Solovay, Foreman–Magidor–Shelah,
Todorcevic and Veličković on PFA, Steel's "PFA implies AD^{L(ℝ)}", and
Woodin's AD/Woodin-cardinal equiconsistency.

## 7. Open items

1. Find the statement "ZFC + (\*) is equiconsistent with ZF + AD" in
   Woodin's book, or confirm the §2.4 derivation with a set theorist.
2. Read `V = Ultimate L` and its CH theorem in Woodin's own text.
3. The size of the shortest formula naming the index n of 2^ℵ₀ = ℵ_n.
   (Upper bound 1,937 symbols for n ∈ {1, 2}: `CH-PRICE-BOTH-SIDES.md` §1.)
4. Count the symbols in the formula `ρ` of §4a, and decide whether ¬CH
   proves any second-order record bound that ZFC does not.
5. Whether the third-order naming *records* differ between a model of
   MM⁺⁺ and a model of `V = Ultimate L` (inherits `CH-AND-NAMING.md` §5).
