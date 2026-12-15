# Proofs and working notes

Everything behind [`../DOES-CH-HAVE-AN-ANSWER.md`](../DOES-CH-HAVE-AN-ANSWER.md),
released so the claims can be checked. These are research notes, not
papers. They keep their pass-by-pass history, including dead ends and
steps that were later withdrawn; each note's header says what is
current. As of 2026-12-04; the pricing rows past `ℵ_ω` updated
2026-12-15. The Lean formalisations are in [`../lean/`](../lean/), with
a coverage list in [`../lean/LEAN-COVERAGE.md`](../lean/LEAN-COVERAGE.md).

**All refereeing here was done by AI.** Every "referee report", "independent review" and "refereed" in these notes means a check by an AI model, not by a human mathematician. Each note carries a one-line reminder.

**Status words.** *Lean*: kernel-checked. *AI-refereed*: a written proof
checked by an independent AI reviewer (a different model, or a separate
session that did not write it), with its findings applied; "AI-refereed
once" means one such check. *Paper*: checked by its author only.
*Open*: no proof. **Nothing here has been checked by a human referee.**
Several results turned out to be already in print; the notes say so
where it was found.

## 1. The price of each value of the continuum

| value of `2^ℵ₀` | cheapest route | where | status |
|---|---|---|---|
| `ℵ₁` (CH) | `Π¹₃` over ZFC; `Σ²₁` with large cardinals | `CH-PRICE-BOTH-SIDES.md` Thms 1, 4 | paper; ingredients classical |
| ¬CH | `Π²₁`; no `Σ²₁` route | same, Thm 1 | paper |
| `ℵ₂`, `ℵ₃` | `Π²₁` at ZFC strength | same, Thms 24, 25 | AI-refereed (J5, repaired, re-reviewed in `reviews/PR74-INDEPENDENT-REVIEW.md`) |
| `ℵ₄` | `Π²₁` at ZFC strength | same, Thm 28; `reviews/J2-*` | AI-refereed once |
| every finite `ℵ_n` | `Π²₁` at ZFC strength | `reviews/FINITE-ALEPH-QUOTIENT-INDUCTION-NOTES.md` | AI-refereed once (J36); one step Lean (`reviews/FINITE-ALEPH-LEAN-CHECK.md`) |
| `ℵ_ω` | impossible | König | classical; in Lean (`../lean/konig-lean/`) |
| `ℵ_{ω+1}` | `Π²₁` at ZFC strength | `ALEPH-OMEGA-PLUS-ONE-ROUTE.md`, `LEMMA-M-ALEPH-OMEGA-PLUS-ONE.md`, `reviews/ALEPH-OMEGA-SUCCESSOR-BUNDLED-CODING-NOTES.md` | AI-refereed twice (J38 and `reviews/reports/ALEPH-OMEGA-PLUS-ONE-SECOND-REFEREE.md`: 0 failures; fixes from both applied, the second set 2026-12-14); projection lemmas of Lemma M in Lean |
| `ℵ_{ω+n}`, each finite `n ≥ 2` | `Π²₁` at ZFC strength | `FINITE-SUCCESSORS-AFTER-OMEGA.md` | AI-refereed once (`reviews/reports/PR220-FINITE-SUCCESSORS-REFEREE.md`: 0 failures, 4 wording fixes applied); the inherited inputs await an independent check |
| `ℵ_{α+1}`, each recursive `α ≥ 2` | `Π²₁` at ZFC strength, one sentence per recursive presentation | `COUNTABLE-HOST-PRESERVATION.md` | candidate; AI-refereed once (`reviews/reports/J46-countable-host-preservation.md`: 0 failures, 8 fixes applied; author's recheck in `reviews/reports/COUNTABLE-HOST-SECOND-PASS.md`); conditional on the inherited inputs; a second independent review is wanted |
| `ℵ_{ω·2+1}` | `Π²₁` at ZFC strength | `OMEGA-TIMES-TWO-PLUS-ONE.md` | candidate; AI-refereed once (`reviews/reports/PR225-OMEGA-TIMES-TWO-REFEREE.md`: 0 failures, 7 precision fixes applied); conditional on the same inherited inputs |

No earlier `Π²₁` route to `c = ℵ_n` (`n ≥ 2`) was found in the
literature; the forcing builds on published work (Fischer–Friedman–
Zdomskyy; Hoffelner, arXiv 2506.12393), so the claim is the pricing, not
the forcing. Reading order: `CH-PRICE-BOTH-SIDES.md` (§§0–4, then §5
onward), the `ℵ₄` chain in `reviews/J2-*` (stage 0, the coding-quotient
repairs, cardinal preservation, stage 1, the certificate), the finite-`ℵ_n`
note, then the `ℵ_{ω+1}` notes, then `FINITE-SUCCESSORS-AFTER-OMEGA.md`
and `OMEGA-TIMES-TWO-PLUS-ONE.md`, then `COUNTABLE-HOST-PRESERVATION.md`. Background: `CH-AND-NAMING.md` (CH in 535
symbols), `AXIOMS-THAT-DECIDE-CH.md` (consistency costs, Proposition A).
Scripts: `ch-naming/` (symbol counts), `lemma-m/`.

## 2. CH as compression (Question F)

`CH-AS-COMPRESSION.md`: level-1 compressible reals are exactly `ℝ ∩ L`;
under large cardinals only countably many reals compress; no `Σ¹₃`
sentence implies CH. The note's original proof of its headline
conjecture is **broken** (Lemma 49 is false; report J1), and the note
says so at the top. What survives is Theorem A of
`J1-STATUS-AND-CONDITIONAL-THEOREM.md`: a counterexample must be
"forcing-flat". Whether one exists is Question F, **open**
(`QUESTION-F-FLATNESS.md`, `QUESTION-F-C-MINIMAL-CODING.md`, both paper).
The repair chain is in `reviews/J1-*`; the links carrying Theorem A are
AI-refereed (J24, J26, J28, J29, J31, J35). The one step of the main
chain that was only sketched, cone homogeneity of the countable-support
Sacks iteration (J4 item 5b, `CH-AS-COMPRESSION.md` §7f), now has a full
paper proof, AI-refereed once with 0 failures (2026-12-15;
`reviews/reports/J4-5b-second-review.md`,
`reviews/reports/J4-5b-independent-referee.md`). Status: main theorems paper;
the reduction AI-refereed; the conjecture open.

## 3. Freiling's darts as naming

`FREILING-DARTS-AS-NAMING.md`: the darts game with nameable functions is
a theorem consistent with CH; the level-2 game is won iff `ℝ ⊄ L`.
Theorem 29 and Corollary 30 AI-refereed (J3); the rest paper. Question Q
(and the HOD question V it reduces to) **open**.

## 4. Nameable ultrafilters, numerosity and Cichoń's diagram

Start with `NAMEABLE-ULTRAFILTERS-SYNTHESIS.md`, the closing note: a
`Δ¹₂` ultrafilter forces the left half of Cichoń's diagram to `ℵ₁`; the
right half and `c` stay free. The main target turned out to be in print
(Schilhan, JSL 87, 2022, Thm 1.3), and the synthesis says what is still
the project's own (the mechanism, steering, the local witnesses).
Notes, roughly in order: `NUMEROSITY-AND-CH.md`, `NUMEROSITY-LAVER-OMEGA1.md`,
`LAVER-COMPLEMENTATION.md`, `DOMINATING-REAL-KILLS-ULTRAFILTERS.md`,
`RANDOM-REAL-AND-ULTRAFILTERS.md`, `NAMEABLE-ULTRAFILTER-CICHON.md`,
`SPLITTING-REAL-AND-ULTRAFILTERS.md`, `SPLITTING-FORCING-AND-ULTRAFILTERS.md`,
`SUMMABLE-TWIST-AFTER-SPLITTING.md`, `HISTORY-NAME-KEY-LEMMA.md`,
`KEY-LEMMA-ALL-NAMES.md`, `RIGID-GLOBAL-NAMES.md`, `UNIFORM-KEY-LEMMA.md`,
`KILLER-HUNT.md`, `LEMMA-P-SUBSUMED.md`, `STEERING-IN-SEVERAL-DIMENSIONS.md`,
`NAMEABLE-ULTRAFILTER-AND-A.md` (`𝔞 = ℵ₂`; its key input checked in J40),
`NAMEABLE-ULTRAFILTER-A-EQUALS-U.md` (a one-pass scout, open). AI-refereed:
the Cichoń chain (J17–J19), the splitting chain and the local
counterexample (J21, J22, J23, J33). The rest is paper. Scripts:
`numerosity/`, `history-name/`, `key-lemma-all-names/`,
`rigid-global-names/`, `uniform-key-lemma/`, `killer-hunt/`.

## 5. Other lines

- `REALS-THAT-ESCAPE-NAMING.md`: escaping reals are empty or fat; the key
  ladder is the dart games. Paper; J7 fixes applied.
- `LADDER-WITHOUT-COMPLETED-INFINITY.md`: definiteness under weaker
  stances; Theorems 6–7 AI-refereed (J6).
- `TWO-NOTIONS-OF-SIZE-AND-CH.md`: a position note (philosophy, with
  pointers to theorems).
- `FINITE-SHADOWS-OF-CH.md`: finite versions of CH equivalents; the
  bounds turned out to be known (Roche-Newton–Warren). Code in
  `ch-shadows/` (needs `scipy`; see its README).
- `FINITE-SHADOWS-OVER-FINITE-FIELDS.md` (added 2026-12-09): the same
  shadows over F_q, F_p and F_q(t). The infinite cloud theorem is the same
  over every field, but the finite step changes with the field, so the
  step is arithmetic and not a trace of CH. Paper and scripts; not
  refereed; one bound rests on a 2026 preprint. Code in `ch-shadows/fq/`.
- `SECOND-ORDER-RECORDS-ACROSS-UNIVERSES.md`, `JENSEN-NAMING-UPPER-BOUND.md`,
  `JENSEN-NAMING-RESEARCH-NOTES.md`: naming records in different
  universes; Theorems 1–2 AI-refereed (J8), the one-level Jensen bound
  independently reviewed several times (`reviews/JENSEN-*`, J20); the
  same-level comparison open.
- `ZERMELO-UNIVERSE-NAMING.md`, `ZERMELO-NAMING-LITERATURE.md`: naming
  over `V_{ω+ω}`. Paper, with a literature check.
- `CONTINUUM-HYPOTHESIS-NOTES.md`: the first background note.

Referee reports are in [`reviews/reports/`](reviews/reports/), named by
job (`J1` … `J40`).

## Reading the history

- Numbers like `#117` are the project's internal change numbers; labels
  like `J36` are review jobs. They are kept so the history can be
  followed.
- "The steering session" is the AI session that coordinated the others.
  Positions in the notes are marked as views, not results.
- Some notes name working files that are not released (status pages,
  checklists, review briefs, the review queue). Those names are
  historical; no proof depends on them. Notes already public in
  [`../../large-numbers/`](../../large-numbers/) are referred to by bare
  file name.
- Run each script from its own folder, for example
  `cd ch-naming && python3 both_sides.py`. All scripts except those in
  `ch-shadows/` need only the Python standard library; on 2026-12-04
  each ran without error.
