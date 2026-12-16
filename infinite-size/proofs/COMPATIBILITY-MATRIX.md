# Compatibility matrix · first pass

Here ℕ starts at zero. Read each row as a sparse vector on **A1–10, B1–10, C1–9, D1–10, E1–12, F1–6**, with the shared entries below. Every unlisted coordinate is **? [open]** (unassessed here, possibly routine). + and − mean satisfies and violates [proved] by the matching key in [Size theories](SIZE-THEORIES.md), except where explicitly [lit]. * means [conditional] with the condition there, I means independent relative to the indicated base, and / means inapplicable. No inference from a blank. For families + is universal and − gives a counterexample to universality. Conclusions are internal to the stated model, in ZFC unless specified. E3 tests guaranteed existence of the displayed statistic. C8 for K,W means recomputing after exhaustive presentation, C7 for O means order isomorphisms.

Use native values. A7 counts exactly in unit 1. A8 compares strict cardinal gaps. A10 tests cancellation of addition throughout the target. B4 uses supremum of finite partial sums, B9+ means Archimedean for an ordered group or field, B10 tests both directions with finite-mass restriction for descent. C1 includes forward shifts, C3 and C6 compare admissible images under ambient permutations and computable bijections respectively (C6 on naturals). C5 here uses **onto** ambient isometries. C9 tests the indicated external ideal even when native values see its members. D1 is exact, D10 here means convergence agreement for initial frequencies where defined. F1 tests uniform decoding by comparisons over fixed sets as the construction varies.

All rows +A1–3 (use the order on values), +A5 and +B1. All +A4 except G and V which are −A4. For each row concatenate the letter prefix with each number until the next letter. Alternatives with a slash in the **name** have identical displayed entries.

|Key and theory|+|−|Other|
|---|---|---|---|
|K cardinality|A7–9 B2–6 C1 C3–8 E1|A6 A10 C9|/B9|
|O ordinal type|A7–8 B2 C7 E1|A6 A9 B3 C3–4 C9|/B9|
|N elementary numerosity|A6–8 A10 B2–3 B6–8 C4–5 E3 F1|A9 B4 B9–10 C1 C3 C6 C9 D1|*B5 D10|
|Q asymptotic numerosity|A6–8 A10 B2–3 B5–8 C4–5|A9 B4 B9–10 C1 C3 C6 C9 D1|*E3 D10|
|D natural density|A10 B3 B6–9 C1 C4–5 C9 D1 D10 E1|A6–9 B2 B4 B10 C3 C6|/D2|
|U upper / lower density|A10 B6–9 C1 C4–5 C9 D1 D10 E1|A6–9 B2–4 B10 C3 C6|/D2|
|T upper / lower Banach density|A10 B6–9 C1 C4–5 E1|A6–9 B2–4 B10 C3 C6 C9 D1 D10|/D2|
|L Banach limits on indicators|A10 B3 B6–9 C1 C4–5 E3|A6–9 B2 B4 B10 C3 C6 C9 D1 D8 D10|*D1 D10 for Cesàro subclass|
|M Lebesgue measure|B3–5 B10 C1–2 C4–5 C9 D3|A6–10 B2 C3|/B9|
|W counting measure|A7–9 B2–5 B10 C1 C3–8 E1|A6 A10 C9 D1|/B9|
|H Hausdorff measure|B3–4 B10 C1–2 C4–5 C9 D6|A6–10 B2 C3|/B9|
|J Hausdorff dimension|A10 B6–9 C1–2 C4–5 C9 D6|A6–9 B2–4 B10 C3|/D1|
|P finitely additive probability|A10 B3 B6–9 E1 F1|A6–9 B2 B4 B10 C1 C3–4 C6 D1 D8 D10|*C4 only for the equal-singleton subclass|
|R regular non-Archimedean uniform probability|A6 A8 A10 B2–3 B6–8 C4–5 E3 F1|A7 A9 B4 B9–10 C1 C3 C6 C9 D1|*D10|
|Y hyperfinite prefix count|A6–8 A10 B2–3 B5–8 C4–5 E3 F1|A9 B4 B9–10 C1 C3 C6 C9 D1|*D10|
|Z Loeb probability on standard traces|A10 B3 B6–9 C1 C4–5 C9 D1 D10 E3|A6–9 B2 B4 B10 C3 C6 D8|on standard index unions|
|G category quotient|B3–4 C4 C9 D7 E1|A6–10 B2 C3|/B9|
|V directed count vector|A6–8 A10 B2–3 B6–7 C4 E1|A9 B4 B10 C1 C3 C6 C9 D1|*B5|

[open] No I cell is certified solely from a conditional construction. In particular Q requires a separate consistency audit. D2 here is reserved for symmetric intervals on ℤ. For /D2 rows the native domain is ℕ. B6–9 for ordinary real-valued statistics concern arithmetic **in ℝ**, even when B3 fails. B7–8 for count models use the enclosing ordered field. No assertion that every difference or quotient occurs as a size.
