# What exactly is being compared?

Definitions throughout. Specify (X, D, V, ≤, s, G, T), with D a family of subsets, s:D→V, G the allowed maps and T the observations of values. Record closure of D separately. A conditional identity on existing unions is weaker than closure plus that identity. Use simultaneous sorts for products and maps between spaces. Write ≈ for equality of values, ≺ for strict order. Unless qualified, tests use raw values. Report observations separately as N (divide by positive total), S (standard part on finite elements), Q (specified quotient), or their composites. Never infer raw equality from observed equality.

## A · Comparison

|Test|Predicate|
|---|---|
|A1|v≤v on the image|
|A2|u≤v≤w implies u≤w|
|A3|u≤v≤u implies u=v, on values, never requiring equal sets|
|A4|u≤v or v≤u|
|A5|A⊆B implies sA≤sB|
|A6|proper inclusion implies sA≺sB|
|A7|finite sets ordered and tied exactly by their counts, stronger version sF = integer count in a designated embedding|
|A8|strict cardinal inequality (injection one way only) implies ≺|
|A9|any bijection A→B implies A≈B|
|A10|u+w=v+w implies u=v wherever defined, separately test cancellation of inequalities or disjoint common sets|

## B · Arithmetic

|Test|Predicate|
|---|---|
|B1|s∅=0, the designated neutral value|
|B2|all singleton values are one common e>0|
|B3|s(A⊔B)=sA+sB on disjoint pairs|
|B4|same for a disjoint sequence using the least upper bound of finite partial sums, or name another summation law|
|B5|s(A×B)=sA·sB for specified product sizes|
|B6|both distributive laws on the designated arithmetic|
|B7|a≤b gives a unique nonnegative difference solving a+x=b, distinguish group completion from realisation by sets|
|B8|ratios a/b for b>0 in an ordered field extending the arithmetic, stronger version requires values realised as probabilities|
|B9|Archimedean test for positive finite a,b, some na>b, distinguishing external infinity symbols from internal infinite numbers|
|B10|↑ unions give suprema, ↓ intersections give infima, separately require finite starting mass for ↓|

## C · Symmetries

Invariance means s(gA)=sA whenever typed. C1 tests translations including forward shifts on rays. C2 tests s(rA)=r^d s(A) for r>0 with declared exponent d and scalar action (also test d=0). C3 tests all ambient permutations, C4 finite support only. C5 tests surjective isometries or, separately, isometric embeddings. C6 tests computable bijections with a declared presentation, distinguishing ambient maps from computable maps between subsets. C7 requires an explicitly named structure and its automorphisms. C8 compares induced orders or identified numerical outputs under all enumerations, all increasing finite exhaustions, or a declared family of nets. C9 means A△B in a named ideal implies A≈B. Separate finite, density-zero, Lebesgue-null and meagre ideals.

|Domain|Specific tests and limitations|
|---|---|
|Nonnegative integers|prefix [0,n) for lengths n≥1, successor, integer dilations, recursive presentation|
|Integers|bilateral shifts, reflection, symmetric windows [−n,n], compare with one-sided limits|
|Rationals|rational translations and dilations, reduced-fraction height versus enumeration, inherited metric|
|Real line|translations, reflection, d=1, Borel versus completed versus full domain|
|Unit interval|reflection, partial translations, or circle rotations with endpoints identified explicitly|
|Euclidean d-space|rigid motions, similarities, volume exponent d versus Hausdorff exponent t, boxes versus balls|
|Bare set|permutations and directed finite samples, no implicit enumeration, metric or algorithm|

[proved] On ℤ, ℚ, ℝ and ℝ^d a ray of integer multiples of one nonzero vector shifts strictly inside itself. On the interval use {2^(−n): n≥0} under halving for d=0. Reflection alone has no such witness since applying it twice reverses the alleged strict inclusion chain back to its start. On a bare set with a two-sided countable orbit the same ray argument applies to C3. ZF requires the orbit hypothesis.

## D · Observations

D1 requires equality to lim |A∩[0,n)|/n wherever defined. D2 is identical for ordinary asymptotic density on nonnegative integers, symmetric windows on ℤ, and otherwise requires a stated averaging scheme. D3 requires equality to Lebesgue measure on all measurable sets of the specified space. D4 requires uniform finite-space frequencies after normalisation, or separately all prescribed weighted laws with weights as data. D5 distinguishes factorisation through cardinality (A9), strict preservation (A8), and recovery (sA=sB implies equipotence). D6 distinguishes equality to H^t, equality to dimension, and recovery of the critical exponent from a family. D7 distinguishes recognising meagreness as zero from factoring through the Boolean algebra modulo meagre sets. D8 distinguishes equality of iterated integrals from equality to a specified joint value, for indicators or functions, specifying section domains. D9 requires rectangle probabilities to factor for a specified joint law, distinct from independence of events within one law. D10 requires agreement with existing sample limits for a named scheme, separately testing existence for all inputs and convergence in probability versus deterministic convergence.

## E · Existence and description

For a fixed package P, E1–3 ask if ∃s P is provable in ZF, ZF+DC, ZFC respectively. E4 asks consistency with no free ultrafilter on ω, separately whether a witness defines one. E5 asks for a uniform construction without extra choice data, distinct from needing a class choice principle. E6–7 ask for a formula defining a unique graph without parameters or with one real. Specify the model and whether defining the comparison alone suffices. E8 tests Borel, analytic, and individual projective levels of coded graphs/comparisons with explicit parameters. E9 asks agreement on shared inputs between named transitive models. E10 distinguishes uniqueness on the nose, up to order/arithmetic isomorphism, and equivariance under domain isomorphisms. E11 requires an algorithm on stated names with an error bound or a separate limit procedure. E12 specialises E9 to forcing, distinguishing preservation of old comparisons from totality on new sets.

## F · Information

F1 asks for fixed probes and a decoder realising every bit string by varying s. F2 uses first-order arithmetic expanded by the indicated comparison predicate on coded probes. [proved] Pure arithmetic on the same standard integers is unchanged by expanding the language, by induction on formulas omitting the predicate. F3 intersects all induced preorders of a nonempty class. F4 asks whether expansion defines a real previously undefinable with the allowed parameters. F5 counts distinct comparison diagrams or bounds their degrees for a fixed countable probe list. F6 asks for uniform interpretation in the original structure with its specified sorts, distinct from set-theoretic definability.

[proved] A uniform algorithm for D1 from membership bits even on convergent inputs cannot guarantee error <1/3. Complete the finitely queried zero answers on the empty input by ones everywhere else. The same output would approximate both 0 and 1. Prefix frequencies still give a limit procedure on this promise domain.
