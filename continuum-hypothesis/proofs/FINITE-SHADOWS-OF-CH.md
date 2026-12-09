# Finite shadows of the continuum hypothesis

> **Release note (2026-12-04).** In this note, "refereed", "referee" and "review" mean checks by AI models (a different model, or a separate AI session that did not write the proof). Nothing here has been checked by a human referee. See [the proofs README](README.md).

Written 2026-11-29. This is idea 3 from the CH list: take the combinatorial
equivalents of CH (and of 2^ℵ₀ ≤ ℵₙ), make finite versions, compute them,
and see what survives as sizes grow. Code and data are in `ch-shadows/`.

Tags: **[classical]** a published theorem (source named), **[checked]** the
statement was read in a source on 2026-11-29, **[proved]** argued in full
here, **[script]** computed by the named script, **[recalled]** from memory
and not checked, **[open]**.

## 0. In plain language

> **Literature check (2026-11-29, fourth pass, §11).** The pencil bounds
> behind §7 and §9 are already known. Roche-Newton and Warren, *Improved
> bounds for pencils of lines* (arXiv 1805.09188), prove at most O(n^{11/6})
> 4-rich points for four non-collinear pencils. That is the bound that
> Theorem 6 re-derives. They also construct Ω(n^{3/2}) 4-rich points for
> four, or any m, pencils in general position. That construction gives
> cloud load ≳ n^{1/3}, which **refutes the §10 conjecture e₄ = 1/4**. What
> is new here is the bridge: Hall's lemma turns their incidence bounds into
> cloud loads, and those line up with Komjáth–Schmerl.

- **Every finite version is a counting problem, and that is provable.** Each
  finite shadow asks you to hand each point to one of m "centres" without
  overloading any line through a centre. That is a bipartite assignment, so
  by Hall's theorem the only obstruction is density: too many points sitting
  on too few lines. The infinite theorems are not about density. That is why
  the finite shadows cannot see CH (§2).
- **Two clouds are easy to understand.** For 2 centres the worst n-point
  configuration has load about √n/2, from a "projective grid". On the
  integer grid the load grows, slowly and only when N+1 has many divisors
  (§4).
- **The main new fact is a ZFC theorem about finite point sets.** For every
  number m of clouds, every choice of centres, and every bound k, some finite
  set of points in the plane cannot be split into m clouds with load ≤ k. So
  the finite shadow looks like ¬CH at every level of the ℵₙ ladder, in ZFC.
  The first proof (§5) goes through a universe where CH fails (Schmerl's
  theorem, compactness, Tarski transfer). The second pass (§7) found a
  direct, explicit proof. It is the finite shadow of Schmerl's own argument:
  m clouds pull back to Kuratowski's m-dimensional grid, which gives load
  ≥ n^{1/m}/m on n points.
- **Growth rates (§7).** Two and three clouds both have load Θ(√n), and for
  three clouds the extremal sets are multiplicative grids {(2^i, 2^j)}. Four
  clouds are where the geometry starts to matter. The exponent lies between
  1/4 and 1/2.
- **Third pass (§9): four clouds really are harder to overload than three.**
  If the centres are not all collinear, four clouds have load O(n^{5/11}),
  while three have Θ(n^{1/2}). The proof combines Cauchy–Schwarz with the
  four-variable Elekes–Szabó theorem of Raz–Sharir–de Zeeuw. This is the
  first finite trace of the 3 → 4 cloud step, which in Komjáth–Schmerl is
  the step between CH and 2^ℵ₀ = ℵ₂. The incidence bound itself turned out
  to be known (Roche-Newton–Warren, §11). The true range is 1/3 to 5/11, for
  every m ≥ 4.

## 1. The infinite theorems

| Name | Statement | Status |
|---|---|---|
| Sierpiński (1919) | CH ⇔ ℝ² = A ∪ B, A countable on every vertical line, B countable on every horizontal line | [classical] |
| Kuratowski (1951) | \|X\| ≤ ℵₙ ⇔ X^{n+2} = A₁ ∪ … ∪ A_{n+2}, A_i finite on every line parallel to axis i | [classical], [recalled] |
| Davies (1963) | 2^ℵ₀ ≤ ℵₙ ⇔ ℝ² is a union of n+2 sets, the i-th finite on every line of direction dᵢ | [classical], [recalled]: the exact form was not in the sources read |
| Komjáth (2001) / Schmerl (2003) | 2^ℵ₀ ≤ ℵₙ ⇔ ℝ² is covered by n+2 clouds. A *cloud around a* is a set meeting every line through a in a finite set. Komjáth proved ⇒ ("Three clouds may cover the plane", APAL 109), Schmerl proved ⇐ ("How many clouds cover the plane?", Fund. Math. 177) | [checked] in Soukup, *Davies-trees in infinite combinatorics*, Thm 5.2, and Desrochers, *Clouds in higher dimensions* (arXiv 1910.06406) |
| Erdős–Kakutani (1943) | CH ⇔ ℝ∖{0} is a union of countably many ℚ-linearly independent sets | [classical], [recalled] |

The Davies sets are clouds whose centres sit at infinity, one per direction.
Sierpiński's sets are the case of two directions.

## 2. The finite model, and why it is only counting [proved]

Take a finite set F of points, centres c₁,…,c_m (points, or directions), and
k ≥ 1. An *assignment* gives each p ∈ F a centre i(p) ≠ p. Its *load* is the
largest number of points of F that sit on one line through c_i and are
assigned to i, maximised over i and over lines. Let k_m(F) be the least
load.

**Lemma 1 (Hall).** Call a pair (i, line through c_i) a *slot*. Then

  k_m(F) = ⌈ max over sets of slots T of  #{p ∈ F : every slot of p is in T} / |T| ⌉.

*Proof.* Each point needs one unit of capacity from one of its own slots,
and each slot has capacity k. That is bipartite b-matching, and by max-flow
min-cut, integral flows exist exactly when Hall's condition holds with
capacity k. ∎

So for finite sets, **density is the only obstruction**. Two consequences:

- The integer program is not needed. `ch-shadows/shadows_flow.py` computes
  k_m exactly by integer max-flow. It agrees with the MILP in
  `ch-shadows/clouds.py` on every case we ran both on (N ≤ 100) [script].
- In the infinite theorems, density never fails. An infinite set of slots T
  covers at most |T|·ℵ₀ = |T| points. So the CH content of Sierpiński,
  Davies and Komjáth–Schmerl is not a counting phenomenon. The proofs use a
  well-order whose initial segments are smaller, and that has no finite
  analogue. Finite shadows can only measure counting, and so they cannot see
  where the ℵₙ thresholds sit. This is the main structural finding. Sections
  3–5 measure what the counting does say.

## 3. Directions: Sierpiński, Kuratowski, Davies

**Sierpiński and Kuratowski on the grid [proved].** On [N]^d with the d axis
directions, k = ⌈N/d⌉. Lower bound: each A_i has at most N^{d−1}k points, and
together they must hold all N^d. Upper bound: put x in A_{(Σxⱼ) mod d}. In
the infinite theorem each extra dimension buys one more aleph. Here each
extra dimension only divides the load by a constant: it is linear, with no
jump.

**Three directions (1,0), (0,1), (1,1)** [script, `shadows_flow.py`]:

| N | 4 | 7 | 10 | 15 | 20 |
|---|---|---|---|---|---|
| k_min | 2 | 2 | 3 | 5 | 6 |
| LP value | 1.08 | 1.88 | 2.69 | 4.02 | 5.36 |

This is linear, about 0.27N. Centres at infinity are the worst case: every
parallel line is long.

**The finite affine plane AG(2,p)** is the homogeneous model, where every
line has p points and every centre has p+1 lines. For every m from 2 to 5,
every prime p from 5 to 47, and the centres we tried, the answer is exactly
the counting bound ⌈p²/(m(p+1))⌉ [script, `affine_plane.py`, 52 cases]. Clouds
and directions are indistinguishable there, which is expected: the collineation
group of the projective plane moves a finite centre to a point at infinity. Every m behaves the same
way. There is no threshold.

## 4. Clouds on the integer grid: arithmetic, not set theory

Centres are lattice points just outside [0,N)²: c₁ = (−1,−1), c₂ = (N,−1),
c₃ = (−1,N), and c₄ = (N,N) [script, `sweep.py`; raw output in
`ch-shadows/data/`].

| clouds | sizes | k_min observed |
|---|---|---|
| 2 (c₁,c₂) | N = 5…250 | 1 (11 sizes), 2 (150), 3 (72), 4 (13); N = 359 gives 5 |
| 3 (c₁,c₂,c₃) | N = 5…170 | 1 (137 sizes), 2 (29); N = 359 and 419 give 3 |
| 4 (c₁,…,c₄) | N ∈ {47,119,167,179,239,359,419} | 1, then 2 at every listed N ≥ 119 |

The large values sit at N with N+1 highly composite. With 2 clouds, the
sizes where k = 4 (N = 119, 125, 139, 143, 167, 179, 197, …) all have N odd,
and the mean of τ(N+1) rises with k: 2.6, 4.0, 8.3, 14.5 for k = 1, 2, 3, 4.
For each N, adding a cloud lowers the load by about one.

**Proposition 2 [proved; construction checked by script].** For two clouds at
(−1,−1) and (N,−1): if lcm(1,…,2t) divides N+1, then k₂ ≥ ⌈t/2⌉. So along
N+1 = lcm(1,…,2t), k₂ ≥ (1/4 − o(1))·ln N, and k₂ is unbounded on the grid.

*Proof.* Write M = N+1. Use the pencil coordinates u = (x+1)/(y+1) (the
c₁-line through (x,y)) and w = (N−x)/(y+1) (the c₂-line). Then u + w =
M/(y+1). For integers 1 ≤ i, j ≤ t, set y+1 = M/(i+j) and x+1 = iM/(i+j).
Both are integers in [1,N] because (i+j) | M. That gives t² grid points on t
lines from each pencil, so the Hall density is t²/2t = t/2. ∎

The observed values are larger than this bound: k = 4 already at N = 119.
Better configurations use rational u, w of small height.

**Placement matters, and that matters for the reading.** With "generic"
rational centres (−1/3,−1/7) and (N+2/5,−1/2), two clouds already give k = 1
for every N we tried, up to 240. Lines through such a centre meet the
lattice at most once or twice. With interior lattice centres, three clouds
give k = 2 or 3 and four give k = 1. So "2 clouds fail, 3 clouds suffice"
does not survive as a finite pattern. What the grid sees is the arithmetic
of where the centres sit relative to the lattice. Hall's lemma explains why:
the load is the density of the densest "projective grid" that the lattice
happens to contain.

**Certificates.** `ch-shadows/certs/` has two checkable point sets.
`certificate.py check` verifies them with exact arithmetic, without the flow
code:
- `three_clouds_N359_load3.json`: 2,770 grid points on 1,321 lines through
  c₁, c₂, c₃. Every 3-cloud assignment has load ≥ 3.
- `two_clouds_N359_load5.json`: 2,160 points on 480 lines. Every 2-cloud
  assignment has load ≥ 5.

## 5. The finite shadow is a ZFC theorem, proved through ¬CH

Let f_m(n) be the largest k_m(F) over n-point sets F ⊂ ℝ², for fixed centres
c₁,…,c_m.

**Theorem 3 [proved, modulo Schmerl's theorem].** In ZFC: for every m ≥ 1,
every choice of centres c₁,…,c_m ∈ ℝ², and every k, there is a finite F ⊂ ℝ²
with k_m(F) > k. That is, f_m is unbounded.

*Proof.* The case m = 1 is trivial: take k+1 points on one line through c₁.
Now let m ≥ 2. Force with Add(ω, ℵ_{m−1}), so that 2^ℵ₀ = ℵ_{m−1} > ℵ_{m−2}
in V[G]. By Schmerl's theorem applied in V[G], ℝ² is not covered by m clouds.

Suppose, in V[G], every finite F had k_m(F) ≤ k. Each requirement "this
line through c_i has at most k points assigned to i" involves only finitely
many points at a time. So by compactness (Tychonoff on m^{ℝ²}, or the
ultrafilter lemma), there would be an assignment of all of ℝ² with load ≤ k.
Its classes would be clouds, which is a contradiction. So in V[G] some F
with n points has k_m(F) > k.

For fixed n and k, "there are n distinct points such that every one of the
m^n assignments has a line through its own centre carrying more than k of
its points" is a first-order formula Φ_{n,k}(c⃗) of ordered fields.
Collinearity is a polynomial equation. The field ℝ^V is real closed and sits
inside ℝ^{V[G]}, so by Tarski's model completeness of real closed fields,
ℝ^V ≺ ℝ^{V[G]}. Hence Φ_{n,k}(c⃗) holds in V. The number n is the same in
both, because forcing adds no natural numbers. ∎

What this says:

- At every rung of the ℵₙ ladder, the finite shadow is on the ¬CH side. The
  infinite question "is 2^ℵ₀ ≤ ℵ_{m−2}?" is independent. Its finite shadow
  "is f_m bounded?" is a theorem, with answer *no* for every m.
- Normally a finite statement is proved in PA and the set theory is
  decoration. This proof went through a forcing extension. The second pass
  (§7, Theorem 5) removes the detour by making Schmerl's argument finite.
  So the forcing proof is a correct but roundabout route, not a necessity.
- Under CH, ℝ² *is* a union of 3 clouds, and the sections are finite but not
  uniformly bounded. Theorem 3 says they cannot be uniformly bounded in any
  universe.

## 6. Growth rates

- **m = 2 [proved].** f₂(n) = Θ(√n) for configurations that avoid the line
  c₁c₂. Lower bound: a projective image of a t×t grid with its two parallel
  classes sent to the two pencils. It has t² points on 2t slots, so the load
  is ⌈t/2⌉. Upper bound: a bipartite graph with e edges and v vertices has
  e/v ≤ √e/2, and Lemma 1 turns that into the load.
- **m ≥ 3:** see §7. (An earlier draft of this item quoted a recalled
  "L^{11/6} triple points" bound for three non-collinear pencils. That is
  wrong as stated: the multiplicative grid of §7 has Θ(L²) triple points.)
- **Erdős–Kakutani shadow** [script, `kakutani_shadow.py`]. By Edmonds'
  matroid covering theorem, the least number of independent sets covering a
  finite set is ⌈max over flats |F|/rank F⌉: density again. For F₂ⁿ∖{0} this
  is ⌈(2ⁿ−1)/n⌉. Greedy reaches it for n ≤ 5 and overshoots by up to 4% for
  n ≤ 12. For the integers 2…N under multiplication (independent means
  multiplicatively independent, which is ℚ-independence of the logs), the
  smooth flats give lower bounds 8, 12, 17, 28, 42, 63 at N = 50, 100, 200,
  500, 1000, 2000. That is far above N/π(N), because the densest flat is a
  set of smooth numbers, not the whole set. Greedy upper bounds are about
  2.4× higher. Exact values need a matroid-partition run [open].

## 7. Second pass (2026-11-29): explicit configurations and growth rates

Let f_m(n) be the largest load over n-point sets, for given centres (§5).

**Projective invariance [proved].** A collineation of the projective plane
maps lines through c to lines through its image. So k_m(F) is unchanged when
the centres and F are moved together. Any three non-collinear centres are
projectively equivalent, so f₃ does not depend on which non-collinear
triple you take. Four centres fall into three types: all collinear, exactly
three collinear, or in general position. `ch-shadows/projective_clouds.py`
takes centres as homogeneous triples, so centres at infinity are allowed.

**Upper bound for every m ≥ 2 [proved].** Use only two of the centres. For
F off the line joining them, §6 gives load ≤ ⌈√n/2⌉. So f_m(n) ≤ ⌈√n/2⌉.

**Theorem 4 (three clouds) [proved; checked by script].** f₃(n) = Θ(√n).
Take the centres ∞_x (vertical lines), ∞_y (horizontal lines) and the origin
(lines y = rx). The set F = {(2^i, 2^j) : 0 ≤ i, j < t} has t² points on t
vertical, t horizontal and 2t−1 ratio lines. Its Hall density is t²/(4t−1),
so its load is at least ⌈t²/(4t−1)⌉. The exact loads from max-flow are 2, 3,
4, 5, 7, 9, 13 for t = 4, 8, 12, 16, 24, 32, 48: exactly ⌈t²/(4t−1)⌉ every
time. By
projective invariance this holds for every non-collinear triple of centres.
It is the Elekes–Szabó "group" case, coming from the multiplicative group.

**Theorem 5 (every m: an explicit Theorem 3) [proved; checked by script].**
For any centres p₁,…,p_m, a base point q and a finite set X of positive
reals, put

  Φ(y) = (q + Σᵢ yᵢ pᵢ) / (1 + Σᵢ yᵢ),   y ∈ X^m.

Changing only yᵢ moves Φ(y) along the line through Φ(y) and pᵢ, because Φ is
a weighted average. So each of the t^{m−1} axis-i lines of the grid X^m lands
in one line through pᵢ. If Φ is injective on X^m, which holds for generic X
and q and is checked exactly in the script, then F = Φ(X^m) has t^m points on
at most m·t^{m−1} slots. Lemma 1 then gives

  load(F) ≥ t/m = |F|^{1/m}/m.

This is exactly the finite shadow of Schmerl's proof. As reproduced in
Desrochers (arXiv 1910.06406, Thm 3.1, read 2026-11-29 [checked]), that proof
maps lines through the m centres to the axis-parallel lines of ℝ^m by a
collineation and then applies Kuratowski's theorem. Here Kuratowski's
infinite grid X^m becomes the finite grid with load ≥ t/m. The infinite
dictionary reads "m clouds cover ⇔ 2^ℵ₀ ≤ ℵ_{m−2}". The finite one reads "m
clouds can be forced to load n^{1/m}". The index of the aleph becomes the
degree of the root.

Script check (`kuratowski_pullback.py`, exact loads): for m = 3 and
t = 4, 5, 6, 8 the load is 2, 2, 2, 3. For m = 4 in general position and
t = 5, 6 it is 2, 2. In every case the slot count is exactly m·t^{m−1}.
Larger runs (`data/kuratowski_pullback_big.txt`): for m = 4, t = 8, 10, 12
give loads 2, 3, 3 on 4,096, 10,000 and 20,736 points. For m = 5, t = 6, 8
give 2, 2.

**Four clouds: the three types** [script, `four_clouds_search.py`]:

| type of 4 centres | best family tried | \|F\| | load | log load / log \|F\| |
|---|---|---|---|---|
| all collinear (4 directions) | lattice [1..40]² | 1,600 | 8 | 0.28 (load is Θ(√n) for lattices) |
| exactly 3 collinear (∞_x, ∞_y, ∞_diag, O) | x, y, x−y all 13-smooth, ≤ 50,000 | 158,628 | 32 | 0.29 |
| general position | Kuratowski pullback, t = 12 | 20,736 | 3 | 0.11 |
| general position | Størmer pairs (x, x−1 both 19-smooth) | 27,390 | 2 | 0.07 |

Four collinear centres behave like lattice directions, so their load is
Θ(√n) (§3). For the other two types we only know 1/4 ≤ exponent ≤ 1/2.

- **Exactly three collinear.** The points satisfy x − y ∈ D and y/x ∈ R. A
  dense configuration needs a set with few differences and few ratios at the
  same time, which is a sum-product question. Smooth numbers are the
  standard near-example, and they give the empirical exponent 0.29. The
  Erdős–Szemerédi sum-product conjecture suggests the true exponent is
  strictly below 1/2, but I have not derived that.
- **General position.** In the frame ∞_x, ∞_y, O, (1,1), a point needs
  y/x ∈ R and (y−1)/(x−1) ∈ S. This is the Elekes–Szabó setting for a
  non-group relation. I expect exponent < 1/2 here too [expected].

## 8. (Superseded by §9 and §10)

The plan that stood here was to bound the four-cloud exponent with
Elekes–Szabó. §9 carries it out.

## 9. Third pass (2026-11-29): four non-collinear clouds lose the square root

**Source [checked].** Raz, Sharir, de Zeeuw, *The Elekes–Szabó theorem in
four dimensions* (arXiv 1607.03600, Israel J. Math. 2018), Theorem 1.1, read
2026-11-29. Let F ∈ ℂ[x,y,s,t] be irreducible of degree δ, with none of
F_x, F_y, F_s, F_t identically zero. Then one of two things holds.

(i) For all finite A, B, C, D ⊂ ℂ,

  |Z(F) ∩ (A×B×C×D)| = O(|A|^{2/3}|B|^{2/3}|C|^{2/3}|D|^{2/3} + |A||B| + |A||C| + |A||D| + |B||C| + |B||D| + |C||D|),

  with the constant depending polynomially on δ.

(ii) Near every point of Z(F) outside a 2-dimensional subvariety, there are
local analytic bijections φᵢ with (x,y,s,t) ∈ Z(F) ⇔ φ₁(x)+φ₂(y)+φ₃(s)+φ₄(t) = 0.

**Theorem 6 [proved, using the source].** Let c₁,…,c_m (m ≥ 4) be centres that
are not all collinear. Then f_m(n) = O(n^{5/11}).

*Proof.* Using fewer centres can only raise the load, and any non-collinear
set contains four centres that are either in general position or have
exactly three collinear. So it is enough to treat m = 4 and these two types.

*General position.* By projective invariance, take the frame ∞_x, ∞_y,
O = (0,0), E = (1,1). A point p = (x,y) has pencil coordinates a = x,
b = y, r = y/x and s = (y−1)/(x−1). Let F be a configuration whose slots lie
in sets A, B, R, S, with L = |A|+|B|+|R|+|S|. The points with x ∈ {0,1} lie on
two vertical lines, so there are at most 2|B| of them. Ignore them at a cost
of O(L).

For the rest, write n_b for the number of points on the horizontal line
y = b. By Cauchy–Schwarz, n² ≤ |B| · Σ_b n_b². The sum Σ_b n_b² counts
ordered pairs (p, p') on a common horizontal line. Send such a pair to
(a, r, a', s'), where a, r are the coordinates of p and a', s' those of p'.
This map is injective: (a,r) fixes p and hence b, and (a', b) fixes p'. Its
image lies in A×R×A×S and on the hypersurface

  F(a, r, a', s') = s'(a'−1) − a r + 1 = 0,

because both sides equal b − 1. Checked on 2,251 pairs by
`four_cloud_upper_check.py`.

F is irreducible: its quadratic part a's' − ar has rank 4, and a reducible
quadric would be a product of linear forms. None of F_a = −r, F_r = −a,
F_{a'} = s', F_{s'} = a'−1 is zero.

F is not special. Suppose (ii) held. Fix (a', s'). The set of (a,r) on Z(F)
is then the curve ar = c with c = 1 + s'(a'−1), and it must also be a level
set of φ₁(a) + φ₂(r). So φ₁(a) + φ₂(r) = Ψ(ar) for a local bijection Ψ, and
φ₃(a') + φ₄(s') = −Ψ(1 + s'(a'−1)). The first equation forces
Ψ(z) = λ log z + const with λ ≠ 0: differentiate in a and r to get
Ψ'(z) + zΨ''(z) = 0. The second then needs ∂_{a'}∂_{s'} log(1 + s'(a'−1)) = 0.
But that mixed derivative is 1/(1 + s'(a'−1))² ≠ 0, a contradiction.

So (i) applies. Since ℝ ⊂ ℂ, it holds for real sets too. All four sets have
size at most L, so Σ_b n_b² = O(L^{8/3}). Hence n² = O(L^{11/3}), that is
n = O(L^{11/6}).

*Exactly three collinear.* Take the frame ∞_x, ∞_y, ∞_diag, O, with
coordinates a = x, b = y, d = x − y and r = y/x. The same pairing gives
(a, r, a', d') on F = a r − a' + d' = 0. This F is irreducible with nonzero
partials. It is not special: the same argument needs
∂∂ log(a' − d') = 0, but that mixed derivative is 1/(a'−d')², which is not
zero. So again n = O(L^{11/6}).

*Load.* Lemma 1 says the load is the maximum of |F'|/|T| over sub-configurations
F' whose slots all lie in T. Each such F' satisfies |F'| = O(|T|^{11/6}).
Therefore |F'|/|T| = O(|F'|^{5/11}) = O(n^{5/11}). ∎

**Where things stand:**

| centres | load exponent | source |
|---|---|---|
| 2, any | 1/2 | §6 |
| 3 non-collinear | 1/2 | Theorem 4 (multiplicative grid) |
| m ≥ 3 all collinear (directions) | 1/2 | lattice (§3) |
| m ≥ 4 not all collinear | between 1/m and 5/11 ≈ 0.455 | Theorems 5, 6 |
| 4, exactly three collinear, numerics | ≈ 0.29 at n = 158,628 | smooth numbers (§7) |

What it means: three clouds are overloaded exactly as easily as two,
because every triple of pencils carries a group structure (the
multiplicative grid). A fourth non-collinear pencil breaks the group, and
the worst case drops by a polynomial factor. In Komjáth–Schmerl the same
step from three clouds to four is the step from 2^ℵ₀ ≤ ℵ₁ to 2^ℵ₀ ≤ ℵ₂.
This is not a proof of anything about CH. It is the first place where a
finite shadow distinguishes the CH rung from the next one.

## 10. (Superseded by §11)

The conjecture e₄ = 1/4 that stood here is false (§11). The plan to attack it
is withdrawn.

## 11. Fourth pass (2026-11-29): literature check and the corrected picture

**Sources** [checked by a reading agent on 2026-11-29; I read the summaries,
not the full proofs]:
- O. Roche-Newton, A. Warren, *Improved bounds for pencils of lines*, arXiv
  1805.09188. Thm 1: four n-pencils with non-collinear centres have
  O(n^{11/6}) 4-rich points. This improves Chang–Solymosi's O(n^{2−1/24}).
  Thm 3: there are four n-pencils in general position with Ω(n^{3/2}) 4-rich
  points. Thm 4 / Prop 1: Ω_m(n^{3/2}) for m pencils in general position.
  Thm 2: Ω(n^{3/2} log^c n) for non-collinear centres. Problem 2 (general
  position, the true exponent) is open. Footnotes: three pencils give Θ(n²),
  and four collinear pencils give Θ(n²).
- M. Kokkinos, A. Warren, *On four-rich points defined by pencils*, arXiv
  2508.19061 (Discrete Comput. Geom.). It treats higher-dimensional and
  circle variants and cites the O(n^{11/6}) bound for line pencils without
  improving it.

No paper found connects these bounds to clouds, Komjáth–Schmerl or CH.

**What this does to the theorems above:**
- Theorem 4 (three clouds, Θ(√n)) is the known Θ(n²) for three pencils,
  read through Lemma 1. Not new.
- Theorem 6 (four non-collinear clouds, O(n^{5/11})) is Roche-Newton–Warren
  Thm 1 read through Lemma 1. My Cauchy–Schwarz derivation is an independent
  re-derivation, probably close to theirs. Not new as an incidence bound.
- Theorem 5 (the Kuratowski pullback, load ≥ n^{1/m}/m) is correct, but it
  is beaten by their n^{3/2} constructions for every m ≥ 4.
- Theorem 3 (unbounded loads for every m, in ZFC) also follows from their
  constructions. The forcing proof is a curiosity, not the only route.
- Still new as far as I found: Lemma 1, which reduces cloud-type
  decompositions of finite sets to Hall density, and the dictionary between
  pencil incidence exponents and the Komjáth–Schmerl ladder.

**Corrected picture.** Let e_m be the exponent of the worst m-cloud load for
centres in general position. A configuration with P points that are rich for
m pencils of N lines each has Hall density about P/(mN). With P ≈ N^{3/2},
that gives load ≈ P^{1/3}.

| clouds | load exponent | status |
|---|---|---|
| 2 | 1/2 | proved (§6) |
| 3, non-collinear | 1/2 | proved (folklore, Θ(n²) for three pencils) |
| any m, all collinear | 1/2 | proved (lattice directions) |
| m ≥ 4, general position | between 1/3 and 5/11 | 1/3 from RNW Thm 4, 5/11 from RNW Thm 1 / Theorem 6 |

So the finite shadow sees **exactly one step** of the ℵₙ ladder. Going
from 3 clouds to 4 drops the exponent from 1/2 to at most 5/11. After that it
stays at least 1/3 for every m, so the "aleph index ↔ root degree" dictionary
of §7 is false beyond m = 3. Whether e_m keeps falling, or is constant for
m ≥ 4, is open. The data in §7 cannot tell: the Kuratowski pullback and
smooth-number families sit below the 1/3 construction.

## 12. Next concrete attack

> **Follow-up (2026-12-09).** The same problem over F_q, F_p and F_q(t) is in
> [FINITE-SHADOWS-OVER-FINITE-FIELDS.md](FINITE-SHADOWS-OVER-FINITE-FIELDS.md).
> The four-cloud exponent changes with the field (1/2 over F̄_p, at most 17/35
> over F_q(t)), so the 3 → 4 step is a sum–product effect and not a trace of CH.

1. **Does e_m depend on m for m ≥ 4?** The upper bound is 5/11 for every
   m ≥ 4, from any four of the centres. Get a better upper bound for m = 5 or
   6 in general position by using all the pencils at once, for example with
   the 3-dimensional Elekes–Szabó bound applied to triples of pairs. If e_m
   falls with m, the finite ladder has more than one step after all.
2. **Implement the Roche-Newton–Warren n^{3/2} construction** and run it
   through the exact max-flow load. That confirms the 1/3 and gives a
   baseline for search.
3. **Write up the bridge.** Lemma 1 plus the dictionary is a short, citable
   note: "finite cloud decompositions are pencil incidence problems". It
   would cite Roche-Newton–Warren for the bounds.
