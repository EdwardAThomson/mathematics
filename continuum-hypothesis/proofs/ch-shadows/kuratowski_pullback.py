"""Explicit finite configurations for m clouds with arbitrary centres: the finite shadow of the
Schmerl / Desrochers proof (clouds -> Kuratowski's theorem in dimension m).

    Phi(y) = (q + sum_i y_i p_i) / (1 + sum_i y_i),   y in X^m,  X a set of t positive rationals.

Changing only y_i moves Phi(y) along the line through Phi(y) and p_i (a weighted average),
so the t^{m-1} axis-i lines of X^m go into at most t^{m-1} lines through p_i.  If Phi is
injective on X^m, then F = Phi(X^m) has t^m points on at most m t^{m-1} slots, and
Lemma 1 gives load(F) >= t/m = |F|^{1/m}/m.  No forcing is needed.
Injectivity is checked exactly; the load is computed exactly by max-flow."""
import random, sys
from fractions import Fraction as Fr
from itertools import product
from projective_clouds import load

def config(centres, t, seed=1, q=(Fr(1, 3), Fr(2, 7))):
    rnd = random.Random(seed)
    X = sorted({Fr(rnd.randint(1, 10**6), rnd.randint(1, 10**6)) for _ in range(t)})
    pts = []
    for y in product(X, repeat=len(centres)):
        s = 1 + sum(y)
        pts.append(((q[0] + sum(yi * p[0] for yi, p in zip(y, centres))) / s,
                    (q[1] + sum(yi * p[1] for yi, p in zip(y, centres))) / s))
    assert len(set(pts)) == len(pts), "Phi not injective; change seed"
    return pts

if __name__ == '__main__':
    shapes = {
      3: [(1, 0), (0, 1), (-1, -1)],
      4: [(1, 0), (0, 1), (-3, 2), (5, -7)],          # general position: no 3 collinear
      5: [(2, 0), (0, 3), (-5, 1), (1, -4), (7, 11)],
    }
    for m, P in shapes.items():
        Ch = [(Fr(a), Fr(b), Fr(1)) for a, b in P]
        for t in ([3, 4, 5, 6, 8] if m == 3 else [3, 4, 5, 6] if m == 4 else [3, 4]):
            F = config([(Fr(a), Fr(b)) for a, b in P], t)
            k, L = load(F, Ch)
            print(f"m={m} t={t}  |F|={len(F):5d}  slots={L:5d}  load={k}  (bound t/m={t/m:.2f})", flush=True)
