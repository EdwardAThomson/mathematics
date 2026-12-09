"""Sanity check for Theorem 6 (four clouds, general position: load = O(n^{5/11})).
Frame: centres inf_x, inf_y, O=(0,0), E=(1,1).  A point p=(x,y) (x not in {0,1}) has
pencil coordinates a=x, b=y, r=y/x, s=(y-1)/(x-1).  For two points p, p' on the same
horizontal line, the quadruple (a, r, a', s') lies on Z(F), F = s'(a'-1) - a r + 1, and the
map (p, p') -> (a, r, a', s') is injective.  Also checks the three-collinear frame
(inf_x, inf_y, inf_diag, O) with F = a r - a' + d', d = x - y."""
import random
from fractions import Fraction as Fr
rnd = random.Random(7)
P = [(Fr(rnd.randint(2, 60), rnd.randint(1, 9)), Fr(rnd.randint(1, 40), rnd.randint(1, 9))) for _ in range(300)]
P = [p for p in P if p[0] not in (0, 1)]
rows = {}
for p in P: rows.setdefault(p[1], []).append(p)
P = [p for row in rows.values() for p in row]
# force many collisions in b: add points sharing rows
for b in list(rows)[:10]:
    for k in range(2, 12): P.append((Fr(k, 3) + 5, b))
P = list(set(p for p in P if p[0] not in (0, 1)))
seen = {}; cnt = 0
for p in P:
    for q in P:
        if p[1] != q[1]: continue
        a, r = p[0], p[1] / p[0]; a2, s2 = q[0], (q[1] - 1) / (q[0] - 1)
        assert s2 * (a2 - 1) - a * r + 1 == 0
        d2 = q[0] - q[1]
        assert a * r - a2 + d2 == 0
        key = (a, r, a2, s2); assert key not in seen; seen[key] = (p, q); cnt += 1
print("pairs checked:", cnt, "- relation holds and encoding is injective")
