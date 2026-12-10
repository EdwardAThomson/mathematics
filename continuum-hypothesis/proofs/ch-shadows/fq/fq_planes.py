"""Exact cloud loads of whole affine planes AG(2,q) and of subfield subplanes.

(1) Whole plane: F = all affine points of AG(2,q) that are not centres, with m
    centres in general position in PG(2,q) (frame [1:0:0],[0:1:0],[0:0:1],
    [1:1:1], then greedy). Prints the exact load, the counting lower bound
    ceil(|F|/(m(q+1))) and the fractional upper bound ceil(q/m).
(2) Subplane: q = p^k, the subfield GF(p^j) (j | k, j < k), centres = frame
    (defined over GF(p)), F = affine points with both coordinates in GF(p^j),
    minus centres. Its load is computed with lines of the big plane.
Run: python3 fq_planes.py
"""
import itertools, sys, time
from gf import GF, normalize, line_through
from flowload import load


def proj_points(F):
    q = F.q
    pts = [(1, a, b) for a in range(q) for b in range(q)]  # placeholder, replaced below
    pts = []
    for a in range(q):
        for b in range(q):
            pts.append((a, b, 1))
    for a in range(q):
        pts.append((1, a, 0))
    pts.append((0, 1, 0))
    return pts


def collinear(F, u, v, w):
    from gf import cross
    l = cross(F, u, v)
    m, a = F.mul, F.add
    return a[a[m[l[0]][w[0]]][m[l[1]][w[1]]]][m[l[2]][w[2]]] == 0


def general_centres(F, m):
    frame = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
    cs = [normalize(F, c) for c in frame][:m]
    for c in proj_points(F):
        if len(cs) >= m:
            break
        c = normalize(F, c)
        if c in cs:
            continue
        if all(not collinear(F, a, b, c) for a, b in itertools.combinations(cs, 2)):
            cs.append(c)
    if len(cs) < m:
        return None
    return cs


def config_load(F, centres, affine_pts):
    cset = set(centres)
    slots = []
    for (a, b) in affine_pts:
        x = (a, b, 1)
        if normalize(F, x) in cset:
            continue
        slots.append([(i, line_through(F, c, x)) for i, c in enumerate(centres)])
    nslots = len({t for sl in slots for t in sl})
    return len(slots), load(slots), nslots


def main():
    rows = eq_lb = eq_ub = 0
    print('# (1) whole affine plane AG(2,q), m centres in general position')
    print('q  p^k   m  |F|   load  ceil(|F|/slots)  frac_ub   load/sqrt|F|')
    for (p, k) in [(2, 1), (3, 1), (2, 2), (5, 1), (7, 1), (2, 3), (3, 2), (11, 1), (13, 1), (2, 4), (17, 1), (19, 1), (23, 1), (5, 2), (3, 3), (29, 1), (31, 1), (2, 5)]:
        F = GF(p, k)
        q = F.q
        aff = [(a, b) for a in range(q) for b in range(q)]
        for m in range(2, 7):
            cs = general_centres(F, m)
            if cs is None:
                continue
            n, L, ns = config_load(F, cs, aff)
            lb = -(-n // ns)
            ub = -(-q // m)
            rows += 1; eq_lb += (L == lb); eq_ub += (L == ub)
            print(f'{q:3d} {p}^{k}  {m}  {n:4d}  {L:4d}  {lb:6d}  {ub:6d}   {L / n ** 0.5:.3f}', flush=True)
    print('# whole-plane rows:', rows, ' load = ceil(|F|/slots):', eq_lb, ' load = ceil(q/m):', eq_ub)
    print()
    print('# (2) subfield subplanes AG(2,p^j) inside AG(2,p^k), frame centres (m=4)')
    print('p^k   p^j   |F|  load  ceil(|F|/slots)')
    for (p, k, j) in [(2, 2, 1), (3, 2, 1), (2, 3, 1), (2, 4, 1), (2, 4, 2), (5, 2, 1), (3, 3, 1), (7, 2, 1), (2, 5, 1)]:
        F = GF(p, k)
        sub = F.subfield(j)
        aff = [(a, b) for a in sub for b in sub]
        for m in (3, 4):
            cs = general_centres(F, m)
            n, L, ns = config_load(F, cs, aff)
            lb = -(-n // ns)
            print(f'{p}^{k}  {p}^{j}  m={m}  {n:4d}  {L:3d}  {lb:4d}', flush=True)


if __name__ == '__main__':
    main()
