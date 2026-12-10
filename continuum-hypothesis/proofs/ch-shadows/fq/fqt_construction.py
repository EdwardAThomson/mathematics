"""Polynomial analogue over F_p(t) of the Roche-Newton–Warren Omega(N^{3/2})
construction, and its exact cloud loads.

Points: (i/j, k/j) with j monic, deg i, deg k, deg j < d, gcd(i,j) = gcd(k,j) = 1.
Centres: four points of F_p^2 in general position (the frame (0,0),(1,0),(0,1),(1,1)),
plus, for m = 5, 6, extra points of F_p^2 in general position when p allows.
Each point lies on one line of each pencil; the line through centre (x0,y0) is
named by its slope (b - y0)/(a - x0) in lowest terms (or 'vertical').
Since a - x0 = (i - x0 j)/j and b - y0 = (k - y0 j)/j, every slope is a ratio of two
polynomials of degree < d, so each pencil uses O(p^{2d}) lines while there are
about p^{3d} points: rich points ~ N^{3/2}, load ~ n^{1/3}.
Run: python3 fqt_construction.py
"""
import itertools, math, sys
from flowload import load


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def sub(a, b, p):
    n = max(len(a), len(b))
    return trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)])


def scal(c, a, p):
    return trim([(c * x) % p for x in a])


def divmod_poly(a, b, p):
    a = list(a); q = [0] * max(len(a) - len(b) + 1, 1)
    inv = pow(b[-1], p - 2, p)
    while len(trim(a)) >= len(b):
        a = list(trim(a))
        s = len(a) - len(b); c = a[-1] * inv % p
        q[s] = c
        for i, bi in enumerate(b):
            a[s + i] = (a[s + i] - c * bi) % p
    return trim(q), trim(a)


def gcd(a, b, p):
    while b:
        a, b = b, divmod_poly(a, b, p)[1]
    return a


def reduce_frac(num, den, p):
    g = gcd(num, den, p)
    num = divmod_poly(num, g, p)[0]; den = divmod_poly(den, g, p)[0]
    c = pow(den[-1], p - 2, p)
    return scal(c, num, p), scal(c, den, p)


def polys(p, d):
    return [trim(c) for c in itertools.product(range(p), repeat=d)]


def monic(p, d):
    out = []
    for e in range(d):
        for c in itertools.product(range(p), repeat=e):
            out.append(tuple(c) + (1,))
    return out


def general_position_points(p, m):
    frame = [(0, 0), (1, 0), (0, 1), (1, 1)]
    cs = frame[:m]
    def col(u, v, w):
        return ((v[0] - u[0]) * (w[1] - u[1]) - (v[1] - u[1]) * (w[0] - u[0])) % p == 0
    for c in itertools.product(range(p), repeat=2):
        if len(cs) >= m:
            break
        if c in cs:
            continue
        if all(not col(a, b, c) for a, b in itertools.combinations(cs, 2)):
            cs.append(c)
    return cs if len(cs) == m else None


def build(p, d, m):
    cs = general_position_points(p, m)
    if cs is None:
        return None
    P = polys(p, d)
    pts = []
    for j in monic(p, d):
        cop = [i for i in P if gcd(i, j, p) == (1,) or (len(gcd(i, j, p)) == 1)]
        for i in cop:
            for k in cop:
                pts.append((i, k, j))
    slots, centres_hit = [], 0
    for (i, k, j) in pts:
        sl = []
        bad = False
        for ci, (x0, y0) in enumerate(cs):
            num = sub(k, scal(y0, j, p), p)     # (b - y0) * j
            den = sub(i, scal(x0, j, p), p)     # (a - x0) * j
            if not den and not num:
                bad = True; break               # the point is this centre
            if not den:
                sl.append((ci, 'vertical'))
            else:
                sl.append((ci, reduce_frac(num, den, p)))
        if bad:
            centres_hit += 1; continue
        slots.append(sl)
    return cs, slots


if __name__ == '__main__':
    print('p d m   n(points)  max lines/pencil N  n/N^1.5   Hall(T=all)  exact load  load/n^(1/3)')
    for (p, d) in [(2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3), (5, 2), (2, 6)]:
        for m in (4, 5, 6):
            r = build(p, d, m)
            if r is None:
                continue
            cs, slots = r
            n = len(slots)
            per = [len({sl[c] for sl in slots}) for c in range(m)]
            N = max(per); T = sum(per)
            L = load(slots) if n <= 70000 else None
            print(f'{p} {d} {m}  {n:8d}  {N:8d}  {n / N ** 1.5:.3f}   {math.ceil(n / T):4d}   {L}   {L / n ** (1/3) if L else float("nan"):.3f}', flush=True)
