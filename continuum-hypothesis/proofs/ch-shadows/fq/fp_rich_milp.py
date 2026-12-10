"""Exact maxima of rich points for pencils over a prime field F_p, by MILP (HiGHS).

Frame centres: c1 = infinity in x (vertical lines x = a), c2 = infinity in y
(horizontal lines y = b), c3 = O = (0,0) (lines through O), c4 = E = (1,1).
For m = 3 we use c1, c2, c3 (three non-collinear), for m = 4 all four (general
position). Affine points that are centres are excluded.

h_m(N) = max number of affine points all of whose m lines lie in chosen sets of
exactly N lines per pencil.
g_m(t) = max number of such points when t lines in total are chosen (any split).
f_m(n) = max over n-point sets of the exact cloud load = max_t ceil(min(n, g_m(t))/t)
(Lemma 1: a set F has load = ceil(max_T |cov_F(T)|/|T|), and the best F of size n
is a subset of the best covered set).
Run: python3 fp_rich_milp.py 7 11 13
"""
import sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix


def incidence(p, m):
    inv = [None] + [pow(x, p - 2, p) for x in range(1, p)]
    pts, lines = [], {}
    def lid(key):
        if key not in lines:
            lines[key] = len(lines)
        return lines[key]
    rows = []
    for x in range(p):
        for y in range(p):
            if (x, y) == (0, 0) or (m >= 4 and (x, y) == (1, 1)):
                continue
            ls = [lid(('V', x)), lid(('H', y))]
            ls.append(lid(('O', 'inf' if x == 0 else y * inv[x] % p)))
            if m >= 4:
                ls.append(lid(('E', 'inf' if x == 1 else (y - 1) * inv[(x - 1) % p] % p)))
            rows.append(ls)
    pencil = {v: k[0] for k, v in lines.items()}
    return rows, len(lines), pencil


def solve(p, m, N=None, t=None, time_limit=120):
    rows, L, pencil = incidence(p, m)
    P = len(rows)
    nv = L + P
    c = np.zeros(nv); c[L:] = -1.0
    A = lil_matrix((P * m + (m if N is not None else 1), nv))
    r = 0
    for i, ls in enumerate(rows):
        for l in ls:
            A[r, L + i] = 1; A[r, l] = -1; r += 1
    lo = [-np.inf] * (P * m); hi = [0.0] * (P * m)
    if N is not None:
        names = sorted(set(pencil.values()))
        for nm in names:
            for l in range(L):
                if pencil[l] == nm:
                    A[r, l] = 1
            lo.append(N); hi.append(N); r += 1
    else:
        for l in range(L):
            A[r, l] = 1
        lo.append(t); hi.append(t); r += 1
    integ = np.zeros(nv); integ[:L] = 1
    res = milp(c, constraints=LinearConstraint(A.tocsr(), lo, hi), integrality=integ,
               bounds=Bounds(0, 1), options={'time_limit': time_limit})
    val = int(round(-res.fun)) if res.x is not None else None
    bound = getattr(res, 'mip_dual_bound', None)
    exact = res.status == 0
    return val, exact, (None if bound is None else -bound)


if __name__ == '__main__':
    primes = [int(a) for a in sys.argv[1:]] or [7, 11, 13]
    for p in primes:
        print(f'# p = {p}')
        for m in (3, 4):
            out = []
            for N in range(2, p + 1):
                v, ex, b = solve(p, m, N=N)
                out.append(f'{N}:{v}{"" if ex else "?"}')
            print(f'h_{m}(N), N lines per pencil:', ' '.join(out), flush=True)
        g = {}
        for t in range(4, incidence(p, 4)[1] + 1):
            v, ex, b = solve(p, 4, t=t)
            g[t] = (v, ex)
        print('g_4(t):', ' '.join(f'{t}:{v}{"" if ex else "?"}' for t, (v, ex) in g.items()), flush=True)
        P = p * p - 2
        f = []
        for n in range(1, P + 1):
            k = max(-(-min(n, v) // t) for t, (v, ex) in g.items() if v)
            f.append(k)
        steps = [(n, f[n - 1]) for n in range(1, P + 1) if n == 1 or f[n - 1] != f[n - 2]]
        print('f_4(n) jumps (n, load):', steps, flush=True)
