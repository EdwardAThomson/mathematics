"""Finite shadows of the Sierpinski / Davies / Komjath-Schmerl decompositions.

Infinite theorems (see FINITE-SHADOWS-OF-CH.md):
  * Sierpinski (1919): CH  <=>  R^2 = A u B, A countable on vertical lines, B on horizontal.
  * Davies (1963): 2^aleph0 <= aleph_n  <=>  R^2 is a union of n+2 sets, the i-th finite on
    every line of direction d_i (any n+2 distinct directions).
  * Komjath (2001) / Schmerl (2003): 2^aleph0 <= aleph_n  <=>  R^2 is a union of n+2 clouds
    (a cloud around a is a set meeting every line through a in a finite set).

Finite shadow: the grid G = [0,N)^2, m "centres" (points, or directions = centres at
infinity), and a bound k. Question: can every grid point be given to one centre so that
for each centre c and each line L through c, at most k of the points of L are given to c?
k_min(N) is the least such k.  We find it exactly by integer programming (scipy/HiGHS);
the LP relaxation is the 'counting' (fractional) lower bound.
"""
import argparse, math, sys
from collections import defaultdict
from fractions import Fraction

def line_key_point(c, p):
    """Key of the line through centre c (rational point) and grid point p (p != c)."""
    dx, dy = p[0] - c[0], p[1] - c[1]
    # direction as reduced rational slope; lines through c are determined by direction
    if dx == 0:
        return ('v',)
    s = Fraction(dy) / Fraction(dx)
    return ('s', s)

def line_key_dir(d, p):
    """Key of the line of direction d=(a,b) through p: the invariant b*x - a*y."""
    a, b = d
    return b * p[0] - a * p[1]

def build_lines(N, centres):
    """centres: list of ('pt',(x,y)) or ('dir',(a,b)). Returns per-centre list of lines
    (each a list of point indices) and the set of points each centre may not take."""
    pts = [(x, y) for x in range(N) for y in range(N)]
    lines, banned = [], []
    for kind, c in centres:
        groups = defaultdict(list); ban = set()
        for idx, p in enumerate(pts):
            if kind == 'pt':
                if Fraction(p[0]) == c[0] and Fraction(p[1]) == c[1]:
                    ban.add(idx); continue   # the centre lies on every line through itself
                groups[line_key_point(c, p)].append(idx)
            else:
                groups[line_key_dir(c, p)].append(idx)
        lines.append(list(groups.values())); banned.append(ban)
    return pts, lines, banned

def solve(N, centres, relax=False, time_limit=600):
    """Minimise k by MILP (HiGHS via scipy). Returns (k, status); with relax=True the LP value."""
    import numpy as np
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    pts, lines, banned = build_lines(N, centres)
    m, P = len(centres), len(pts)
    nv = P * m + 1                      # x_{p,i} then k
    K = P * m
    rows = []
    for i in range(m):
        for L in lines[i]:
            if len(L) > 1:
                rows.append([p * m + i for p in L])
    A = lil_matrix((P + len(rows), nv))
    for p in range(P):
        for i in range(m):
            A[p, p * m + i] = 1
    for r, idxs in enumerate(rows):
        for j in idxs:
            A[P + r, j] = 1
        A[P + r, K] = -1
    lb = np.r_[np.ones(P), -np.inf * np.ones(len(rows))]
    ub = np.r_[np.ones(P), np.zeros(len(rows))]
    lo = np.zeros(nv); hi = np.ones(nv); hi[K] = N; lo[K] = 1
    for i in range(m):
        for p in banned[i]:
            hi[p * m + i] = 0
    c = np.zeros(nv); c[K] = 1
    integ = np.zeros(nv) if relax else np.ones(nv)
    res = milp(c, constraints=LinearConstraint(A.tocsr(), lb, ub), bounds=Bounds(lo, hi),
               integrality=integ, options={'time_limit': time_limit})
    if res.x is None:
        return None, res.message
    return (res.fun if relax else int(round(res.fun))), res.message

def kmin(N, centres):
    return solve(N, centres)

def parse_centres(spec, N):
    """spec examples:  'dir:1,0;dir:0,1'   'pt:-1,-1;pt:N,-1;pt:-1,N'  (N is substituted)."""
    out = []
    for item in spec.split(';'):
        kind, xy = item.split(':')
        a, b = [Fraction(eval(t.replace('N', str(N)))) for t in xy.split(',')]
        out.append((kind, (a, b) if kind == 'pt' else (int(a), int(b))))
    return out

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--centres', required=True)
    ap.add_argument('--N', type=int, nargs='+', required=True)
    a = ap.parse_args()
    for N in a.N:
        C = parse_centres(a.centres, N)
        lp, _ = solve(N, C, relax=True)
        k, msg = solve(N, C)
        print(f"N={N:3d}  LP={lp:7.3f}  k_min={k}  ({msg[:40]})", flush=True)
