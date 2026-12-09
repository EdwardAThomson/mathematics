"""Clouds in the finite affine plane AG(2,p): the homogeneous finite model.

Every line has exactly p points and every centre has p+1 lines through it, so there is no
arithmetic accident of the kind the integer grid has.  k_min is computed exactly by
max-flow (same Hall argument as shadows_flow.py)."""
import sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

def kmin_ag(p, centres):
    P = p * p
    slot = {}
    edges = []
    for ci, (a, b) in enumerate(centres):
        for x in range(p):
            for y in range(p):
                if (x, y) == (a, b): continue
                dx, dy = (x - a) % p, (y - b) % p
                key = ('v',) if dx == 0 else (dy * pow(dx, -1, p) % p,)
                sid = slot.setdefault((ci, key), len(slot))
                edges.append((x * p + y, sid))
    def flow(k):
        S, T = 0, 1 + P + len(slot)
        r = [S] * P + [1 + e[0] for e in edges] + [1 + P + s for s in range(len(slot))]
        c = [1 + i for i in range(P)] + [1 + P + e[1] for e in edges] + [T] * len(slot)
        cap = [1] * P + [1] * len(edges) + [k] * len(slot)
        G = csr_matrix((np.array(cap, dtype=np.int32), (r, c)), shape=(T + 1, T + 1))
        return maximum_flow(G, S, T).flow_value
    lo, hi = 1, p
    while lo < hi:
        mid = (lo + hi) // 2
        if flow(mid) == P: hi = mid
        else: lo = mid + 1
    return lo

if __name__ == '__main__':
    print(" p  | k for m = 2,3,4,5 non-collinear-ish centres | ceil(p^2/(m(p+1)))")
    for p in [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]:
        C = [(0, 0), (1, 0), (0, 1), (2, 3), (3, 5)]
        ks = [kmin_ag(p, C[:m]) for m in (2, 3, 4, 5)]
        cb = [-(-p * p // (m * (p + 1))) for m in (2, 3, 4, 5)]
        print(f"{p:3d} | {ks} | {cb}", flush=True)
