"""Cloud loads for arbitrary finite point sets and projective centres.

Centres are homogeneous triples (X, Y, Z); Z = 0 is a point at infinity (a direction).
The load k_m(F) is projectively invariant, since a collineation maps lines through c to lines
through its image.  So every non-collinear triple of centres gives the same function f_3,
and four centres come in three types: general position, exactly three collinear, all collinear.
k_m(F) is computed exactly by max-flow (Lemma 1 of FINITE-SHADOWS-OF-CH.md).
"""
from fractions import Fraction as Fr
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

def norm(l):
    for t in l:
        if t != 0:
            return tuple(Fr(s) / t for s in l)
    return None

def slots_of(F, centres):
    slot = {}; edges = []
    for pi, p in enumerate(F):
        ph = (Fr(p[0]), Fr(p[1]), Fr(1))
        for ci, c in enumerate(centres):
            l = norm(cross(c, ph))
            if l is None: continue                 # p is the centre itself
            sid = slot.setdefault((ci, l), len(slot))
            edges.append((pi, sid))
    return slot, edges

def load(F, centres):
    slot, edges = slots_of(F, centres)
    P = len(F); S, T = 0, 1 + P + len(slot)
    r = [S]*P + [1+e[0] for e in edges] + [1+P+s for s in range(len(slot))]
    c = [1+i for i in range(P)] + [1+P+e[1] for e in edges] + [T]*len(slot)
    def flow(k):
        cap = [1]*P + [1]*len(edges) + [k]*len(slot)
        G = csr_matrix((np.array(cap, dtype=np.int32), (r, c)), shape=(T+1, T+1))
        return maximum_flow(G, S, T).flow_value
    lo, hi = 1, P
    while lo < hi:
        mid = (lo + hi) // 2
        if flow(mid) == P: hi = mid
        else: lo = mid + 1
    return lo, len(slot)

INF_X, INF_Y, ORIGIN = (1, 0, 0), (0, 1, 0), (0, 0, 1)
