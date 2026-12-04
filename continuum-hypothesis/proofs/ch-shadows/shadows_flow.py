"""Exact k_min for the finite shadows by max-flow (no integer programming needed).

Why flow is exact: giving grid point p to centre i "uses one unit" of the capacity-k slot
(i, line of pencil i through p).  That is a bipartite assignment, points -> slots, so by
Hall / max-flow integrality

    k_min = ceil( max over sets T of slots of  #{p : every slot of p lies in T} / |T| ),

i.e. the only obstruction is a counting (density) one.  We binary-search k with an integer
max-flow (scipy.sparse.csgraph.maximum_flow) and also report the densest witness found by the
min cut at k_min - 1.
"""
import argparse, sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow
from clouds import build_lines, parse_centres

def network(N, centres):
    pts, lines, banned = build_lines(N, centres)
    P = len(pts)
    slots = []                       # (centre, line index) -> node
    slot_of = {}                     # (p, i) -> slot node
    for i, Ls in enumerate(lines):
        for L in Ls:
            sid = len(slots); slots.append((i, len(L)))
            for p in L:
                slot_of[(p, i)] = sid
    return pts, slots, slot_of

def max_flow_value(P, slots, slot_of, k):
    S, T = 0, 1 + P + len(slots)
    rows, cols, caps = [], [], []
    for p in range(P):
        rows.append(S); cols.append(1 + p); caps.append(1)
    for (p, i), sid in slot_of.items():
        rows.append(1 + p); cols.append(1 + P + sid); caps.append(1)
    for sid, (i, ln) in enumerate(slots):
        rows.append(1 + P + sid); cols.append(T); caps.append(min(k, ln))
    n = T + 1
    G = csr_matrix((np.array(caps, dtype=np.int32), (rows, cols)), shape=(n, n))
    return maximum_flow(G, S, T).flow_value

def kmin(N, centres):
    pts, slots, slot_of = network(N, centres)
    P = len(pts); lo, hi = 1, N
    while lo < hi:
        mid = (lo + hi) // 2
        if max_flow_value(P, slots, slot_of, mid) == P: hi = mid
        else: lo = mid + 1
    return lo

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--centres', required=True)
    ap.add_argument('--N', type=int, nargs='+', required=True)
    a = ap.parse_args()
    for N in a.N:
        print(f"N={N:4d}  k_min={kmin(N, parse_centres(a.centres, N))}", flush=True)

def witness(N, centres, k):
    """If k < k_min, return a Hall violator: points X and slots T with every slot of every
    point of X in T and |X| > k|T|.  Read off the residual graph of a maximum flow."""
    from collections import deque
    pts, slots, slot_of = network(N, centres)
    P = len(pts); S, T = 0, 1 + P + len(slots)
    rows, cols, caps = [], [], []
    for p in range(P):
        rows.append(S); cols.append(1 + p); caps.append(1)
    for (p, i), sid in slot_of.items():
        rows.append(1 + p); cols.append(1 + P + sid); caps.append(1)
    for sid, (i, ln) in enumerate(slots):
        rows.append(1 + P + sid); cols.append(T); caps.append(min(k, ln))
    n = T + 1
    G = csr_matrix((np.array(caps, dtype=np.int32), (rows, cols)), shape=(n, n))
    F = maximum_flow(G, S, T).flow
    R = (G - F).tocsr()               # residual capacities (antisymmetric part included)
    R = R + (F.T.tocsr() * 0)         # keep shape
    resid = (G - F).tolil()
    seen = {S}; dq = deque([S])
    Rcsr = (G - F).tocsr()
    FT = F.T.tocsr()
    while dq:
        u = dq.popleft()
        a, b = Rcsr.indptr[u], Rcsr.indptr[u + 1]
        for v, c in zip(Rcsr.indices[a:b], Rcsr.data[a:b]):
            if c > 0 and v not in seen: seen.add(v); dq.append(v)
    X = [pts[u - 1] for u in seen if 1 <= u <= P]
    Ts = [u - 1 - P for u in seen if 1 + P <= u < T]
    return X, [slots[s] for s in Ts]
