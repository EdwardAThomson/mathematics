"""Exact cloud load of a finite configuration by integer max-flow (Lemma 1 of
FINITE-SHADOWS-OF-CH.md): load = least k such that every point can be sent to
one of its slots with every slot used at most k times.

Input: slots[p] = list of slot ids of point p (one per centre). Slot ids are
any hashable values. Returns the exact load."""
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow


def _build(slots):
    ids = {}
    for sl in slots:
        for s in sl:
            if s not in ids:
                ids[s] = len(ids)
    return ids


def load(slots):
    P = len(slots)
    if P == 0:
        return 0
    ids = _build(slots)
    S, T = 0, 1 + P + len(ids)
    base_r, base_c = [], []
    for p, sl in enumerate(slots):
        base_r.append(S); base_c.append(1 + p)
        for s in set(sl):
            base_r.append(1 + p); base_c.append(1 + P + ids[s])
    nb = len(base_r)
    tail_r = [1 + P + i for i in range(len(ids))]
    tail_c = [T] * len(ids)
    rows = np.array(base_r + tail_r); cols = np.array(base_c + tail_c)

    def feasible(k):
        caps = np.array([1] * nb + [k] * len(ids), dtype=np.int32)
        G = csr_matrix((caps, (rows, cols)), shape=(T + 1, T + 1))
        return maximum_flow(G, S, T).flow_value == P

    lo, hi = 1, P
    # quick upper bound: doubling
    k = 1
    while not feasible(k):
        lo = k + 1
        k *= 2
    hi = k
    while lo < hi:
        mid = (lo + hi) // 2
        if feasible(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo
