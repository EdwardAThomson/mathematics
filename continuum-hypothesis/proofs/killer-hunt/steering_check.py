"""Finite check of the steering tree (KILLER-HUNT.md, Theorems J, 1, 2).

Blocks X_j = {0,1,2}, depth D = 12, nodes at level k = integers in base 3
(first block most significant).  Default d(c) = c followed by 0s.
Steps k_0 < k_1 < ...; in step t the target level is k = k_t + 2 and the
protected points are those with l(n) in (k, k_{t+1}].

For each name we
  1. pigeonhole the candidate points by their default-future type
     t(c) = f_n(c 0...0) on H_k, keep the largest class B,
  2. steer: every node w at level k_t gets an extension e at level k with
     t(e) = i (case (a)); if some w cannot, we record a case-(b) node,
  3. build q = branches that leave the canonical path E_t in at most one
     step per class (classes = pairs of steps),
  4. check (i) every branch of q is correct on every protected point of
     every step it does not leave, (ii) full projection: above every node
     of q, every value at every block of a later class occurs in q.
Run: python3 steering_check.py   (needs numpy; ~1 minute)
"""
import itertools, random
import numpy as np

B3 = 3
D = 12
STEPS = [0, 3, 6, 9, 12]
CLASSES = [(0, 1), (2, 3)]                   # step indices
STEER = 2                                     # target level k = k_t + STEER
PTS_PER_LEVEL = 30
rng = random.Random(1)
nprng = np.random.default_rng(1)


def digits(x, k):
    out = []
    for _ in range(k):
        out.append(x % B3)
        x //= B3
    return out[::-1]


DIG = {l: np.array([[(x // B3 ** (l - 1 - j)) % B3 for j in range(l)]
                   for x in range(B3 ** l)], dtype=np.int64) for l in range(1, D + 1)}


def extend_default(c, k, l):
    return c * B3 ** (l - k)


# ---------- names: f[n] is an array over H_{l(n)} ----------

def name_parity_of_ands(seed):
    """Q_k = sum_j beta(z_j) phi_j(z|j), phi_j history-random; bit name."""
    r = np.random.default_rng(seed)
    beta = np.array([0, 0, 1])                  # value 0 null, 1 = (1,0), 2 = (0,1)
    Q = {0: np.zeros(1, dtype=np.int8)}
    for k in range(1, D + 1):
        phi = r.integers(0, 2, size=B3 ** (k - 1)).astype(np.int8)
        prev = Q[k - 1]
        cur = np.zeros(B3 ** k, dtype=np.int8)
        for v in range(B3):
            cur[v::B3] = (prev + beta[v] * phi) % 2
        Q[k] = cur
    pts = []
    for l in range(2, D + 1):
        for _ in range(PTS_PER_LEVEL):
            pts.append((l, Q[l] ^ (rng.random() < 0.5)))   # point-dependent flip o_n
    return pts


def name_history_random(seed):
    """Each point reads an independent random function of its history."""
    r = np.random.default_rng(seed)
    return [(l, r.integers(0, 2, size=B3 ** l).astype(np.int8))
            for l in range(2, D + 1) for _ in range(PTS_PER_LEVEL)]


def name_chain(seed):
    """Chain name with point-dependent random alpha/beta tables (not a bit name)."""
    r = np.random.default_rng(seed)
    pts = []
    for l in range(2, D + 1):
        for _ in range(PTS_PER_LEVEL):
            a = r.integers(0, 2, size=(D, B3)); b = r.integers(0, 2, size=(D, B3))
            Z = DIG[l]
            tot = np.zeros(B3 ** l, dtype=np.int64)
            for j in range(l - 1):
                tot += a[j][Z[:, j]] * b[j + 1][Z[:, j + 1]]
            pts.append((l, (tot % 2).astype(np.int8)))
    return pts


def name_last_block_xor_parity(seed):
    """f_n = parity of a point-dependent subset of blocks, xor [last block = 1]."""
    r = np.random.default_rng(seed)
    pts = []
    for l in range(2, D + 1):
        for _ in range(PTS_PER_LEVEL):
            S = r.integers(0, 2, size=l)
            Z = DIG[l]
            tot = (Z % 2) @ S + (Z[:, -1] == 1)
            pts.append((l, (tot % 2).astype(np.int8)))
    return pts


# ---------- steering ----------

def steer(pts, i):
    plan = []          # per step: (E: array H_{k_t} -> H_{k_{t+1}}, protected list)
    case_b = []
    for t in range(len(STEPS) - 1):
        kt, kn = STEPS[t], STEPS[t + 1]
        k = kt + STEER
        cand = [idx for idx, (l, _) in enumerate(pts) if k < l <= kn]
        types = {}
        for idx in cand:
            l, vals = pts[idx]
            ty = tuple(vals[extend_default(np.arange(B3 ** k), k, l)])
            types.setdefault(ty, []).append(idx)
        ty, cls = max(types.items(), key=lambda kv: len(kv[1]))
        ty = np.array(ty)
        E = np.zeros(B3 ** kt, dtype=np.int64)
        for w in range(B3 ** kt):
            ext = [w * B3 ** (k - kt) + s for s in range(B3 ** (k - kt))]
            good = [e for e in ext if ty[e] == i]
            if not good:
                case_b.append((t, w))
                good = ext            # unprotected; recorded
            E[w] = extend_default(good[0], k, kn)
        prot = [idx for idx in cls if not case_b or all(tb != t for tb, _ in case_b)]
        plan.append((E, prot))
    return plan, case_b


def check(pts, i, plan):
    step_of_class = {s: c for c, ss in enumerate(CLASSES) for s in ss}
    n_br = 0
    bad = 0
    in_q = np.zeros(B3 ** D, dtype=bool)
    for y in range(B3 ** D):
        z = y
        ex = [0] * len(CLASSES)
        ok = True
        for t in range(len(STEPS) - 1):
            kt, kn = STEPS[t], STEPS[t + 1]
            yt, yn = y // B3 ** (D - kt), y // B3 ** (D - kn)
            if plan[t][0][yt] != yn:
                ex[step_of_class[t]] += 1
        if max(ex) > 1:
            continue
        in_q[y] = True
        n_br += 1
        for t in range(len(STEPS) - 1):
            kt, kn = STEPS[t], STEPS[t + 1]
            yt, yn = y // B3 ** (D - kt), y // B3 ** (D - kn)
            if plan[t][0][yt] != yn:
                continue
            for idx in plan[t][1]:
                l, vals = pts[idx]
                if vals[y // B3 ** (D - l)] != i:
                    bad += 1
    # full projection: above each node u of q at level m, every value at every
    # block j of a later class occurs among branches of q through u
    proj_fail = 0
    qs = np.nonzero(in_q)[0]
    for m in range(D):
        cls_m = step_of_class[max(t for t in range(len(STEPS) - 1) if STEPS[t] <= m)]
        later = [j for j in range(D) if
                 step_of_class[max(t for t in range(len(STEPS) - 1) if STEPS[t] <= j)] > cls_m]
        prefixes = qs // B3 ** (D - m)
        for u in np.unique(prefixes):
            sub = qs[prefixes == u]
            for j in later:
                vals = set((sub // B3 ** (D - 1 - j)) % B3)
                if len(vals) < B3:
                    proj_fail += 1
    return n_br, bad, proj_fail


if __name__ == "__main__":
    names = [("parity of ANDs, history-random phi (bit name + o_n)", name_parity_of_ands),
             ("history-random name (PR #85/#92)", name_history_random),
             ("chain, point-dependent tables", name_chain),
             ("parity of point subset xor last block", name_last_block_xor_parity)]
    for label, mk in names:
        for seed in range(2):
            pts = mk(seed)
            for i in (0, 1):
                plan, cb = steer(pts, i)
                n_br, bad, pf = check(pts, i, plan)
                prot = sum(len(p) for _, p in plan)
                nodes = sum(B3 ** STEPS[t] for t in range(len(STEPS) - 1))
                print(f"{label:52s} seed={seed} i={i}: unsteerable nodes={len(cb)}/{nodes} "
                      f"protected pts={prot:4d} branches of q={n_br:6d} "
                      f"errors on protected={bad} projection failures={pf}")
