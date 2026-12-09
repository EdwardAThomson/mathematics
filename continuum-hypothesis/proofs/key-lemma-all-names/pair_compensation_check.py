"""Toy check of Theorem C (additive names, pin and stage).

Blocks 0..B-1 with values range(V). A random full-support F_2 type
phi[j]: range(V) -> {0,1} (each phi[j] non-constant). Blocks are paired
(2m, 2m+1); a pair may take pattern (u, v) only if
phi[2m](u) ^ phi[2m+1](v) equals the default pair's value. We check:
  1. each block has full projection inside every pair set Z_m;
  2. the old sum XOR_j phi[j](c_j) is the same for every pattern of the
     product of the Z_m (so it is constant on Q_r);
  3. with at most one non-default pair per class, every block still takes
     every value (full projection of the staged tree).
"""
import itertools, random

def check(B=6, V=4, trials=200, seed=1):
    rng = random.Random(seed)
    for _ in range(trials):
        phi = []
        for j in range(B):
            while True:
                t = [rng.randrange(2) for _ in range(V)]
                if 0 < sum(t) < V:
                    break
            phi.append(t)
        g = [rng.randrange(V) for _ in range(B)]
        Z = []
        for m in range(B // 2):
            a, b = 2 * m, 2 * m + 1
            tgt = phi[a][g[a]] ^ phi[b][g[b]]
            Zm = [(u, v) for u in range(V) for v in range(V) if phi[a][u] ^ phi[b][v] == tgt]
            assert {u for u, _ in Zm} == set(range(V)), "block a not full"
            assert {v for _, v in Zm} == set(range(V)), "block b not full"
            assert (g[a], g[b]) in Zm
            Z.append(Zm)
        s0 = 0
        for j in range(B):
            s0 ^= phi[j][g[j]]
        for pat in itertools.product(*Z):
            c = [x for pr in pat for x in pr]
            s = 0
            for j in range(B):
                s ^= phi[j][c[j]]
            assert s == s0, "old sum not constant"
        # staged tree: classes = consecutive pairs of pairs, one departure each
        classes = [list(range(k, min(k + 2, B // 2))) for k in range(0, B // 2, 2)]
        seen = [set() for _ in range(B)]
        for choice in itertools.product(*[[None] + [(m, z) for m in cl for z in Z[m]] for cl in classes]):
            c = list(g)
            for ch in choice:
                if ch is not None:
                    m, (u, v) = ch
                    c[2 * m], c[2 * m + 1] = u, v
            for j in range(B):
                seen[j].add(c[j])
        assert all(sj == set(range(V)) for sj in seen), "staged tree not full"
    return True

if __name__ == "__main__":
    print("Theorem C toy check:", check())
