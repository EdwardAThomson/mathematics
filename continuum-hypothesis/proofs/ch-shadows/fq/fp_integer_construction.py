"""The integer Roche-Newton–Warren-type construction reduced mod a prime p.

Points (i/j, k/j) mod p with 1 <= i, k, j <= M, gcd(i,j) = gcd(k,j) = 1, centres
(0,0),(1,0),(0,1),(1,1) (frame; general position in every field). Slopes
(k - y0 j)/(i - x0 j) are ratios of integers of size < 2M, so each pencil has
O(M^2) lines and there are ~ c M^3 points: N^{3/2} rich points while M^2 << p.
Checks that the reduction keeps the points distinct and prints the exact load.
Run: python3 fp_integer_construction.py
"""
import math
from flowload import load

def run(M, p):
    pts = set(); slots = []
    cs = [(0, 0), (1, 0), (0, 1), (1, 1)]
    raw = 0
    for j in range(1, M + 1):
        cop = [i for i in range(1, M + 1) if math.gcd(i, j) == 1]
        ij = pow(j, p - 2, p)
        for i in cop:
            for k in cop:
                raw += 1
                a, b = i * ij % p, k * ij % p
                if (a, b) in pts or (a, b) in cs:
                    continue
                pts.add((a, b))
                sl = []
                for c, (x0, y0) in enumerate(cs):
                    if a == x0:
                        sl.append((c, 'v'))
                    else:
                        sl.append((c, (b - y0) * pow(a - x0, p - 2, p) % p))
                slots.append(sl)
    n = len(slots)
    per = [len({s[c] for s in slots}) for c in range(4)]
    return raw, n, max(per), sum(per), load(slots)

print('M  p        raw  distinct  N=max lines  n/N^1.5  Hall(all)  load')
for M, p in [(10, 10007), (20, 10007), (30, 100003), (40, 100003), (60, 1000003)]:
    raw, n, N, T, L = run(M, p)
    print(f'{M:3d} {p:8d} {raw:7d} {n:7d} {N:6d}  {n / N ** 1.5:.3f}  {math.ceil(n / T):4d}  {L}', flush=True)
