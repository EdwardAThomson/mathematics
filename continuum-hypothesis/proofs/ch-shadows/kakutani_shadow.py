"""Finite shadow of Erdos-Kakutani (1943): CH <=> R\\{0} is a union of countably many
Q-linearly independent sets.

Finite stand-ins for "a Q-vector space and its independent sets":
  (a) F_2^n \\ {0}: the covering number by independent sets is ceil((2^n-1)/n) (Edmonds'
      matroid covering theorem: max over flats ceil(|F|/rank F), and the whole space is the
      densest flat).  Checked here by a greedy partition for small n.
  (b) the integers 2..N under multiplication: a set is independent iff the exponent vectors
      are Q-linearly independent (equivalently the logs are Q-independent).  Edmonds gives
      cover(N) = max over flats F of ceil(|F|/rank F).  Lower bound: the y-smooth flats,
      Psi(N,y)-1 numbers of rank pi(y).  Upper bound: a greedy partition.
"""
import sys
from fractions import Fraction

def primes_upto(b):
    s = bytearray([1]) * (b + 1); s[0:2] = b'\x00\x00'
    for i in range(2, int(b ** .5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(b + 1) if s[i]]

def factor_vec(n, primes):
    v = {}
    for p in primes:
        if p * p > n: break
        while n % p == 0:
            v[p] = v.get(p, 0) + 1; n //= p
    if n > 1: v[n] = v.get(n, 0) + 1
    return v

class Basis:
    """Incremental Q-row-echelon basis of sparse vectors (dict prime -> Fraction)."""
    def __init__(self): self.rows = {}          # pivot -> row (pivot coefficient 1)
    def reduce(self, v):
        v = {k: Fraction(x) for k, x in v.items()}
        changed = True
        while True:
            piv = [k for k in v if k in self.rows]
            if not piv: return v
            k = piv[0]; c = v[k]
            for kk, x in self.rows[k].items():
                v[kk] = v.get(kk, 0) - c * x
                if v[kk] == 0: del v[kk]
    def try_add(self, v):
        r = self.reduce(v)
        if not r: return False
        k = max(r); c = r[k]
        r = {kk: x / c for kk, x in r.items()}
        # keep fully reduced: eliminate k from existing rows
        for pk, row in self.rows.items():
            if k in row:
                cc = row[k]
                for kk, x in r.items():
                    row[kk] = row.get(kk, 0) - cc * x
                    if row[kk] == 0: del row[kk]
        self.rows[k] = r
        return True

def greedy_cover(vectors):
    pieces = []
    for v in vectors:
        for b in pieces:
            if b.try_add(v): break
        else:
            b = Basis(); b.try_add(v); pieces.append(b)
    return len(pieces)

def integers(N):
    pr = primes_upto(N)
    nums = list(range(2, N + 1))
    vec = {n: factor_vec(n, pr) for n in nums}
    # smooth-flat lower bound
    lpf = {n: max(vec[n]) for n in nums}
    best = (0, None)
    cnt = 0; idx = 0; srt = sorted(nums, key=lambda n: lpf[n])
    for j, p in enumerate(pr, 1):
        while idx < len(srt) and lpf[srt[idx]] <= p:
            cnt += 1; idx += 1
        val = -(-cnt // j)
        if val > best[0]: best = (val, p)
    # greedy upper bound: largest prime factor first, then size (heuristic order)
    order = sorted(nums, key=lambda n: (-lpf[n], n))
    ub = greedy_cover([vec[n] for n in order])
    return best, ub

def f2(n):
    vecs = []
    for x in range(1, 2 ** n):
        vecs.append({i: 1 for i in range(n) if x >> i & 1})
    # independence over F_2, not Q: do it with ints mod 2 using bitmasks
    pieces = []
    for x in range(1, 2 ** n):
        for b in pieces:
            y = x
            for piv in sorted(b, reverse=True):
                if y >> piv & 1: y ^= b[piv]
            if y:
                b[y.bit_length() - 1] = y; break
        else:
            pieces.append({x.bit_length() - 1: x})
    return len(pieces), -(-(2 ** n - 1) // n)

if __name__ == '__main__':
    print("F_2^n: greedy pieces vs Edmonds bound ceil((2^n-1)/n)")
    for n in range(2, 13):
        print(f"  n={n:2d}", *f2(n))
    print("integers 2..N: smooth-flat lower bound (value, best y), greedy upper bound, N/pi(N)")
    for N in [int(a) for a in sys.argv[1:]] or [50, 100, 200, 500, 1000, 2000]:
        (lb, y), ub = integers(N)
        print(f"  N={N:5d}  lower={lb:4d} (y={y})  greedy={ub:4d}  N/pi(N)={N/len(primes_upto(N)):.1f}", flush=True)
