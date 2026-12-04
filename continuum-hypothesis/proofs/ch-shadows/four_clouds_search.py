"""Four clouds: candidate dense configurations for each projective type of 4 centres.
For each family we feed all candidate points to the exact max-flow load (which itself finds
the densest sub-configuration, by Lemma 1)."""
import sys, itertools
from fractions import Fraction as Fr
from projective_clouds import load, INF_X, INF_Y, ORIGIN

def smooth(X, primes):
    out = {1}
    for p in primes:
        new = set()
        for s in out:
            v = s
            while v <= X:
                new.add(v); v *= p
        out = new
    return sorted(out)

TYPES = {
  'collinear (4 directions)':       [INF_X, INF_Y, (1, 1, 0), (1, -1, 0)],
  'three collinear (3 dirs + O)':   [INF_X, INF_Y, (1, 1, 0), ORIGIN],
  'general position (inf_x,inf_y,O,(1,1))': [INF_X, INF_Y, ORIGIN, (1, 1, 1)],
}

def report(name, F, C):
    k, L = load(F, C)
    print(f"    {name:38s} |F|={len(F):6d} slots={L:6d} load={k}", flush=True)

if __name__ == '__main__':
    print("Family G: lattice grid [1..n]^2")
    for n in (10, 20, 40):
        F = [(x, y) for x in range(1, n+1) for y in range(1, n+1)]
        for t, C in TYPES.items(): report(f"{t}, n={n}", F, C)
    print("Family S: x, y, x-y all p-smooth (<= X); ratios are then smooth too")
    for primes, X in [((2,3,5), 2000), ((2,3,5,7), 5000), ((2,3,5,7,11), 20000), ((2,3,5,7,11,13), 50000)]:
        S = smooth(X, primes); Ss = set(S)
        F = [(x, y) for x in S for y in S if x > y and (x - y) in Ss]
        report(f"three collinear, P={primes[-1]}, X={X}", F, TYPES['three collinear (3 dirs + O)'])
    print("Family T: x, x-1, y, y-1 all p-smooth (Stormer pairs), for general position")
    for primes, X in [((2,3,5,7), 10**5), ((2,3,5,7,11,13), 10**6), ((2,3,5,7,11,13,17,19), 10**7)]:
        S = smooth(X, primes); Ss = set(S)
        Xs = [x for x in S if x > 1 and (x - 1) in Ss]
        F = [(x, y) for x in Xs for y in Xs if x != y]
        report(f"general, P={primes[-1]}, |X|={len(Xs)}", F, TYPES['general position (inf_x,inf_y,O,(1,1))'])
