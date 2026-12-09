"""Write / check Hall certificates: a finite point set F such that, for the given centres,
|F| > k * #(lines through a centre that meet F).  Then every assignment of F to the centres
puts more than k points of F on some line through its own centre, so the load exceeds k.
The check uses only exact rational arithmetic and does not trust the flow code."""
import json, sys
from fractions import Fraction
from clouds import line_key_point

def check(path):
    d = json.load(open(path))
    C = [tuple(map(Fraction, c)) for c in d['centres']]
    F = [tuple(p) for p in d['points']]
    assert len(set(F)) == len(F)
    slots = set()
    for p in F:
        for i, c in enumerate(C):
            if (Fraction(p[0]), Fraction(p[1])) == c: continue
            slots.add((i, line_key_point(c, p)))
    k = (len(F) - 1) // len(slots)          # largest k with |F| > k*|slots|
    print(f"{path}: |F|={len(F)}  lines={len(slots)}  => every assignment has load >= {k+1}")

if __name__ == '__main__':
    if sys.argv[1] == 'make':
        from shadows_flow import witness
        from clouds import parse_centres
        N, k, spec, out = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
        C = parse_centres(spec, N)
        X, _ = witness(N, C, k)
        json.dump({'N': N, 'centres': [[str(c[1][0]), str(c[1][1])] for c in C],
                   'points': sorted(X)}, open(out, 'w'))
    else:
        for p in sys.argv[2:]: check(p)
