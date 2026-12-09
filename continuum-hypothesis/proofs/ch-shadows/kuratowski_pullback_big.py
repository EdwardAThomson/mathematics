import sys; sys.path.insert(0,'.')
from fractions import Fraction as Fr
from kuratowski_pullback import config
from projective_clouds import load
for m,P,ts in [(4,[(1,0),(0,1),(-3,2),(5,-7)],[8,10,12]),(5,[(2,0),(0,3),(-5,1),(1,-4),(7,11)],[6,8])]:
    for t in ts:
        F=config([(Fr(a),Fr(b)) for a,b in P],t); k,L=load(F,[(Fr(a),Fr(b),Fr(1)) for a,b in P])
        print(f"m={m} t={t}  |F|={len(F):6d}  slots={L:6d}  load={k}  (bound t/m={t/m:.2f})",flush=True)
