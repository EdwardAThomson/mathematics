# ch-shadows: finite versions of combinatorial CH equivalents

The write-up is `../FINITE-SHADOWS-OF-CH.md`. Requires `scipy` (HiGHS, max-flow). Python 3.10 or later.

| file | what it does |
|---|---|
| `clouds.py` | builds the point/line structure for grid [0,N)² with centres (`pt:x,y`) or directions (`dir:a,b`); exact k_min by MILP plus the LP value |
| `shadows_flow.py` | the same k_min, exactly, by integer max-flow (Hall), which is much faster; `witness()` extracts a Hall violator |
| `affine_plane.py` | clouds in AG(2,p): always equal to the counting bound |
| `sweep.py` | `python3 sweep.py '<centres>' 'range(5,251)'`; the outputs are in `data/` |
| `certificate.py` | `make` writes a Hall certificate; `check certs/*.json` re-verifies one in exact arithmetic |
| `kakutani_shadow.py` | Erdős–Kakutani shadow: independent-set covers of F₂ⁿ and of the integers under multiplication |

Example: `python3 shadows_flow.py --centres 'pt:-1,-1;pt:N,-1;pt:-1,N' --N 41 359`
| `projective_clouds.py` | load for any finite point set with projective centres (homogeneous triples, so centres at infinity are allowed) |
| `kuratowski_pullback.py` | Theorem 5: Φ(X^m) configurations with load ≥ t/m for any m centres (`kuratowski_pullback_big.py` runs the larger sizes) |
| `four_clouds_search.py` | four clouds, three projective types: lattice, smooth-number and Størmer families |
| `four_cloud_upper_check.py` | checks the pairing and the relation used in Theorem 6 |

Finite fields (`../FINITE-SHADOWS-OVER-FINITE-FIELDS.md`), in `fq/`. Run them from `fq/`; they need `scipy`.

| file | what it does |
|---|---|
| `fq/gf.py`, `fq/flowload.py` | GF(p^k) tables and an exact max-flow load for any slot lists |
| `fq/fq_planes.py` | exact loads of whole planes AG(2,q), q ≤ 32, m ≤ 6, and of subfield subplanes (`data/fq_planes.txt`) |
| `fq/fp_rich_milp.py` | exact maxima of 3- and 4-rich points over F_p by MILP (`data/fp_rich_milp.txt`, p = 5, 7) |
| `fq/fp_integer_construction.py` | the integer N^{3/2} construction reduced mod p, with exact loads |
| `fq/fqt_construction.py` | the polynomial N^{3/2} construction over F_p(t), with exact loads |
