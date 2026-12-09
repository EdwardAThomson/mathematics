import sys
from shadows_flow import kmin
from clouds import parse_centres
spec = sys.argv[1]; Ns = eval(sys.argv[2])
for N in Ns:
    print(N, kmin(N, parse_centres(spec, N)), flush=True)
