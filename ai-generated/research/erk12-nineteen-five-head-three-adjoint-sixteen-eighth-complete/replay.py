"""Exact 60 fixed-triple ratio checks for the newest-head-at-fourteen exit."""

from itertools import permutations
from math import isqrt


def run(p, expected):
    assert 132 % p and all(p % k for k in range(2,isqrt(p)+1))
    D = lambda x: (((((132*x-330)*x+300)*x-120)*x+20)*x-1) % p
    roots = [x for x in range(p) if not D(x)]
    assert len(roots) == 5 and all(x not in (0,1) and not D(1-x) for x in roots)
    i12,i60,i1440 = (pow(n,-1,p) for n in (12,60,1440))
    gate_prod = guard_prod = 1
    count = 0
    for u,W,Z in permutations(roots,3):
        w,z = W*pow(u,-1,p) % p,Z*pow(u,-1,p) % p
        assert w and z and len({1,w,z}) == 3
        JB = lambda v: v*v*(3*v*v-4*(w+1)*v+6*w)*i12 % p
        JF = lambda v: v**3*(12*v*v-15*(w+1)*v+20*w)*i60 % p
        b1,bw,bz = [JB(x) for x in (1,w,z)]
        f1,fw,fz = [JF(x) for x in (1,w,z)]
        guard = b1*bw*bz % p
        gate = ((w-1)*fz*b1*bw-bz*(b1*fw*(z-1)-bw*f1*(z-w))) % p
        factor = (-w**3*z*z*(z-w)*(w-1)*(z-1)
                  *(w*w*z+w*w-4*w*z+w+z)*i1440) % p
        assert guard and gate and gate == factor
        gate_prod = gate_prod*gate % p
        guard_prod = guard_prod*guard % p
        count += 1
    assert count == 60 and (gate_prod,guard_prod) == expected
    print(f"EXACT {p}: {count} fixed triples, cleared ratio product {gate_prod}, "
          f"primitive guards {guard_prod}")


run(1373,(164,1333))
run(1489,(536,289))
