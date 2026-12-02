"""Exact split-prime checks for the neutral q=2 affine tail."""

from itertools import permutations
from math import isqrt


def run(p, expected):
    assert 132 % p and all(p % k for k in range(2,isqrt(p)+1))
    inv = lambda a: pow(a % p,-1,p)
    D = lambda x: (((((132*x-330)*x+300)*x-120)*x+20)*x-1) % p
    roots = [x for x in range(p) if not D(x)]
    assert len(roots) == 5 and all(x not in (0,1) and not D(1-x) for x in roots)
    totals = [1]*6
    count = 0
    for u,W,Z in permutations(roots,3):
        w,z = W*inv(u) % p,Z*inv(u) % p
        assert w and z and len({1,w,z}) == 3
        jx = lambda x: x*x*inv(2) % p
        jq = lambda x: x*x*(2*x-3)*inv(6) % p
        jb = lambda x: x*x*(3*x*x-4*(w+1)*x+6*w)*inv(12) % p
        jf = lambda x: x**3*(12*x*x-15*(w+1)*x+20*w)*inv(60) % p
        a,b = (w-z)*inv(w-1) % p,(z-1)*inv(w-1) % p
        b1,bw,bz = [jb(x) for x in (1,w,z)]
        f1,fw,fz = [jf(x) for x in (1,w,z)]
        head = (b1*fw-bw*f1) % p
        den = b*(bw*fz-fw*bz) % p
        nr = a*(bz*f1-fz*b1) % p
        nz = a*b*(bw*f1-fw*b1) % p
        assert head and den and nr and nz and b1*bw*bz % p
        R,T = nr*inv(den) % p,nz*inv(den) % p
        assert (T*bz-a*b1-b*R*bw) % p == 0
        assert (T*fz-a*f1-b*R*fw) % p == 0
        H = lambda J: (T*J(z)-a*J(1)-b*R*J(w)) % p
        gate = ((R*w-1)*H(jq)-R*w*(w-1)*H(jx)) % p
        assert gate
        rec = [head,den,nr,nz,gate,b1*bw*bz]
        totals = [a*b % p for a,b in zip(totals,rec)]
        count += 1
    assert count == 60 and tuple(totals) == expected
    print(f"EXACT {p}: {count} triples, head/pivot/ratios/gate/guards {totals}")


run(479,(453,208,208,453,257,48))
run(491,(44,93,93,44,405,260))
