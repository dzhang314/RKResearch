"""Exact fixed complementary cubic two-primitive guard."""

from itertools import permutations
from math import isqrt


def run(p, expected):
    assert 132 % p and all(p % k for k in range(2,isqrt(p)+1))
    D = lambda x: 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
    roots = [x for x in range(p) if D(x) % p == 0]
    assert len(roots) == 5 and all(x not in (0,1) for x in roots)

    def mul(f,g):
        out = [0]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g):
                out[i+j] = (out[i+j]+a*b) % p
        return out

    def J(f,t):
        return sum(a*pow(k+1,-1,p)*pow(t,k+1,p)
                   for k,a in enumerate(f)) % p

    gate,guard = 1,1
    count = 0
    for a,b in permutations(roots,2):
        P = [1]
        for c in roots:
            if c not in (a,b):
                P = mul(P,[-c,1])
        E = mul(P,[0,-a,1])      # XP(X-a)
        F = mul(E,[-b,1])        # fixed marker, monic scale
        ja,jb = J(F,a),J(F,b)
        v = (ja*J(E,b)-jb*J(E,a)) % p
        assert ja and jb and v
        gate = gate*v % p
        guard = guard*ja*jb % p
        count += 1
    assert count == 20 and (gate,guard) == expected
    print(f"EXACT {p}: {count} physical fixed orientations; gate/guards {(gate,guard)}")


run(479,(210,271))
run(1373,(650,1069))
