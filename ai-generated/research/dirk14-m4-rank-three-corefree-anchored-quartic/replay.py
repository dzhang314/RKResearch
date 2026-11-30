"""A fixed degree-four Jacobi contact census; standard library only."""
from itertools import combinations
from math import prod

D = (1, -27, 225, -825, 1485, -1287, 429)
G = (0,) + D

def eval_mod(coeffs, x, p):
    a = 0
    for z in reversed(coeffs):
        a = (a*x+z) % p
    return a

def root_poly(roots, p):
    f = [1]
    for a in roots:
        z = [0] * (len(f)+1)
        for j, q in enumerate(f):
            z[j] = (z[j]-a*q) % p
            z[j+1] = (z[j+1]+q) % p
        f = z
    return f

def J(f, a, xpow, p):
    return sum(q*pow(a,j+xpow+1,p)*pow(j+xpow+1,-1,p)
               for j,q in enumerate(f)) % p

def main():
    for p, expected in ((1237,582),(1361,798)):
        assert all(p % j for j in range(2, int(p**0.5)+1))
        assert D[-1] % p
        dr = tuple(t for t in range(p) if eval_mod(D,t,p)==0)
        assert len(dr)==6 and 0 not in dr and 1 not in dr
        assert len(set(dr))==6
        assert tuple(D[-1]*z%p for z in root_poly(dr,p))==tuple(z%p for z in D)
        gr = (0,) + dr
        assert tuple(G[-1]*z%p for z in root_poly(gr,p))==tuple(z%p for z in G)
        probes = []
        for labels in combinations(gr,4):
            P = root_poly(labels,p)
            for a in dr:
                if a in labels:
                    continue
                u,v,w = (J(P,a,k,p) for k in range(3))
                cross = (u*w-v*v) % p
                assert cross, (p,labels,a)
                probes.append(cross)
        assert len(probes)==90 and prod(probes)%p == expected
        print(f"split {p}: all 90 quartic/clean-contact determinants nonzero; product {expected}")
if __name__ == "__main__":
    main()
