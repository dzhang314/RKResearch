"""Finite-field diagnostic for the largest two-nonpure DIRK14 inventory.

Only fully split Jacobi hulls over the indicated prime field are enumerated;
this is NOT a characteristic-zero exclusion or an algebraic-closure test.
"""
from collections import Counter, defaultdict
from itertools import permutations
import sys
import sympy as sp

X = sp.symbols("X")
J = [sp.Poly(sp.diff(sp.legendre(n, 2*X-1), X), X).monic()
     for n in (6, 7)]


def scan(p):
    def inv(x): return pow(int(x) % p, -1, p)
    def coeffs(poly):
        return [int(c.p)*inv(c.q) % p for c in poly.all_coeffs()]
    def peval(cs, z):
        r = 0
        for c in cs:
            r = (r*z+c) % p
        return r
    d5, d6 = map(coeffs, J)
    ds = [peval(d6, z) for z in range(p)]
    ratios = [(z, peval(d5, z)*inv(ds[z]) % p)
              for z in range(p) if ds[z]]
    counts = Counter(dict.fromkeys(('split_hulls','allocations','forward_cubic',
                                    'both_cubics','split_cofactor','middle_cofactor'),0))
    def ps(z, roots):
        r = 1
        for q in roots:
            r = r*(z-q) % p
        return r
    def recover(a, x, roots):
        p0, pa = ps(0, roots), ps(a, roots)
        den = ((a-x)*p0-x*pa) % p
        if not den: return None
        b = a*(a-x)*p0*inv(den) % p
        u = (6+2*a*x*b*inv(p0)) % p
        if u in (0, 6, 1) or b in (0, a, x) or b in roots:
            return None
        # Cubic equality: both sides have leading coefficient 6,
        # so evaluation at the three distinct split roots suffices.
        for z in roots:
            pl = z*(z-a)
            g = 2*(2*z-a)*(z-x)*(z-b)+pl*(2*z-x-b)
            if (g-u*pl*(z-b)) % p:
                return None
        return b, u
    for k in range(1,p):
        buckets = defaultdict(list)
        for z, r in ratios:
            buckets[(z-k*r) % p].append(z)
        for tau, roots in buckets.items():
            if len(roots) != 7 or 0 in roots or 1 in roots:
                continue
            counts['split_hulls'] += 1
            allr = set(roots)
            for x,y,a,t in permutations(roots,4):
                counts['allocations'] += 1
                split = sorted(allr-{x,y,a,t})
                left = recover(a,x,split)
                if left is None: continue
                b,u = left
                if b==y: continue
                counts['forward_cubic'] += 1
                right = recover((1-t)%p,(1-y)%p,[(1-z)%p for z in split])
                if right is None: continue
                dr,v = right
                d=(1-dr)%p
                if d==x: continue
                counts['both_cubics'] += 1
                def B0(z):
                    return z*(z-a)*(z-b)*(z-1)*(z-t)*(z-d) % p
                theta=B0(split[0])*inv(ds[split[0]])%p
                if not theta or any((B0(z)-theta*ds[z])%p for z in split):
                    continue
                counts['split_cofactor'] += 1
                if (B0(x)-u*theta*ds[x])%p or (B0(y)-v*theta*ds[y])%p:
                    continue
                counts['middle_cofactor'] += 1
                print('survivor',p,k,tau,x,y,a,t,b,d)
    return dict(counts)


if __name__ == '__main__':
    for p in map(int,sys.argv[1:] or [101,251,509,1009,2039]):
        assert sp.isprime(p) and p>13
        print(p,scan(p),flush=True)
