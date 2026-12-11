"""Exact resonant 6-by-5 maximum-minor checks at two D-split places."""
from itertools import combinations, permutations
from math import isqrt

D = (1, -27, 225, -825, 1485, -1287, 429)
PLACES = {
    202751: (8122, 39185, 86172, 116580, 163567, 194630),
    202987: (9318, 19286, 22445, 180543, 183702, 193670),
}

def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return a

def value(a, x, p):
    y = 0
    for v in reversed(a):
        y = (y*x+v) % p
    return y

def multiply(a, b, p):
    if not a or not b:
        return []
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] = (out[i+j]+x*y) % p
    return trim(out)

def rem(a, b, p):
    a,b = trim(a),trim(b)
    inv = pow(b[-1],-1,p)
    while len(a) >= len(b):
        k = len(a)-len(b)
        z = a[-1]*inv % p
        for j,x in enumerate(b):
            a[j+k] = (a[j+k]-z*x) % p
        a = trim(a)
    return a

def gcd(a, b, p):
    while b:
        a,b = b,rem(a,b,p)
    return trim(a)

def roots_poly(nodes, p):
    a = [1]
    for t in nodes:
        a = multiply(a,[-t,1],p)
    return a

def det(a,p):
    a = [list(row) for row in a]
    z = 1
    for k in range(len(a)):
        j = next((j for j in range(k,len(a)) if a[j][k] % p),None)
        if j is None:
            return 0
        if j != k:
            a[j],a[k] = a[k],a[j]
            z=-z
        v = a[k][k] % p
        z = z*v % p
        inv = pow(v,-1,p)
        for j in range(k+1,len(a)):
            h = inv*a[j][k] % p
            a[j] = [(u-h*w) % p for u,w in zip(a[j],a[k])]
    return z % p

def interpolate(values,p):
    """Consecutive arguments starting at zero."""
    a,b = [],[1]
    for x,z in enumerate(values):
        k = ((z-value(a,x,p))*pow(value(b,x,p),-1,p)) % p
        a += [0]*(len(b)-len(a))
        a = [(v+k*w) % p for v,w in zip(a,b)]
        b = multiply(b,[-x,1],p)
    return trim(a)

def verify(p, roots):
    assert all(p % i for i in range(2,isqrt(p)+1))
    assert D[-1] % p and len(set(roots)) == 6
    assert all(0<x<p and x!=1 and not value(D,x,p) for x in roots)
    prod = 1
    count = 0
    rowsets = tuple(combinations(range(1,7),5))
    for d in roots:
        ts = tuple(t for t in roots if t != d)
        for j in range(2,8):
            gamma = -pow(j,-1,p)
            polys = []
            for ks in rowsets:
                vals = []
                for a in range(6):
                    M = [[((1+(k+1)*gamma)*pow(t,k+1,p)-(k+1)*a*pow(t,k,p)) % p
                          for t in ts] for k in ks]
                    vals.append(det(M,p))
                polys.append(interpolate(vals,p))
            lead = next((z[-1] for z in polys if len(z)==6),0)
            assert lead, (p,d,j)
            g = []
            for z in polys:
                g = gcd(g,z,p)
            assert len(g)==1, (p,d,j,g)
            prod = (prod*lead) % p
            count += 1
    assert count == 36
    print(p,'resonant fixed roles',count,'unit leading product',prod)

for prime,nodes in PLACES.items():
    verify(prime,nodes)
