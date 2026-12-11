"""Exact two-place checks for the clean four/five reverse chronology."""
from itertools import combinations, permutations
from math import isqrt
from functools import lru_cache

D = (429, -1287, 1485, -825, 225, -27, 1)
PLACES = {
    202751: (8122, 39185, 86172, 116580, 163567, 194630),
    202987: (9318, 19286, 22445, 180543, 183702, 193670),
}

def evaluate(f, x, p):
    z = 0
    for c in f:
        z = (z*x+c) % p
    return z

@lru_cache(None)
def signed_permutations(n):
    return [(q, (-1)**sum(q[i] > q[j] for i in range(n) for j in range(i+1,n)))
            for q in permutations(range(n))]

def det(a, p):
    return sum(s*product(a[i][q[i]] for i in range(len(a)))
               for q,s in signed_permutations(len(a))) % p

def product(values):
    r = 1
    for x in values:
        r *= x
    return r

def hull(nodes, p):
    a = [0,1]
    for t in nodes:
        b = [0]*(len(a)+1)
        for i,v in enumerate(a):
            b[i] -= v*t
            b[i+1] += v
        a = [v % p for v in b]
    return a

def prim(a, x, shift, p):
    return sum(v*pow(x,i+shift+1,p)*pow(i+shift+1,-1,p)
               for i,v in enumerate(a)) % p

def primitive_roles(roots, p):
    three = five = 1
    n3 = n5 = 0
    for t in combinations(roots,3):
        a = hull(t,p)
        rows = []
        for x in t:
            f,g = prim(a,x,0,p),prim(a,x,1,p)
            rows.append([f,x*f,g])
        d = det(rows,p)
        assert d, (p,t)
        three = three*d % p
        n3 += 1
    for t in combinations(roots,4):
        a = hull(t,p)
        for last in roots:
            if last in t:
                continue
            rows = []
            for x in (*t,last):
                f,g = prim(a,x,0,p),prim(a,x,1,p)
                rows.append([-g,-x*g,f,x*f,x*x*f])
            d = det(rows,p)
            assert d, (p,t,last)
            five = five*d % p
            n5 += 1
    assert (n3,n5) == (20,30)
    return three,five

def pdet(rows, p):
    n = len(rows)
    out = [0]*n
    for q,s in signed_permutations(n):
        z = [s]
        for row,j in zip(rows,q):
            a,b = row[j]
            t = [0]*(len(z)+(b != 0))
            for i,v in enumerate(z):
                t[i] += v*a
                if b:
                    t[i+1] += v*b
            z = [v % p for v in t]
        for i,v in enumerate(z):
            out[i] += v
    return [v % p for v in out]

def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return a

def remainder(a, b, p):
    a,b = trim(a),trim(b)
    inv = pow(b[-1],-1,p)
    while len(a) >= len(b):
        t,q = len(a)-len(b),inv*a[-1] % p
        for i,v in enumerate(b):
            a[i+t] = (a[i+t]-q*v) % p
        a = trim(a)
    return a

def gcd(a, b, p):
    a,b = trim(a),trim(b)
    while b:
        a,b = b,remainder(a,b,p)
    return a

def pencil_roles(m, roots, p):
    product_high = 1
    count = 0
    for earlier in combinations(roots,m-1):
        for d in roots:
            if d in earlier:
                continue
            t = (*earlier,d)
            rows = [[(pow(x,k+1,p), -(k+1)*(x-d)*pow(x,k,p) % p)
                     for x in t] for k in range(1,m+2)]
            minors = [pdet(r,p) for r in combinations(rows,m)]
            high = next((g[-1] for g in minors if g[-1]),0)
            assert high, (p,m,t)
            g = []
            for h in minors:
                g = gcd(g,h,p)
            assert len(g) == 1, (p,m,t,g)
            product_high = product_high*high % p
            count += 1
    assert count == {4:60,5:30}[m]
    return product_high

def main():
    for p, roots in PLACES.items():
        assert all(p % d for d in range(2,isqrt(p)+1))
        assert D[0] % p and len(set(roots)) == len(D)-1
        assert all(0 < x < p and x != 1 and not evaluate(D,x,p) for x in roots)
        print(p, 'primitive products', *primitive_roles(roots,p),
              'pencil leading products', pencil_roles(4,roots,p), pencil_roles(5,roots,p))

if __name__ == '__main__':
    main()
