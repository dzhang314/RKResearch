"""Two exact splitting-place norm checks for the uninterrupted sixth."""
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

def weight(x, fixed, p):
    cardinal = roots_poly((y for y in fixed if y != x),p)
    return (sum(v*pow(i+1,-1,p) for i,v in enumerate(cardinal))
            *pow(value(cardinal,x,p),-1,p)) % p

def norm(g, P, p):
    n = len(P)-1
    cols = []
    for j in range(n):
        h = rem([0]*j+g,P,p)
        cols.append(h+[0]*(n-len(h)))
    return det(zip(*cols),p)

def candidates(roots,p):
    out = []
    for a,b in combinations(roots,2):
        k = a*a-4*a*b+b*b
        poly = [(a*b*(a+b)+k) % p,-k % p]
        assert poly[-1]
        out.append(poly)
    for b,c in permutations(roots,2):
        j,k = b+c,b*b-4*b*c
        poly = [(j+k+b*b*c) % p,(-2*j-k) % p,j % p]
        assert poly[-1]
        out.append(poly)
    assert len(out) == 45
    return out

def verify(p, roots):
    assert all(p % i for i in range(2,isqrt(p)+1))
    assert D[-1] % p and len(set(roots)) == 6
    assert all(0<x<p and x != 1 and not value(D,x,p) for x in roots)
    polys = candidates(roots,p)
    deriv = [i*a for i,a in enumerate(D) if i]
    fixed = (0,1,*roots)
    counts = 0
    prod_p = prod_n = 1
    for d in roots:
        nodes = tuple(t for t in roots if t != d)+(d,)
        assert all((1-t) % p in roots for t in nodes)
        cs = []
        for t in nodes:
            x = (1-t) % p
            cs.append(pow((weight(x,fixed,p)*x*value(deriv,x,p)) % p,-1,p))
        det_values = []
        cof_values = [[] for _ in nodes]
        for g in range(6):
            A = [[(pow(t,k+1,p)-g*(k+1)*(t-d)*pow(t,k,p)) % p
                  for t in nodes] for k in range(1,7)]
            det_values.append(det(A,p))
            for j in range(6):
                cof = det([row[:j]+row[j+1:] for row in A[1:]],p)
                cof_values[j].append(((-1)**j*cof) % p)
        P = interpolate(det_values,p)
        assert len(P) == 6 and P[0]
        assert len(gcd(P,[i*v % p for i,v in enumerate(P) if i],p)) == 1
        W = [interpolate(v,p) for v in cof_values]
        norm_values = []
        for s in range(26):
            q = [0]*6
            for j in range(6):
                v = cs[j]
                for i in range(6):
                    if i != j:
                        v = v*(s-nodes[i]) % p
                for k,a in enumerate(W[j]):
                    q[k] = (q[k]+v*a) % p
            norm_values.append(norm(q,P,p))
        N = interpolate(norm_values,p)
        assert len(N) == 26
        for Q in polys:
            assert len(gcd(N,Q,p)) == 1, (p,d,Q)
            counts += 1
        prod_p = prod_p*P[-1] % p
        prod_n = prod_n*N[-1] % p
    print(p,'six distinguished sixth roles, candidate gcds',counts,
          'leading products',prod_p,prod_n)

for prime,nodes in PLACES.items():
    verify(prime,nodes)
