#!/usr/bin/env python3
"""Fixed DIRK14 Lobatto gates. Modular elimination and exact integer Bareiss."""
from itertools import permutations
from math import comb, isqrt, lcm

try:
    from flint import fmpz_mat
except ImportError:
    fmpz_mat = None

D = [1, -27, 225, -825, 1485, -1287, 429]
U = lcm(*range(1, 9))
RESULTS = {
    1361: (234, 575),
    202751: (155588, 155918),
    202987: (178625, 188339),
}

def leg(n):
    return [(-1)**(n+i) * comb(n, i) * comb(n+i, i) for i in range(n+1)]

def lin(*terms):
    z = [0] * max(map(lambda t: len(t[1]), terms))
    for c, coeff in terms:
        for i, x in enumerate(coeff):
            z[i] += c*x
    while z and z[-1] == 0:
        z.pop()
    return z

def mul(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return out

L5, L6, L7 = (leg(n) for n in (5, 6, 7))
H8, H9 = lin((1,L6),(1,L7)), lin((1,L5),(-1,L7))
assert lin((1,L6),(-1,mul([-1,2],L7))) == mul([0,16,-16],D)
assert lin((6,L5),(7,L7)) == mul([-13,26],L6)
assert lin((3,H9),(-1,mul([-13,13],H8))) == mul([0,104,-104],D)

def evaluate(f,x,p):
    u = 0
    for z in reversed(f):
        u = (u*x+z)%p
    return u

def determinant_ff(m,p):
    a = [row[:] for row in m]
    det = 1
    for j in range(len(a)):
        pivot = next((i for i in range(j,len(a)) if a[i][j] != 0),None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j],a[pivot] = a[pivot],a[j]
            det = -det
        v = a[j][j]
        det = det*v%p
        for i in range(j+1,len(a)):
            q = a[i][j]*pow(v,-1,p)%p
            for k in range(j,len(a)):
                a[i][k] = (a[i][k]-q*a[j][k])%p
    return det%p

def determinant_z(m):
    """Denominator-cleared Bareiss, using exact integer divisibility."""
    n = len(m)
    a = [row[:] for row in m]
    sign, d = 1, 1
    for k in range(n-1):
        r = next((i for i in range(k,n) if a[i][k] != 0),None)
        if r is None:
            return 0
        if r != k:
            a[k],a[r] = a[r],a[k]
            sign = -sign
        v = a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                a[i][j], rem = divmod(v*a[i][j]-a[i][k]*a[k][j],d)
                assert rem == 0
            a[i][k] = 0
        d = v
    return sign*a[-1][-1]

def modular_row(poly,at,h,deg,p):
    return [
        sum(t*pow(at,i+j+1,p)*pow(i+j+1,-1,p) for j,t in enumerate(poly))%p
        for i in range(deg+1)
    ]+[h%p]

def integral_row(poly,at,h,deg):
    return [
        sum(t*at**(i+j+1)*(U//(i+j+1)) for j,t in enumerate(poly))
        for i in range(deg+1)
    ]+[U*h]

def test(reads,deg,p):
    mod = [modular_row(poly,at,h,deg,p) for poly,at,h in reads]
    integ = [integral_row(poly,at,h,deg) for poly,at,h in reads]
    modular = determinant_ff(mod,p)
    exact = determinant_z(integ)
    assert modular != 0 and exact != 0
    assert exact%p == modular*pow(U,len(reads),p)%p
    if fmpz_mat is not None:
        assert int(fmpz_mat(integ).det()) == exact
    return modular

def run(p):
    assert p >= 11 and all(p%a for a in range(2,isqrt(p)+1))
    assert U%p != 0 and D[-1]%p != 0
    roots = [r for r in range(p) if evaluate(D,r,p)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    hull = [D[-1]]
    for r in roots:
        hull = mul(hull,[-r,1])
    assert [z%p for z in hull] == [z%p for z in D]
    hs = {r:evaluate(H8,r,p) for r in roots}
    for a,b in permutations(roots,2):
        ua, ub = evaluate(H9,a,p), evaluate(H9,b,p)
        assert hs[a] != 0 and (hs[a]*ub-hs[b]*ua)%p != 0
    count = [0,0]
    prod = [1,1]
    for a,b in permutations(roots,2):
        reads = [
            ([0,1],a,0), ([0,0,1],a,0), ([0,0,0,1],a,hs[a]),
            ([0,-a,1],b,0), ([0,0,-a,1],b,hs[b]),
        ]
        count[0] += 1
        prod[0] = prod[0]*test(reads,3,p)%p
        for c in roots:
            if c in (a,b):
                continue
            count[1] += 1
            prod[1] = prod[1]*test(reads+[([0,a*b,-a-b,1],c,hs[c])],4,p)%p
    assert count == [30,120] and tuple(prod) == RESULTS[p]
    print(f"{p}: six roots {roots}; 30 cubic and 120 quartic determinants, products {prod}")

if __name__=="__main__":
    print("Unscaled finite field + cleared integer Bareiss" +
          (" + integer FLINT" if fmpz_mat is not None else " (optional FLINT not present)"))
    for prime in RESULTS:
        run(prime)
