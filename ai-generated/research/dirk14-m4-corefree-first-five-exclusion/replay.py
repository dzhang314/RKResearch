"""Uniform characteristic-zero divisor test, with split-place exact determinant replay."""
from fractions import Fraction
from functools import lru_cache
from math import factorial
from itertools import combinations

D = [1,-27,225,-825,1485,-1287,429]
X, J, K, M = [0,1], [1,1], [5,3], [5,4]
SPLITS = {1237:[184,435,507,731,803,1054], 1361:[228,425,610,752,937,1134]}
NEED = (8,6,3,3)
EXPECT = [(8,6,4,3),(10,6,3,3)]

def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p

def mul(a,b):
    if not a or not b:
        return []
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return trim(out)

def product(*f):
    out = [1]
    for a in f:
        out = mul(out, a if isinstance(a,(list,tuple)) else [a])
    return out

def horner(f,x,p=None):
    y = 0
    for a in f[::-1]:
        y = y*x+a
        if p:
            y %= p
    return y

def fields():
    # Each s-slot is (integer polynomial in L, optional index of the p_i).
    # This is exactly the three cleared rows in the manuscript.
    def a(*fs,j=None):
        return product(*fs),j
    z = ([],None)
    return [
       [a(12,X,X,[25,490,617,200]), a(120,X,X,J,K,M,j=4),
        a(60,X,J,J,K,M,j=3), a(5,J,J,K,M,M,j=2)],
       [a(-144,X,X,X,[5,46,25]), a(-96,X,X,X,J,K,j=4), z,
        a(12,X,J,J,K,M,j=2), a(4,J,J,K,K,M,j=1)],
       [a(72,X,X,X,X,[1,5]), a(120,X,X,X,X,J,j=4), z,z,
        a(10,X,J,J,K,M,j=1), a(15,[5,2],J,J,K,M,j=0)]
    ]

def sylvester(a,b,z):
    m,n = len(a)-1,len(b)-1
    return ([[z]*i+a[::-1]+[z]*(n-i-1) for i in range(n)] +
            [[z]*i+b[::-1]+[z]*(m-i-1) for i in range(m)])

def val_lower(poly, r):
    if not poly:
        return 300
    f = list(poly)
    v = 0
    # Generic p_i can only increase each entry valuation.
    while not horner(f,r):
        v += 1
        f = [i*a for i,a in enumerate(f) if i]
    return v

def structural(forms, expected=EXPECT, need=NEED):
    piv = (0,-1,Fraction(-5,3),Fraction(-5,4))
    result = []
    for q in (1,2):
        scores = []
        for r in piv:
            V = [[val_lower(f,r) for f,_ in row] for row in forms]
            A = sylvester(V[0],V[q],300)
            n = len(A)
            @lru_cache(None)
            def best(mask):
                i = mask.bit_count()
                if i == n:
                    return 0
                return min(A[i][j]+best(mask | (1<<j))
                           for j in range(n) if not mask & (1<<j))
            scores.append(best(0))
        result.append(tuple(scores))
    assert result == expected
    assert tuple(min(a,b) for a,b in zip(*result)) == need
    print("determinant valuation lower bounds (p-independent):",result)

def determinant(A,p):
    A = [row[:] for row in A]
    n = len(A)
    out = 1
    for i in range(n):
        j = next((j for j in range(i,n) if A[j][i] % p),None)
        if j is None:
            return 0
        if i != j:
            A[i],A[j] = A[j],A[i]
            out = -out
        z = A[i][i] % p
        out = out*z % p
        inv = pow(z,-1,p)
        for j in range(i+1,n):
            s = A[j][i]*inv % p
            for u in range(i+1,n):
                A[j][u] = (A[j][u]-s*A[i][u]) % p
    return out % p

def interp(v,p):
    basis,out = [1],[0]*len(v)
    for i in range(len(v)):
        f = v[0]*pow(factorial(i),-1,p) % p
        for j,b in enumerate(basis):
            out[j] = (out[j]+f*b) % p
        v = [(v[j+1]-v[j]) % p for j in range(len(v)-1)]
        basis = [b % p for b in mul(basis,[-i,1])]
    return trim(out)

def quo_rem(f,g,p):
    z = pow(g[-1],-1,p)
    q = [0]*max(0,len(f)-len(g)+1)
    f = f[:]
    while len(f)>=len(g):
        i = len(f)-len(g)
        a = f[-1]*z % p
        q[i] = a
        for j,x in enumerate(g):
            f[i+j] = (f[i+j]-a*x) % p
        f = trim(f)
    return trim(q),f

def gcd(f,g,p):
    while g:
        f,g = g,quo_rem(f,g,p)[1]
    return [a*pow(f[-1],-1,p) % p for a in f]

def checks(forms,p):
    roots = [x for x in range(p) if horner(D,x,p) == 0]
    assert roots == SPLITS[p]
    assert p > 41 and 429 % p != 0
    assert max(len(base)-1 for row in forms for base,_ in row) == 5
    B0 = product(*([X]*8+[J]*6+[K]*3+[M]*3))
    B0 = [a % p for a in B0]
    products = [1,1,1]
    for a in roots:
        P,rem = quo_rem([d*pow(429,-1,p) % p for d in D],[-a%p,1],p)
        assert not rem and len(P) == 6 and P[-1] == 1 and P[0]
        def row_at(row,L):
            return [(horner(z,L,p)*(1 if i is None else P[i])) % p for z,i in row]
        v = [[row_at(row,L) for row in forms] for L in range(42)]
        R = []
        for other,deg in [(1,35),(2,40)]:
            y = [determinant(sylvester(w[0],w[other],0),p) for w in v]
            raw = interp(y[:deg+1],p)
            assert len(raw) == deg+1 and all(horner(raw,L,p)==q for L,q in enumerate(y))
            out,remainder = quo_rem(raw,B0,p)
            assert not remainder and len(out)==deg-19
            R.append(out)
        assert gcd(*R,p) == [1]
        result = determinant(sylvester(*R,0),p)
        assert result
        for i,x in enumerate([R[0][-1],R[1][-1],result]):
            products[i] = products[i]*x % p
        print("split",p,"omitted root",a,"residual degrees",len(R[0])-1,len(R[1])-1,"resultant",result)
    print("products [two residual leading coefficients, coprimality resultant]",p,products)
    return products

def quartic_forms():
    def a(*fs,j=None):
        return product(*fs),j
    z=([],None)
    return [
       [a(24,X,X),a(12,X,J,j=3),a(J,M,j=2)],
       [a(-24,X,X,X),z,a(3,X,J,M,j=2),a(J,K,M,j=1)],
       [a(24,X,X,X,X),z,z,a(2,X,J,K,M,j=1),a(3,[5,2],J,K,M,j=0)],
    ]

def checks_quartic(forms,p):
    roots = [x for x in range(p) if horner(D,x,p) == 0]
    assert roots == SPLITS[p]
    assert [max(len(base)-1 for base,_ in row) for row in forms] == [2,3,4]
    B0 = [a % p for a in product(*([X]*6+[J]*2+[M]))]
    products = [1,1,1]
    count = 0
    for src in combinations(roots,4):
        P = [a % p for a in product(*([-z,1] for z in src))]
        assert len(P)==5 and P[-1]==1 and P[0]
        v = [[[(horner(poly,L,p)*(1 if i is None else P[i]))%p for poly,i in row]
              for row in forms] for L in range(18)]
        R = []
        for other,deg in [(1,12),(2,16)]:
            y = [determinant(sylvester(w[0],w[other],0),p) for w in v]
            raw = interp(y[:deg+1],p)
            assert len(raw)==deg+1 and all(horner(raw,L,p)==q for L,q in enumerate(y))
            z,rem = quo_rem(raw,B0,p)
            assert not rem and len(z)==deg-8
            R.append(z)
        assert gcd(*R,p)==[1]
        result = determinant(sylvester(*R,0),p)
        assert result
        for i,x in enumerate([R[0][-1],R[1][-1],result]):
            products[i] = products[i]*x % p
        count += 1
    assert count == 15
    print("quartic products [two residual leading coefficients, coprimality resultant]",p,products)
    return products

if __name__ == "__main__":
    quintic = fields()
    print("quintic:")
    structural(quintic)
    for p in SPLITS:
        checks(quintic,p)
    quartic = quartic_forms()
    print("quartic:")
    structural(quartic,[(6,2,0,1),(8,2,0,1)],(6,2,0,1))
    for p in SPLITS:
        checks_quartic(quartic,p)
