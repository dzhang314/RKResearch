#!/usr/bin/env python3
"""Fixed nonvanishing: integer lifted linear divisions and a modular replay."""
from itertools import permutations
from math import comb, isqrt
try:
    from flint import nmod_poly
except ImportError:
    nmod_poly = None

D = [1,-27,225,-825,1485,-1287,429]
G = [0]+D
DEN = 420
EXPECTED = {1237:(209,366,1205), 1361:(1045,295,1192),
            202751:(28437,155223,69227), 202987:(137018,56164,195793)}

def horner(f,x):
    a=0
    for b in reversed(f):
        a=x*a+b
    return a

def legendre(n):
    return [(-1)**(n+k)*comb(n,k)*comb(n+k,k) for k in range(n+1)]

L7=legendre(7)
H=[a+b for a,b in zip(legendre(6)+[0],L7)]
assert [i*L7[i] for i in range(1,8)]==[56*c for c in D]

def divide_z(f,a):
    # Entire recurrence and remainder are over Z, not field arithmetic.
    q=[f[-1]]
    for c in reversed(f[1:-1]):
        q.append(c+a*q[-1])
    q=q[::-1]
    rem=f[0]+a*q[0]
    assert [rem-a*q[0]]+[q[i-1]-a*q[i] for i in range(1,len(q))]+[q[-1]]==f
    return q,rem

def divide_p(f,a,p):
    # Independent forward subtraction by the known monic linear factor.
    g=[c%p for c in f]
    q=[0]*(len(g)-1)
    for j in range(len(g)-2,-1,-1):
        q[j]=g[j+1]
        g[j+1]=0
        g[j]=(g[j]+a*q[j])%p
    assert not any(g)
    if nmod_poly is not None:
        assert nmod_poly(f,p)==nmod_poly(q,p)*nmod_poly([-a,1],p)
    return q

def integral_z(f,a,p):
    assert all(DEN%(j+1)==0 for j in range(len(f)))
    z=horner([0]+[c*(DEN//(j+1)) for j,c in enumerate(f)],a)
    return z*pow(DEN,-1,p)%p

def integral_p(f,a,p):
    v=sum(c*pow(a,j+1,p)*pow(j+1,-1,p) for j,c in enumerate(f))%p
    if nmod_poly is not None:
        assert v==int(nmod_poly(f,p).integral()(a))
    return v

def run(p,want):
    assert p>7 and DEN%p and D[-1]%p and all(p%j for j in range(2,isqrt(p)+1))
    roots=[a for a in range(p) if horner(D,a)%p==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    products=[1,1,1]
    for a in roots:
        z=horner(H,a)%p
        assert z
        products[2]=products[2]*z%p
    n=0
    for a,t in permutations(roots,2):
        f,rf=divide_z(G,a)
        g,rg=divide_z(f,t)
        assert rf%p==rg%p==0
        F=divide_p(G,a,p)
        T=divide_p(F,t,p)
        for j,(f0,f1) in enumerate(((f,F),(g,T))):
            assert [x%p for x in f0]==f1
            l=integral_z(f0,a,p)
            assert l and l==integral_p(f1,a,p)
            products[j]=products[j]*l%p
        n+=1
    assert n==30 and tuple(products)==want
    print(f"{p}: primitive products {products[0]}, {products[1]}; H8 product {products[2]} ({n} ordered pairs).")

if __name__=="__main__":
    for p,want in EXPECTED.items():
        run(p,want)
    print("Integer lifted synthetic/Horner agrees with modular coefficient evaluation"
          + (" and FLINT." if nmod_poly is not None else "."))
