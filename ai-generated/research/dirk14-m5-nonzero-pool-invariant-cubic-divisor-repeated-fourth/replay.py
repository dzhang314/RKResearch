#!/usr/bin/env python3
"""Fixed nonvanishing for the true invariant forward repeat-fourth case."""
from fractions import Fraction as F
from itertools import permutations
from math import comb, isqrt, prod
try:
    from flint import nmod_poly
except ImportError:
    nmod_poly = None

D = [1, -27, 225, -825, 1485, -1287, 429]
A = [F(-1,14), F(9,14), F(-3,2), F(1)]
B = [F(1,5), F(-1), F(1)]
EXPECTED = {1237:(1003,1162,1129), 1361:(132,850,936),
            202751:(157414,33017,198546), 202987:(8689,47484,63013)}
L7 = [(-1)**(7+j)*comb(7,j)*comb(7+j,j) for j in range(8)]
assert [j*L7[j] for j in range(1,8)] == [56*d for d in D]
# These are two exact independent Jacobi-null columns. The first is monic
# cubic and the second is monic quadratic. For P_1 the Gram determinant is 1/720.
mom = lambda j: F(1,(j+2)*(j+3))
assert mom(0)*mom(2)-mom(1)**2 == F(1,720)
assert all(sum(c*mom(i+j) for i,c in enumerate(q)) == 0
           for q in (A,B) for j in range(2))

def at(f, x):
    y=0
    for c in reversed(f):
        y=x*y+c
    return y

def conv(f,g,p=None):
    h=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            h[i+j]+=a*b
    return h if p is None else [x%p for x in h]

def div_linear(f,r):
    # Work over Z and check the full polynomial identity before reduction.
    q=[f[-1]]
    for a in reversed(f[1:-1]):
        q.append(a+r*q[-1])
    q.reverse()
    rem=f[0]+r*q[0]
    cert=conv(q,[-r,1]);cert[0]+=rem
    assert cert == f
    return q,rem

def div_p(f, g, p):
    # Direct monic long division, independently from lifted synthetic division.
    assert g[-1]==1 and len(f)>=len(g)
    out=[c%p for c in f]; q=[0]*(len(f)-len(g)+1)
    for i in range(len(q)-1,-1,-1):
        q[i]=out[i+len(g)-1]
        for j,b in enumerate(g):
            out[i+j]=(out[i+j]-q[i]*b)%p
    assert not any(out[len(g)-1:])
    return q,out[:len(g)-1]

def local(f,p):
    return f.numerator*pow(f.denominator,-1,p)%p

def stdlib(p,t,a):
    j,rt=div_linear(D,t)
    k,ra=div_linear(j,a)
    assert rt%p==0 and ra%p==0
    qr,rem=div_p(D,conv([-t,1],[-a,1],p),p)
    assert not any(rem) and qr==[c%p for c in k]
    inv429=pow(429,-1,p)
    Pt=[c*inv429*pow(t,i,p)%p for i,c in enumerate(qr)]
    I=local(-sum(F(c)*mom(j) for j,c in enumerate(Pt)),p)
    assert I==sum(c*(pow(j+3,-1,p)-pow(j+2,-1,p))
                  for j,c in enumerate(Pt))%p
    z=a*pow(t,-1,p)%p
    pivot=at([local(c,p) for c in B],z)%p
    uu=-at([local(c,p) for c in A],z)*pow(pivot,-1,p)%p
    Q=[(local(c,p)+uu*local(B[j] if j<3 else F(0),p))%p
       for j,c in enumerate(A)]
    L,rem=div_p(Q,[-z%p,1],p)
    assert not any(rem)
    V=conv(Q,[-1,1],p)
    C=[sum(V[k]*pow(k-j+1,-1,p) for k in range(j+1,5))%p
       for j in range(4)]
    _,rem=div_p(conv(Pt,C,p),L,p)
    return I,pivot,rem[0]

def flint(p,t,a):
    poly=lambda f:nmod_poly(f,p)
    x=poly([0,1])
    div,r=divmod(poly(D),(x-t)*(x-a))
    assert r.is_zero()
    Pt=div.compose(x*t)*pow(429,-1,p)
    I=int((x*(x-1)*Pt).integral()(1))
    z=a*pow(t,-1,p)%p
    Aj,Bj=poly([local(c,p) for c in A]),poly([local(c,p) for c in B])
    b=Bj(z)
    assert b!=poly([0])[0]
    Q=Aj-Bj*int(Aj(z)/b)
    L,r=divmod(Q,x-z)
    assert r.is_zero()
    V=(x-1)*Q
    C=poly([sum(int(V[k])*pow(k-j+1,-1,p) for k in range(j+1,5))%p
            for j in range(4)])
    f=(Pt*C)%L
    return I,int(b),int(f[0])

def run(p):
    assert p>7 and 429%p and all(p%j for j in range(2,isqrt(p)+1))
    roots=[r for r in range(p) if at(D,r)%p==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    rows=[]
    for t,a in permutations(roots,2):
        row=stdlib(p,t,a)
        assert all(row),(p,t,a,row)
        if nmod_poly is not None:
            assert row==flint(p,t,a),(p,t,a,row,flint(p,t,a))
        rows.append(row)
    assert len(rows)==30
    out=tuple(prod(c)%p for c in zip(*rows))
    assert out==EXPECTED[p]
    print(f"{p}: all 30 ordered pairs; full products (all-regular integral, exceptional pivot, constant remainder) {out}.")
    return out

if __name__=="__main__":
    for p in EXPECTED:
        run(p)
    print("Integer lifted synthetic division/direct modular long division and exact rational moments"
          + (" agree with FLINT." if nmod_poly is not None else " checked."))
