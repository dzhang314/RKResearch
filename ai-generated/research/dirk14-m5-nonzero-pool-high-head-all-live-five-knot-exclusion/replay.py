#!/usr/bin/env python3
"""Exact all-live matched-head and full-hull five-knot replay."""
from fractions import Fraction as Q
from itertools import permutations
from math import comb, isqrt
try:
    from flint import nmod_mat, nmod_poly
except ImportError:
    nmod_mat=nmod_poly=None

D=[1,-27,225,-825,1485,-1287,429]
H=[0,14,-336,2520,-8400,13860,-11088,3432]
DEN=840
PRIMES=(1237,1361,202751,202987)
EXPECTED={
    1237:(1064,1041,131,689),
    1361:(370,314,1307,173),
    202751:(166966,36376,173195,171068),
    202987:(29507,191559,136134,109622),
}


def legendre(n):
    return [(-1)**(n+k)*comb(n,k)*comb(n+k,k) for k in range(n+1)]
assert [56*c for c in D]==[k*legendre(7)[k] for k in range(1,8)]
assert H==[a+b for a,b in zip(legendre(6)+[0],legendre(7))]

def lin(f,x):
    v=0
    for c in reversed(f):v=v*x+c
    return v

def conv(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out

def integer_J(f,z):
    assert all(DEN%(i+1)==0 for i in range(len(f)))
    return lin([0]+[c*(DEN//(i+1)) for i,c in enumerate(f)],z)

def det_int(A):
    M=[r[:] for r in A]; n=len(M); sign=prev=1
    for j in range(n-1):
        i=next((i for i in range(j,n) if M[i][j]),None)
        if i is None:return 0
        if i!=j:M[i],M[j]=M[j],M[i];sign=-sign
        piv=M[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                num=piv*M[i][k]-M[i][j]*M[j][k]
                assert num%prev==0
                M[i][k]=num//prev
            M[i][j]=0
        prev=piv
    return sign*M[-1][-1]

def det_mod(A,p):
    M=[[x%p for x in r] for r in A]; n=len(M); v=1
    for j in range(n):
        i=next((i for i in range(j,n) if M[i][j]),None)
        if i is None:return 0
        if i!=j:M[i],M[j]=M[j],M[i];v=-v
        piv=M[j][j]; v=v*piv%p; inv=pow(piv,-1,p)
        for i in range(j+1,n):
            t=M[i][j]*inv%p
            for k in range(j+1,n):M[i][k]=(M[i][k]-t*M[j][k])%p
    return v%p

def tr(A):return [list(row) for row in zip(*A)]
def crt_col(A,k,v):return [row[:k]+[a]+row[k+1:] for row,a in zip(A,v)]
def trim(a):
    a=list(a)
    while a and a[-1]==0:a.pop()
    return a
def coeff(f,i):return f[i] if i<len(f) else 0

def run(p):
    assert DEN%p and D[-1]%p and all(p%k for k in range(2,isqrt(p)+1))
    roots=[x for x in range(p) if lin(D,x)%p==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    invden=pow(DEN,-1,p)
    products=[1]*4
    def det(A):
        d=det_mod(A,p)
        assert d==det_int(A)%p
        if nmod_mat is not None:assert d==int(nmod_mat(A,p).det())
        return d
    def mul(f,g):
        return trim(c%p for c in conv(f,g)) if f and g else []
    def scale(f,s):return trim(c*s%p for c in f)
    def ev(f,r):return lin(f,r)%p
    def jp(f,r):
        j=sum(c*pow(r,i+1,p)*pow(i+1,-1,p) for i,c in enumerate(f))%p
        assert j==integer_J(f,r)*invden%p
        if nmod_poly is not None:assert int(nmod_poly(f,p).integral()(r))==j
        return j
    def div(f,g):
        assert g and g[-1]==1
        h=[c%p for c in f];q=[0]*max(0,len(h)-len(g)+1)
        for i in range(len(q)-1,-1,-1):
            q[i]=h[i+len(g)-1]
            for k,b in enumerate(g):h[i+k]=(h[i+k]-q[i]*b)%p
        return trim(q),trim(h)
    def rem(f,g):return div(f,g)[1]
    for t,A in permutations(roots,2):
        h=conv(conv([0,1],[-t,1]),[-A,1])
        ht,ha=ev(H,t),ev(H,A);assert ht and ha
        cols=[]
        for j in range(4):
            f=[0]*j+h
            cols.append([jp(f,t),jp(f,A),(ha*jp([0]+f,t)-ht*jp([0]+f,A))%p])
        M=tr(cols[:3]);b=[-c%p for c in cols[3]]
        delta=det(M)
        assert delta
        co=[det(crt_col(M,j,b))*pow(delta,-1,p)%p for j in range(3)]
        R=co+[1]
        assert all(sum(M[i][j]*co[j] for j in range(3))%p==b[i] for i in range(3))
        P0,r=div(D,conv([-t,1],[-A,1]));assert not r
        inv={}
        for r in (0,A):
            q,e=div(R,[-r,1])
            s=ev(R,r)
            assert e==[s] and s
            inv[r]=scale(q,-pow(s,-1,p))
            assert rem(mul(inv[r],[-r,1]),R)==[1]
        for i,e in enumerate((mul(inv[0],inv[A]),inv[A],inv[0])):
            T=rem(mul(P0,e),R)
            s=mul(h,T)
            x=jp(s,t);y=jp(s,A)
            assert x or y
            products[i]=products[i]*(x or y)%p
            if nmod_poly is not None:
                PP=lambda f:nmod_poly(f,p)
                X=PP([0,1]);d=(X*(X-A),X-A,X)[i]
                g,v,_=d.xgcd(PP(R))
                assert g==PP([1]) and PP(T)==(PP(P0)*v)%PP(R)
        K=mul(h,R)
        assert len(K)==7 and jp(K,t)==jp(K,A)==0
        cols=[[ev(K,r),r*ev(K,r)%p,jp(K,r)] for r in roots if r not in (t,A)]
        d1,d2=[det(cols[:2]+[cols[k]]) for k in (2,3)]
        assert d1 or d2
        products[-1]=products[-1]*(d1 or d2)%p
    assert tuple(products)==EXPECTED[p]
    print(f"{p}: 30 fixed cubics, products {tuple(products)} for three matched-head and one affine-hull tests.")
for p in PRIMES:run(p)
print("Exact lifted integral and modular/Bareiss arithmetic agree"+(" with FLINT." if nmod_poly is not None else "."))
