#!/usr/bin/env python3
"""Exact lifted-rational forward/reverse hull residue replay with false-hit audit."""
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
EXPECTED={1237:607,1361:0,202751:88384,202987:1281}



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

def div_z(f,a):
    q=[f[-1]]
    for c in reversed(f[1:-1]):q.append(c+a*q[-1])
    q.reverse()
    r=f[0]+a*q[0]
    assert [r-a*q[0]]+[q[i-1]-a*q[i] for i in range(1,len(q))]+[q[-1]]==f
    return q,r

from math import lcm

def det_q(A):
    den=[lcm(*(a.denominator for a in row)) for row in A]
    return Q(det_int([[int(a*d) for a in row] for row,d in zip(A,den)]),__import__("math").prod(den))

def run(p):
    assert DEN%p and D[-1]%p and all(p%k for k in range(2,isqrt(p)+1))
    roots=[x for x in range(p) if lin(D,x)%p==0]
    assert len(roots)==6 and {0,1}.isdisjoint(roots)
    def red(q):
        q=Q(q)
        assert q.denominator%p
        return q.numerator*pow(q.denominator,-1,p)%p
    def mJ(f,z):
        return sum(a*pow(z,i+1,p)*pow(i+1,-1,p) for i,a in enumerate(f))%p
    mats={}
    Gr=[0]+D; Gf=conv([-1,1],D); Gla=[0]+Gf
    if nmod_poly is not None:
        X=nmod_poly([0,1],p)
    def cardinal(G,r,t,b=0):
        f,e=div_z(G,r)
        assert e%p==0 and lin(f,r)%p
        expect=Q(integer_J(f,t)-integer_J(f,b),DEN*lin(f,r))
        check=(mJ(f,t)-mJ(f,b))*pow(lin(f,r)%p,-1,p)%p
        assert red(expect)==check
        if nmod_poly is not None:
            z,e=divmod(nmod_poly(G,p),X-r)
            assert not e
            zJ=z.integral()
            assert int((zJ(t)-zJ(b))/z(r))==check
        return expect
    prod=1;zeros=[]
    for th,A in permutations(roots,2):
        others=[r for r in roots if r not in (th,A)]
        ca=[cardinal(Gr,r,A) for r in others]
        ct=[cardinal(Gr,r,th) for r in others]
        ratio=Q(lin(H,th),lin(H,A))
        assert red(ratio)
        T=[ct,ca,[r*(u-ratio*v) for r,u,v in zip(others,ct,ca)]]
        U=[]
        for k in range(4):
            T0=[row[:k]+row[k+1:] for row in T]
            u=(-1)**k*det_q(T0)
            m=det_mod([[red(x) for x in a] for a in T0],p)
            assert m and red(u)==(-1)**k*m%p
            if nmod_mat is not None:assert m==int(nmod_mat([[red(x) for x in a] for a in T0],p).det())
            U.append(u)
        P0,e1=div_z(D,th); P0,e2=div_z(P0,A)
        assert e1%p==e2%p==0 and P0[-1]==429
        dP=[Q(i*P0[i],429) for i in range(1,len(P0))]
        total=Q(0); check=0
        for rho,u in zip(others,U):
            z=cardinal(Gf,rho,1,A)
            L=cardinal(Gla,rho,1)
            slope=lin(dP,rho)
            assert red(L) and red(slope)
            den=L*slope*u
            total += z*(rho-th)/den
            check += red(z)*(rho-th)*pow(red(den),-1,p)
        E=red(total)
        assert E==check%p
        if not E:zeros.append((th,A))
        prod=prod*E%p
    assert prod==EXPECTED[p]
    assert zeros==([(228,937)] if p==1361 else [])
    print(f"{p}: 30 ordered residue assignments, product {prod}, modular zeros {zeros}.")
for p in PRIMES:run(p)
print("Independent lifted rational and finite-field residue arithmetic agree"
      + (" with FLINT." if nmod_poly is not None else "."))
