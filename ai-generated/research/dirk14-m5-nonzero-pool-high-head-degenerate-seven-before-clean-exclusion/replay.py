#!/usr/bin/env python3
"""Exact projective reciprocal line and two affine-minor gcd replays."""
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
    1237:(748,870,1162,664),
    1361:(1,797,625,736),
    202751:(116740,91181,201062,113035),
    202987:(128582,134139,52581,140727),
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

def div_z(f,a):
    q=[f[-1]]
    for c in reversed(f[1:-1]):q.append(c+a*q[-1])
    q.reverse()
    r=f[0]+a*q[0]
    assert [r-a*q[0]]+[q[i-1]-a*q[i] for i in range(1,len(q))]+[q[-1]]==f
    return q,r

G=[0]+D;GF=conv([-1,1],D);GL=[0]+GF
JG=[0]+[Q(c,i+1) for i,c in enumerate(G)]
assert [112*coeff(JG,i)-coeff(H,i)-14*coeff(conv([-1,1],G),i) for i in range(9)]==[0]*9

def run(p):
    assert DEN%p and D[-1]%p and all(p%i for i in range(2,isqrt(p)+1))
    roots=[t for t in range(p) if not lin(D,t)%p]
    assert len(roots)==6 and {0,1}.isdisjoint(roots)
    def red(q):
        q=Q(q)
        assert q.denominator%p
        return q.numerator*pow(q.denominator,-1,p)%p
    def j(f,y):
        return sum(a*pow(y,i+1,p)*pow(i+1,-1,p) for i,a in enumerate(f))%p
    def scale(f,c):return trim(a*c%p for a in f)
    def add(f,g):return trim((coeff(f,i)+coeff(g,i))%p for i in range(max(len(f),len(g))))
    def mul(f,g):return trim(c%p for c in conv(f,g)) if f and g else []
    def norm(f):return scale(f,pow(f[-1],-1,p)) if f else []
    def div(f,g):
        fac=pow(g[-1],-1,p); f=f[:]
        q=[0]*max(0,len(f)-len(g)+1)
        for k in range(len(q)-1,-1,-1):
            q[k]=fac*f[k+len(g)-1]%p
            for i,c in enumerate(g):f[k+i]=(f[k+i]-q[k]*c)%p
        return trim(q),trim(f)
    def gcd(f,g):
        while g:
            f,g=g,div(f,g)[1]
        return norm(f)
    if nmod_poly is not None:
        P=lambda a:nmod_poly(a,p)
        x=P([0,1])
    def card(f,r,z,start=0):
        q,e=div_z(f,r)
        assert not e%p and lin(q,r)%p
        val=red(Q(integer_J(q,z)-integer_J(q,start),DEN*lin(q,r)))
        assert val==(j(q,z)-j(q,start))*pow(lin(q,r)%p,-1,p)%p
        if nmod_poly is not None:
            fq,frem=divmod(P(f),x-r)
            assert not frem and val==int((fq.integral()(z)-fq.integral()(start))/fq(r))
        return val
    prod=[1,1,1,1]; shapes={}
    for th,A in permutations(roots,2):
        omit=[r for r in roots if r not in (th,A)]
        Ht,Ha=lin(H,th)%p,lin(H,A)%p
        assert Ht and Ha
        r=Ht*pow(Ha,-1,p)%p
        ff=[card(GF,t,1,A) for t in omit]
        ll=[card(GL,t,1) for t in omit]
        assert all(ff) and all(ll)
        ff=[(t-th)*v*pow(w,-1,p)%p for t,v,w in zip(omit,ff,ll)]
        prod[0]=prod[0]*__import__("math").prod(ff)%p
        C=[(card(G,t,th)-r*card(G,t,A))%p for t in omit]
        h=conv(conv([0,1],[-th,1]),[-A,1])
        P0,e=div_z(D,th); P0,e2=div_z(P0,A)
        assert e%p==e2%p==0
        JB=[]
        for rho in omit:
            ell,e=div_z(P0,rho)
            assert not e%p
            base=conv(h,ell)
            den=lin(ell,rho)*lin(h,rho)
            assert den%p
            JT=j(base,th)
            Bs=[]
            for t in omit:
                ht=lin(H,t)
                val=(j(base,t)-ht*pow(Ht,-1,p)*JT)*pow(den%p,-1,p)%p
                Qval=Q(integer_J(base,t),DEN*den)-Q(ht,lin(H,th))*Q(integer_J(base,th),DEN*den)
                assert val==red(Qval)
                if nmod_poly is not None:
                    f=(P(base)*pow(den%p,-1,p)).integral()
                    assert val==int(f(t)-P(H)(t)/P(H)(th)*f(th))
                Bs.append(val)
            JB.append(Bs)
        B=tr(JB)
        def check(a):
            outs=[]
            for row in B:
                v=[]
                for c,u in zip(row,a):v=add(v,scale(u,c))
                outs.append(v)
            E=[]
            for c,u in zip(C,a):E=add(E,scale(u,c))
            def minor(i,j,k):
                return add(add(scale(mul(mul(a[i],a[j]),outs[k]),omit[j]-omit[i]),
                              scale(mul(mul(a[j],a[k]),outs[i]),omit[k]-omit[j])),
                           scale(mul(mul(a[k],a[i]),outs[j]),omit[i]-omit[k]))
            return E,minor(0,1,2),minor(0,1,3)
        E=[]
        for i,rho in enumerate(omit):
            f=[ff[i]]
            for t in omit:
                if t!=rho:f=mul(f,[t,-1])
            E.append(f)
        a,b,c=check(E)
        g=gcd(gcd(a,b),c)
        assert g==[1]
        if nmod_poly is not None:assert P(a).gcd(P(b)).gcd(P(c))==P([1])
        inf=[coeff(u,0) for u in check([[f] for f in ff])]
        assert any(inf)
        witness=next(y for y in inf if y)
        prod[1]=prod[1]*witness%p
        spec=(len(a)-1,len(b)-1,len(c)-1)
        shapes[spec]=shapes.get(spec,0)+1
        # Leading homogeneous coefficients account for the finite-to-infinity specialization.
        assert [coeff(u,d) for u,d in zip((a,b,c),(3,9,9))]==[(-z)%p for z in inf]
        for r in omit:
            s=lin(a,r)%p or lin(b,r)%p or lin(c,r)%p
            assert s
            prod[2]=prod[2]*s%p
        prod[3]=prod[3]*pow(witness,-1,p)%p
    assert sum(shapes.values())==30
    out=tuple(prod)
    assert out==EXPECTED[p]
    print(f"{p}: 30 fixed projective charts, affine gcd 1 and nonzero infinity, products {out}; degrees {shapes}.")
for p in PRIMES:run(p)
print("Exact Legendre coefficient identity and independent rational/modular checks agree"
      + (" with FLINT." if nmod_poly is not None else "."))
