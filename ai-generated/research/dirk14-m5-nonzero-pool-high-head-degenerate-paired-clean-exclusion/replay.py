#!/usr/bin/env python3
"""Exact four-row, three-row, and late-transition determinant checks."""
from fractions import Fraction as Q
from itertools import permutations
from math import comb, isqrt
try:
    from flint import nmod_mat, nmod_poly
except ImportError:
    nmod_mat=nmod_poly=None

D=[1,-27,225,-825,1485,-1287,429]
H=[0,14,-336,2520,-8400,13860,-11088,3432]
DEN=420
PRIMES=(1237,1361,202751,202987)
EXPECTED={
    1237:(1205,328,1143,1019,1192,328,563,846),
    1361:(1192,841,293,475,381,841,1172,915),
    202751:(69227,142202,90693,85166,137399,142202,190775,76097),
    202987:(195793,12090,184274,16154,161921,12090,34241,72256),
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

def run(p):
    assert DEN%p and D[-1]%p and all(p%k for k in range(2,isqrt(p)+1))
    roots=[x for x in range(p) if lin(D,x)%p==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    Hi=dict((x,lin(H,x)) for x in roots)
    invden=pow(DEN,-1,p)
    labels=("H8","paired","cofactors","late0","lateA","lateLead","lateDisc","lateTheta")
    cts={k:0 for k in labels}; prod={k:1 for k in labels}
    def add(k,v):
        assert v%p!=0,(p,k,t,a)
        cts[k]+=1;prod[k]=prod[k]*v%p
    def det(A):
        v=det_mod(A,p)
        assert v==det_int(A)%p
        if nmod_mat is not None:assert v==int(nmod_mat(A,p).det())
        return v
    def j(f,z):
        return sum(c*pow(z,i+1,p)*pow(i+1,-1,p) for i,c in enumerate(f))%p
    for t in roots:add("H8",Hi[t])
    if nmod_poly is not None:
        x=nmod_poly([0,1],p); G=x*nmod_poly(D,p)
    for t,a in permutations(roots,2):
        r=Hi[t]*pow(Hi[a],-1,p)%p
        z0=[];za=[];rs=[]; denoms=[]; Cl=[]
        for w in roots:
            if w in (t,a):continue
            Z,rm=div_z([0]+D,w)
            assert rm%p==0
            den=lin(Z,w)
            assert den%p
            u,v=integer_J(Z,t),integer_J(Z,a)
            assert j(Z,t)==u*invden%p and j(Z,a)==v*invden%p
            denoms.append(DEN*den)
            rs.append(w);z0.append(j(Z,t)*pow(den,-1,p)%p);za.append(j(Z,a)*pow(den,-1,p)%p)
            Cl.append([u,w*u,v,w*v])
            if nmod_poly is not None:
                g0,rg=divmod(G,x-w)
                assert not rg and g0(w)!=0
                assert z0[-1]==int(g0.integral()(t)/g0(w))
                assert za[-1]==int(g0.integral()(a)/g0(w))
        paired=[z0,[w*x for w,x in zip(rs,z0)],za,[w*x for w,x in zip(rs,za)]]
        z=det(paired)
        ds=1
        for d in denoms:ds=ds*(d%p)%p
        assert det_int(tr(Cl))%p==z*ds%p
        add("paired",z)
        N=[z0,za,[w*(x-r*y) for w,x,y in zip(rs,z0,za)]]
        NI=[[c[0] for c in Cl],[c[2] for c in Cl],
            [w*(Hi[a]*c[0]-Hi[t]*c[2]) for w,c in zip(rs,Cl)]]
        for k in range(4):
            D3=det([v[:k]+v[k+1:] for v in N])
            assert det_int([v[:k]+v[k+1:] for v in NI])%p==D3*ds*pow(denoms[k],-1,p)*Hi[a]%p
            add("cofactors",D3)
        def late(s):
            return det([za,[w*u for w,u in zip(rs,za)],
                       [(w-s)*v for w,v in zip(rs,z0)],
                       [w*(w-s)*(v-r*u) for w,u,v in zip(rs,za,z0)]])
        d0=late(0);d1=late(1);dm=late(-1)
        lin0=(d1-dm)*pow(2,-1,p)%p
        top=(d1+dm-2*d0)*pow(2,-1,p)%p
        add("late0",d0)
        add("lateA",late(a))
        add("lateLead",top)
        add("lateDisc",lin0**2-4*top*d0)
        add("lateTheta",late(t))
        assert late(a)==(d0+lin0*a+top*a*a)%p
        assert late(t)==(d0+lin0*t+top*t*t)%p
    assert list(cts.values())==[6,30,120,30,30,30,30,30]
    out=tuple(prod.values())
    assert out==EXPECTED[p]
    print(f"{p}: grouped products {out}; {sum(cts.values())} verified nonzero guards.")
for p in PRIMES:run(p)
print("Lifted integer synthetic/Horner/Bareiss agrees with modular elimination"
      + (" and FLINT." if nmod_poly is not None else "."))
