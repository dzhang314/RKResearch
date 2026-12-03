#!/usr/bin/env python3
"""Characteristic 103, exact generic and degenerate Jacobi pencil projections."""
from itertools import permutations
from math import lcm
from flint import nmod_mpoly_ctx, nmod_poly, nmod_mat, fq_default_ctx, fq_default_poly_ctx

p=103
inv=lambda k:pow(k,-1,p)
C=nmod_mpoly_ctx.get(('u','z','a','x'),p)
u,z,a,x=C.gens()
Z=C.constant(0)
X=nmod_poly([0,1],p)

def jac(n):
    f=(X*(1-X))**(n+1)
    for _ in range(n):
        f=f.derivative()
    g,r=divmod(f,X*(1-X))
    assert not r and g.degree()==n
    return g*inv(int(g[n]))

A,B=jac(6),jac(7)
assert A.gcd(B).is_one()
beta=lambda j:inv((j+2)*(j+3))
for P in (A,B):
    assert all(sum(int(P[i])*beta(i+j) for i in range(P.degree()+1))%p==0
               for j in range(P.degree()))
assert nmod_mat([[beta(i+j) for j in range(6)] for i in range(6)],p).det()!=0
print('Jacobi basis, moments and invertible Gram PASS',flush=True)

def ev(f,v):
    return sum((int(c)*v**i for i,c in enumerate(f)),Z)

def exact(f,g):
    q,r=divmod(f,g)
    assert r==0
    return q

Au,Az,Bu,Bz=ev(A,u),ev(A,z),ev(B,u),ev(B,z)
mu=exact(u*Bu*Az-z*Au*Bz,z-u)
nu=exact(Au*Bz-Bu*Az,z-u)

def coeff(f):
    arr=[{} for _ in range(f.degrees()[3]+1)]
    for (iu,iz,ia,ix),c in f.to_dict().items():
        arr[ix][(iu,iz,ia,0)]=c
    return [C.from_dict(d) for d in arr]

def inputs(F,W,spill):
    Va=W.compose(u,z,a,a)
    q=exact(W-Va,x-a)
    Q=coeff(q)
    left=lambda t,n:sum((v*t**(k+n+1)*inv(k+n+1)
                         for k,v in enumerate(Q)),Z)
    right=lambda t,n:sum((v*((1-t**(k+n+1))*inv(k+n+1)
                           -(1-t**(k+n+2))*inv(k+n+2))
                          for k,v in enumerate(Q)),Z)
    L0=left(u,1)
    R0=right(z,0)
    if not spill:
        return Va,[L0,R0]
    Fk=coeff(F)
    def eta(t):
        return sum((v*sum((t**(i-1-j)*beta(j) for j in range(i)),Z)
                    for i,v in enumerate(Fk)),Z)
    Lu=left(u,2)-u*left(u,1)
    La=left(a,2)-u*left(a,1)
    Ra=z*right(a,0)-right(a,1)
    Rz=z*right(z,0)-right(z,1)
    L1=u*eta(a)*La-a*eta(u)*Lu
    R1=(1-z)*eta(a)*Ra-(1-a)*eta(z)*Rz
    return Va,[L0,R0,L1,R1]

def strip(f,guards):
    assert f
    for g in guards:
        while f%g==0:
            f=f//g
    return f

def degree_eight():
    F=Bu*Bz*ev(A,x)+(mu+x*nu)*ev(B,x)
    W=exact(F,(x-u)*(x-z))
    Va,equations=inputs(F,W,True)
    guards=(u,z,u-1,z-1,u-z,nu)
    polys=[strip(Va.resultant(f,'a'),guards) for f in equations]
    degs=[f.degrees()[:2] for f in polys]
    assert degs==[(60,30),(30,60),(84,78),(78,84)]
    for axis,var in (('z',u),('u',z)):
        g=Z
        for f in polys[1:]:
            g=g.gcd(polys[0].resultant(f,axis))
        assert g==ev(B,var)**150
        print('degree eight axis',axis,'a-eliminants',degs,
              'projected gcd J7^150',flush=True)

def degree_seven():
    F=Au*ev(B,x)-Bu*ev(A,x)
    U=exact(F,x-u)
    Uz=U.compose(u,z,a,z)
    assert Uz==nu
    W=exact(U-Uz,x-z)
    Va,equations=inputs(F,W,False)
    guards=(u,z,u-1,z-1,u-z,Au,Bu)
    polys=[strip(Va.resultant(f,'a'),guards) for f in equations]
    degs=[f.degrees()[:2] for f in polys]
    assert degs==[(44,20),(24,20)]
    R=[nu.resultant(f,'u') for f in polys]
    assert [r.degrees()[1] for r in R]==[240,240] and R[0].gcd(R[1]).is_constant()
    print('degree seven a-eliminants',degs,'u-projections 240/240 gcd 1',flush=True)

def special_fibres(n,base):
    _,factors=base.factor()
    k=lcm(*(f.degree() for f,m in factors))
    assert all(m==1 for f,m in factors)
    assert k==(6 if n==6 else 4)
    F=fq_default_ctx(p,k,'w')
    P=fq_default_poly_ctx(F)
    J=P([int(c) for c in base])
    T=P.gen()
    roots=[a for a,m in J.roots() if m==1]
    assert len(roots)==n and all(t!=0 and t!=1 for t in roots)
    def I(Q,t,m):
        return sum(Q[i]*t**(i+m+1)*F(inv(i+m+1)) for i in range(Q.degree()+1))
    def right(Q,t):
        return I(Q,1,0)-I(Q,1,1)-I(Q,t,0)+I(Q,t,1)
    count=0
    for U,A,Z in permutations(roots,3):
        Q,R=divmod(J,(T-U)*(T-Z)*(T-A))
        assert R==0
        if n==6:
            assert I(Q,U,1)!=0 or right(Q,Z)!=0
        else:
            D=I(Q,U,1)*right(T*Q,Z)-I(T*Q,U,1)*right(Q,Z)
            assert D!=0
        count+=1
    assert count==(120 if n==6 else 210)
    pairs=0
    if n==7:
        for U,Z in permutations(roots,2):
            Q,R=divmod(J,(T-U)*(T-Z))
            assert R==0 and (I(Q,U,1)!=0 or right(Q,Z)!=0)
            pairs+=1
        assert pairs==42
    print('J'+str(n),'split degree',k,'triples',count,'pairs',pairs,'PASS',flush=True)

if __name__=='__main__':
    degree_eight()
    degree_seven()
    special_fibres(6,A)
    special_fibres(7,B)
