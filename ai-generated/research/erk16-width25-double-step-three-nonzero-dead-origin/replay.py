#!/usr/bin/env python3
"""Exact dead-origin projection degrees and geometric check of its lower panel."""
from itertools import permutations
from math import lcm
from flint import fmpq as F, fmpq_poly, fmpq_mat, fmpq_mpoly_ctx
from flint import nmod_poly, nmod_mpoly_ctx, fq_default_ctx, fq_default_poly_ctx

P=103
X=fmpq_poly([0,1])
L=(X*(1-X))**8
for _ in range(8):
    L=L.derivative()
L=L/L[8]
M=(1-X)*L.derivative()
H=M+8*L
assert L.degree()==M.degree()==8 and H.degree()==7
for j in range(7):
    assert ((X**(j+1)*L).integral())(1)==0
    assert ((X**(j+1)*M).integral())(1)==0
assert fmpq_mat([[F(1,i+j+2) for j in range(7)] for i in range(7)]).det()!=0
assert L.gcd(M).degree()==0 and H.gcd(H.derivative()).degree()==0
assert H(0) and H(1)
assert all(c.denom()%P!=0 for f in (L,M,H) for c in f)
print('exact unit-weight Legendre, seven weighted moments and degree-seven pencil PASS',
      flush=True)

def red(c):
    return int(c.numer()%P)*pow(int(c.denom()%P),-1,P)%P

def exact(f,g):
    q,r=divmod(f,g)
    assert r==0
    return q

def build(C,cast,inv):
    u,z,a,x=C.gens()
    Z=C.constant(0)
    def ev(f,t):
        return sum((cast(c)*t**i for i,c in enumerate(f)),Z)
    F=ev(M,u)*ev(L,x)-ev(L,u)*ev(M,x)
    W=exact(F,x-u)
    Wz=W.compose(u,z,a,z)
    U=exact(W-Wz,x-z)
    Ua=U.compose(u,z,a,a)
    q=exact(U-Ua,x-a)
    def coeff(f):
        d=[{} for _ in range(f.degrees()[3]+1)]
        for (iu,iz,ia,ix),c in f.to_dict().items():
            d[ix][(iu,iz,ia,0)]=c
        return [C.from_dict(v) for v in d]
    hu=ev(H,u)
    assert coeff(F)[8]==coeff(W)[7]==coeff(U)[6]==hu
    qk=coeff(q)
    left=sum((c*((1-u**(i+1))*inv(i+1)-(1-u**(i+2))*inv(i+2))
              for i,c in enumerate(qk)),Z)
    right=sum((c*z**(i+2)*inv(i+2) for i,c in enumerate(qk)),Z)
    assert [g.degrees() for g in (Wz,Ua,left,right)]==[
        (7,7,0,0),(7,6,6,0),(14,5,5,0),(7,7,5,0)]
    G=[exact(Ua.resultant(m,'a'),g*hu**6)
       for m,g in ((left,(1-u)**12),(right,z**12))]
    assert [g.degrees() for g in G]==[(65,30,0,0),(35,30,0,0)]
    return Wz,G,hu

Q=fmpq_mpoly_ctx.get(('u','z','a','x'))
W,G,HQ=build(Q,lambda c:c,lambda d:F(1,d))
assert all(c.denom()%P!=0 for f in (W,*G,HQ) for c in f.coeffs())
print('exact middle eliminants (65,30)/(35,30), denominator units PASS',
      flush=True)

K=nmod_mpoly_ctx.get(('u','z','a','x'),P)
W,G,HU=build(K,red,lambda d:pow(d,-1,P))
A=[W.resultant(a,'z') for a in G]
assert [a.degrees()[0] for a in A]==[665,455]
assert A[0].gcd(A[1])==HU.gcd(HU)**5
print('mod103 last-axis projection 665/455 gcd H^5 PASS',flush=True)

Hp=nmod_poly([red(c) for c in H],P)
_,fac=Hp.factor()
degs=sorted(a.degree() for a,e in fac)
assert degs==[3,4] and all(e==1 for a,e in fac)
k=lcm(*degs)
FF=fq_default_ctx(P,k,'w')
RF=fq_default_poly_ctx(FF)
Hk=RF([int(c) for c in Hp])
Y=RF.gen()
roots=[a for a,m in Hk.roots() if m==1]
assert len(roots)==7 and all(a!=0 and a!=1 for a in roots)
count=0
for u,a,z in permutations(roots,3):
    Q=exact(Hk,(Y-u)*(Y-a)*(Y-z))
    right=sum(Q[i]*z**(i+2)*FF(pow(i+2,-1,P)) for i in range(Q.degree()+1))
    left=sum(Q[i]*((1-u**(i+1))*FF(pow(i+1,-1,P))
                   -(1-u**(i+2))*FF(pow(i+2,-1,P))) for i in range(Q.degree()+1))
    assert left!=0 or right!=0
    count+=1
assert count==210
print('mod103 degree-seven factors',degs,'split degree',k,
      'ordered geometric triples',count,'PASS',flush=True)
