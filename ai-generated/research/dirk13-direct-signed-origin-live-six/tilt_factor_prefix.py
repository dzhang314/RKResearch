#!/usr/bin/env python3
"""Guard H|Q and literal six-row prefix in the tilted signed chart."""
from fractions import Fraction as F
from math import prod
from replay import U as L,sp,X,H,u,v,dirty,beta,shape4,shape5,shapeAh
from extension import I,ib,imom,ev,ipoly_mul,idot

J=lambda n:sp.jacobi(n,1,1,2*X-1)
def poly(p):
    return [F(c) for c in reversed(p.as_poly(X).all_coeffs())]
p0=poly(J(7)+sp.Rational(23,9)*J(5))
p1=poly(J(6)-sp.Rational(7,8)*J(5))+[F(0)]
assert len(p0)==len(p1)==8
def Q(a,x):
    y=F(0)
    for p,q in zip(reversed(p0),reversed(p1)): y=y*x+(p+a*q)
    return y
raw=[(73,74),(232,233),(448,449),(679,681),(881,882),(1073,1075),(1906,1908)]
base=[(F(a,1000),F(b,1000)) for a,b in raw]
alo,ahi=F(-68420671,10**7),F(-68420670,10**7)
assert alo<ahi
for lo,hi in base:
    assert Q(alo,lo)*Q(alo,hi)<0 and Q(ahi,lo)*Q(ahi,hi)<0
    assert Q(alo,lo)*Q(ahi,lo)>0 and Q(alo,hi)*Q(ahi,hi)>0
assert all(q[1]<t[0] for q,t in zip(base,base[1:]))
assert all(Q(a,0)<0<Q(a,1) for a in (alo,ahi))
# Bisection is for guard bounds only. The actual roots are given
# by the degree-seven sign brackets and hence vary continuously.
def roots(a):
    out=[]
    for lo,hi in base:
        s=Q(a,lo)>0
        for _ in range(65):
            t=(lo+hi)/2;g=Q(a,t)
            if g==0:lo=hi=t;break
            if (g>0)==s:lo=t
            else:hi=t
        out.append((lo,hi))
    return out
left,right=roots(alo),roots(ahi)
iv=lambda w:[I(a,b) for a,b in w]
ui,vi,di,bi=map(ib,(u,v,dirty,beta))
hv=ib(H[1])
ids=[0,1,3,5] # proper-root labels, zero based; anchor is label 4
def Hf(q,z):
    a=q[4]
    return prod((a*z-q[j])/(a*ui-q[j]) for j in ids)
def gap(q):
    return Hf(q,vi)-hv
assert gap(iv(left)).sign()*gap(iv(right)).sign()==-1
# IVT on the continuous sorted root functions of alpha produces
# a true alpha* in this bracket with Hf(v)=h_v.
ee=F(1,10**12)
cover=[(min(l[0],r[0])-ee,max(l[1],r[1])+ee) for l,r in zip(left,right)]
for lo,hi in cover:
    assert Q(alo,lo)*Q(alo,hi)<0 and Q(ahi,lo)*Q(ahi,hi)<0
    assert Q(alo,lo)*Q(ahi,lo)>0 and Q(alo,hi)*Q(ahi,hi)>0
qr=iv(cover);a=qr[4]
assert Hf(qr,I(0)).inside(2,3) and Hf(qr,I(1)).sign()
assert all((a*s-q).sign() for s in (ui,vi,di) for q in qr)
assert all((a*s-1).sign() for s in (ui,vi,di))
print("Guarded alpha sign bracket, seven real simple weighted roots, exact H|Q and two old amplitudes.")

def affine(sh,t):
    a,b=map(ib,sh[:2]);return a+(t-ui)*(b-a)/(vi-ui)
def row(t,full=False):
    h=Hf(qr,t)
    ns=[ui,vi,I(1),t]
    M=[t**(j+1)/(j+1)/h-bi*di**j for j in range(1,5)]
    M[2]+=ib(shape4[0]);M[3]+=affine(shape5,t)
    rr=imom(ns,M)
    old=idot(rr,[I(1),hv,I(0),h])-affine(shapeAh,t)
    if not full:return old
    A=[I(0),bi*h]+[x*h for x in rr]
    A[0]=t-sum(A)
    return A
t=I(F(11617,100000),F(11619,100000))
assert row(I(t.lo)).sign()*row(I(t.hi)).sign()==-1
assert Hf(qr,t).inside(F(-41,100),F(-38,100))
assert all((t-s).sign() for s in (ui,vi,di,I(0),I(1)))
assert all((a*t-q).sign() for q in qr) and (a*t-1).sign()
A=row(t,True)
assert len(A)==6 and all(x.inside(-3,3) for x in A)
print("Distinct third ghost in (0.11617,0.11619), exact affine ghost action; rows lower triangular.")

# H-root proper site 6 is an admissible non-anchor last proper
# site. g_j is the barycentric entry on H times the final ghost
# hull; remaining ghost nodes must avoid it just like the others.
rp=qr[5]
assert rp.inside(F(1073,1000),F(1075,1000)) and (rp-a).sign()
assert (1-rp).sign()
qtail=prod(rp-qr[j] for j in ids if j!=5)
assert qtail.sign()
print("Selected non-anchor last proper root is live and differs from terminal 1; G ratio denominator guarded by the ghost gaps.")
