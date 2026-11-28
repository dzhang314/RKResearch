#!/usr/bin/env python3
"""Distinct-gap balanced opposite arithmetic ends, constant M."""
from itertools import combinations
from flint import fmpq as Q, fmpq_poly, fmpq_mpoly_ctx
from sympy import QQ, Poly, symbols
from sympy.polys.rings import ring

C=fmpq_mpoly_ctx.get(("h","u","v"),ordering="lex")
h,u,v=C.gens()
m=1+h
cm=Q(6,7)*m*m
cc=Q(3,35)*m**4
def L4(x):
    return x**4-cm*x*x+cc
def div(p,q):
    a,b=divmod(p,q)
    assert not b
    return a
def strip(f,gs):
    assert f
    for g in gs:
        while not f.is_constant():
            d=f.gcd(g)
            if d.is_constant():
                break
            f=div(f,d)
    return f/f.leading_coefficient()
def hh_poly(p):
    dd=p.to_dict()
    assert all(j==k==0 for i,j,k in dd)
    return fmpq_poly([dd.get((i,0,0),0) for i in range(p.degrees()[0]+1)] if dd else [])
def asc(p):
    return tuple(map(int,p.degrees()))
def km(x):
    return 1+2*x-x*x
def den(x):
    return -2+x+4*x*x-x**3
def cb(x):
    return 4*x**3-12*x*x+3*x+2
def Hor(a,x):
    t=0
    for c in reversed(a):
        t=t*x+c
    return t

L=L4(h)
A=h*h-Q(3,5)*m*m
R=(cm-h*h)*A+L
def n(x):
    return x*(A*x*x-R)
def F(x):
    return div(den(x)*n(-h+2*x)+cb(x)*n(-h+x),x)
Fu=F(u)
Fv=div(F(v)-Fu,v-u)
assert Fu.degrees()[1]==5 and Fv.degrees()[2]==4
x,y,z,w=-h+u,-h+2*u,h-v,h-2*v
nx,ny,nz,nw=map(n,(x,y,z,w))
ku,kv=km(u),km(v)
hs=(h,m,L,A)
gs=(*hs,u,v,u-v,3*u-2,3*v-2,ku,kv,den(u),den(v),cb(u),cb(v),
    nx,ny,nz,nw,*(t-c for t in (x,y,z,w) for c in (-h,h)),
    x-z,x-w,y-z,y-w)
D=2*u*u*ku*nx*ny
p0=(x*y,-x-y,C.constant(1))
p1=(-h*y,h-y,C.constant(1))
p2=(-h*x,h-x,C.constant(1))
a0=[ku*ku*ny*L*c0-2*ku*ny*L4(x)*c1+ku*nx*L4(y)*c2
    for c0,c1,c2 in zip(p0,p1,p2)]
t0=[nx*nx*ny*c0-2*ku*nx*nx*ny*c1+ku*nx*ny*ny*c2
    for c0,c1,c2 in zip(p0,p1,p2)]
def trace(pa):
    a0,_,a2=pa
    return (12*m**4*(10-Q(5,3)*m)*A*a2
          +12*m*m*(10-Q(10,9)*m)*A*a0
          -35*L*((6-m)*a0+m*m*(6-Q(5,3)*m)*a2))
rows=[(trace(a0),-trace(t0))]
for t,nn,kk in ((z,nz,C.constant(1)),(w,nw,C.constant(1)),(h,nz,kv)):
    rows.append((D*L4(t)*kk*kk-nn*Hor(a0,t)*kk,
                 nn*Hor(t0,t)*kk-D*nn*nn))
pmin=[]
for (i,(b0,b1)),(j,(c0,c1)) in combinations(enumerate(rows),2):
    p=strip(b0*c1-b1*c0,gs)
    pmin.append((i,j,p))
    print("minor",i,j,asc(p),flush=True)
candidate=None
proju=[]
for i,j,p in sorted(pmin,key=lambda z:(z[2].degrees()[2],z[2].degrees()[1])):
    r=Fv.resultant(p,"v")
    if not r:
        print("v resulting identically zero",i,j,flush=True)
        continue
    r=strip(r,[g for g in gs if g.degrees()[2]==0])
    proju.append(r)
    print("v projection",i,j,asc(r),flush=True)
    rr=Fu.resultant(r,"u")
    if not rr:
        print("u resulting identically zero",i,j,flush=True)
        continue
    rr=strip(rr,hs)
    rr=hh_poly(rr)
    candidate=rr if candidate is None else candidate.gcd(rr)
    print("h projection",i,j,rr.degree(),"remaining",candidate.degree(),flush=True)
    if candidate.degree()==0:
        break
assert candidate is not None
print("h factors",[(f.degree(),e) for f,e in candidate.factor()[1]],flush=True)
hh=symbols("h")
for p,_ in candidate.factor()[1]:
    K=QQ.alg_field_from_poly(Poly(sum(hh**i*QQ.to_sympy(QQ.convert(p[i]))
                                      for i in range(len(p))),hh,domain=QQ))
    UR,uu=ring("uu",K)
    VR,vv=ring("vv",K)
    eta=K.unit
    def coeff(f0):
        d={}
        for (i,j,k),n in f0.to_dict().items():
            jj=(int(j),int(k))
            d[jj]=d.get(jj,K.zero)+K.convert(QQ.convert(n))*eta**int(i)
        return {ij:c for ij,c in d.items() if c}
    def cu(f0):
        dd=coeff(f0)
        assert all(k==0 for j,k in dd)
        return UR.from_dict({(j,):c0 for (j,k),c0 in dd.items()})
    u0=cu(Fu)
    assert u0.degree()==5
    for f0 in proju:
        u0=u0.gcd(cu(f0))
    raw=u0.degree()
    killed=[]
    for gi,f0 in enumerate(gs):
        if f0.degrees()[2]:
            continue
        while u0.degree()>0:
            x0=u0.gcd(cu(f0))
            if x0.degree()==0:
                break
            killed.append((gi,x0.degree()))
            u0=u0.exquo(x0)
    print("exact h factor",p.degree(),"u raw",raw,"retained",u0.degree(),"removed",killed,flush=True)
    assert u0.degree()==0
