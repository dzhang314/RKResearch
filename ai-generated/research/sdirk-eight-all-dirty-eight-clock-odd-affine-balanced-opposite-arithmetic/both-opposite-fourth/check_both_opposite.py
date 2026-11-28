#!/usr/bin/env python3
"""Exact closure of both physical fourths at the opposite D via the mirrored invariant."""
from itertools import combinations
from flint import fmpq as Q, fmpq_poly, fmpq_mpoly_ctx
from sympy import QQ, Poly, symbols
from sympy.polys.rings import ring

C=fmpq_mpoly_ctx.get(("h","u","v"),ordering="lex")
h,u,v=C.gens()
m=1+h
cm=Q(6,7)*m*m
cc=Q(3,35)*m**4
def L4(x):return x**4-cm*x*x+cc
L=L4(h)
A=h*h-Q(3,5)*m*m
Rn=(cm-h*h)*A+L
def n(t):return t*(A*t*t-Rn)
def exquo(p,q):
    a,b=divmod(p,q)
    assert not b
    return a
def strip(f,gs):
    assert f
    for g in gs:
        while not f.is_constant():
            q=f.gcd(g)
            if q.is_constant():break
            f=exquo(f,q)
    return f/f.leading_coefficient()
def deg(p):return tuple(map(int,p.degrees()))
def coeff3(poly):return {(int(i),int(j),int(k)):c for (i,j,k),c in poly.to_dict().items()}
def hpoly(poly):
    d=coeff3(poly)
    assert all(j==k==0 for i,j,k in d)
    return fmpq_poly([d.get((i,0,0),0) for i in range(int(poly.degrees()[0])+1)] if d else [])
def phase(w):
    x,y=w-h,2*w-h
    k=1+2*w-w*w
    d=-2+w+4*w*w-w**3
    c=4*w**3-12*w*w+3*w+2
    nx,ny=n(x),n(y)
    ap=exquo(-y*c*nx-x*d*ny,w)
    bp=exquo(c*nx+d*ny,w)
    gd=(w,3*w-2,k,c,d,nx,ny,x+h,x-h,y+h,y-h,ap,bp,ap*ap*A-bp*bp*Rn)
    return x,y,k,d,c,ap,bp,gd
x,y,k,d,c,au,bu,gu=phase(u)
X,Y,k1,d1,c1,av,bv,gv=phase(v)
Fu=au*bv+av*bu
Du,Dv=k*c,k1*c1
Zu=-bu*Dv
Zv=-bv*Du
Zs,Zd=Zu+Zv,Zu-Zv
PS=bu*bv
trC=-12*m**4*(10-Q(5,3)*m)+12*m*m*(10-Q(10,9)*m)*h*h
tr0=12*m*m*(10-Q(10,9)*m)*A-35*L*(6-m)
tr2=12*m**4*(10-Q(5,3)*m)*A-35*L*m*m*(6-Q(5,3)*m)
Dtr=tr2-h*h*tr0
E7=8*h**7-48*h**6-444*h**5+1100*h**4-150*h**3-2052*h*h-1263*h-219
assert 3*Dtr==E7
def scaled(t):
    f=t*t-h*h
    # 2h Dtr Du Dv Y evaluated at t, separated into T coefficients.
    y0=h*Dtr*L*Zs+Dtr*L*Zd*t+(-2*h*trC*PS-h*tr0*L*Zs)*f
    y1=-h*Dtr*Zs+Dtr*Zd*t+h*tr0*Zs*f
    return y0,y1
def row(t,r,d0,z,w):
    y0,y1=scaled(t)
    return (r*d0*y0-2*h*Dtr*L4(t)*d0*d0*w,
            r*d0*y1+2*h*Dtr*r*r*z)
rows=(row(x,k,C.constant(1),Zu,Zv),row(y,-k*c,d,Zu,Zv),
      row(-X,k1,C.constant(1),Zv,Zu))
base=(h,m,L,A,Dtr,u-v,*gu,*gv,x+X,x+Y,y+X,y+Y)
assert all(base)
# True opposite-D fourth resolves this invariant without division-by-rank loss.
a0n=(u-2)*(4*u*u+u-2)
a1n=u**5-6*u**4+8*u**3+8*u*u-3*u-2
t1n=-(u-2)*(u*u+u-1)
t2n=(u-2)*(u-1)**2/2
y0=2*h
Qn=k*a0n+a1n*y0
Rn4=(d/2-t1n)*y0+(t1n/2-t2n)*y0*y0+t2n*y0**3/3-t1n/2+t2n/3
Tn=-L*Qn
Td=6*k*Rn4
base=(*base,Tn,Td)
guh=[q for q in base if q.degrees()[2]==0]
gh=[q for q in guh if q.degrees()[1]==0]
zn=-bu
def onfront(t,r,d0):
    f=t*t-h*h
    pm=h*(L*Td-Tn)*(Dtr-tr0*f)
    dp=Dtr*(L*Td+Tn)*t
    c0=zn*((pm+dp)*r*d0+2*h*Dtr*Tn*r*r)
    c1=Du*((pm-dp)*r*d0-2*h*Dtr*Td*L4(t)*d0*d0)-2*h*trC*zn*Td*f*r*d0
    return c0,c1
Q0,Q1=onfront(x,k,C.constant(1))
P0,P1=onfront(y,-k*c,d)
front=strip(Q0*P1-Q1*P0,guh)
print("front h/u compatibility",deg(front),flush=True)
# Zero first front coefficient implies this exact pair vanishes. Retain it.
a0=exquo(Q0,bu)
u_rank0=strip(a0,guh),strip(Q1,guh)
print("front scaled rank-drop polynomials",*(deg(q) for q in u_rank0),flush=True)
rankres=u_rank0[0].resultant(u_rank0[1],"u")
if rankres:
    rankres=hpoly(strip(rankres,gh))
    print("front pivot drop h factors",[(f.degree(),e) for f,e in rankres.factor()[1]],flush=True)
else:
    print("needs exact h/u rank-drop curve",flush=True)

# Regular coefficient Q1!=0, actual z_+=-Q0/Q1. Use the true two rear graph reads.
F1=Q1*n(X)+a0*k1*(bu*X-au)
F2=Q1*d1*n(Y)-a0*k1*c1*(bu*Y-au)
# Enforce the actual first rear S U at -X, using the low-degree known z_+.
zz=-bu*Q1
ww=-Q0*Du
pp=bu*Q0
t=-X
ff=t*t-h*h
y0=h*Dtr*L*(zz+ww)+Dtr*L*(zz-ww)*t+(-2*h*trC*pp-h*tr0*L*(zz+ww))*ff
y1=-h*Dtr*(zz+ww)+Dtr*(zz-ww)*t+h*tr0*(zz+ww)*ff
rear=k1*(Td*y0+Tn*y1)+2*h*Dtr*Tn*k1*k1*ww-2*h*Dtr*Td*L4(t)*zz
pb=(*base,Q1)
guard_u=[q for q in pb if q.degrees()[2]==0]
f0,f1,f2=(strip(f,pb) for f in (F1,F2,rear))
print("low degree v polynomials",deg(f0),deg(f1),deg(f2),flush=True)

# The actual diagonal read gives the same T from the true mirror.
def swap(P):
    return C.from_dict({(i,k,j):t for (i,j,k),t in P.to_dict().items()})
M=strip(Tn*swap(Td)-swap(Tn)*Td,(*pb,swap(Tn),swap(Td)))
assert deg(M)==(3,4,4) and [(deg(f),e) for f,e in M.factor()[1]]==[((3,4,4),1)]
MM=tuple(strip(M.resultant(r,'v'),guard_u) for r in (f0,f1,f2))
assert list(map(deg,MM))==[(81,50,0),(90,62,0),(83,56,0)]

from pathlib import Path
from math import gcd,lcm
from functools import reduce
from flint import fmpz_mpoly_ctx,fmpz_poly,nmod_poly
from sympy import isprime
import argparse
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent.parent/'sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final'))
from guarded_crt import resultant,fast_kernel
ap0=argparse.ArgumentParser()
ap0.add_argument('--backend',help='Optional existing FLINT multipoint shared library')
opt=ap0.parse_args()
backend=fast_kernel(opt.backend) if opt.backend else None
IC=fmpz_mpoly_ctx.get(('h','u'),ordering='lex')
def ifmp(r):
    D=r.to_dict(); assert all(k==0 for i,j,k in D)
    ll=lcm(*(int(r.denominator) for r in D.values()))
    DD={(i,j):ll*int(z.numerator)//int(z.denominator) for (i,j,k),z in D.items()}
    gg=reduce(gcd,DD.values());assert gg
    return IC.from_dict({ij:z//gg for ij,z in DD.items()})
def fh(z):
    D=z.to_dict();assert all(j==0 for i,j in D)
    return fmpz_poly([D.get((i,0),0) for i in range(z.degrees()[0]+1)])
rowsU=(front,*MM)
fu=tuple(map(ifmp,rowsU))
GG=None
for m0,R in enumerate(fu[1:]):
    rr=fh(resultant(fu[0],R,backend))
    assert rr.degree()==(1768,2062,1846)[m0]
    GG=rr if GG is None else GG.gcd(rr)
    for q in gh:
        J=fh(ifmp(q))
        while GG.degree()>0:
            gg=GG.gcd(J)
            if gg.degree()<1:break
            GG,r=divmod(GG,gg);assert not r
    print('both-fourth exact h projection',m0,rr.degree(), 'common after true h guards',GG.degree(),flush=True)
assert GG.degree()==565
assert sorted((f.degree(),e) for f,e in GG.factor()[1])==[(1,31),(1,42),(3,7),(5,3),(6,2),(111,4)]

# Small module operations in Q[h]/f for the short exact guard gcds.
def small_line(f,idx):
    mod=fmpq_poly([int(v) for v in f.coeffs()]); mod=mod/mod.leading_coefficient()
    def trim(a):
        while a and not a[-1]:a.pop()
        return a
    def ev(A):
        data=A.to_dict();assert all(not int(k) for i,j,k in data)
        mx,mu=tuple(map(int,A.degrees()[:2]));UU=[[0]*(mx+1) for i in range(mu+1)]
        for (i,j,k),c in data.items():UU[j][i]=c
        return trim([fmpq_poly(a)%mod for a in UU])
    def iv(a):
        d,b,_=a.xgcd(mod); assert d.degree()==0 and (a*b)%mod==d
        return b/d[0]
    def rem(a,b):
        assert b
        a=a.copy();I=iv(b[-1]);nb=len(b)
        while len(a)>=nb:
            i=len(a)-nb;t=(a[-1]*I)%mod
            for j,u0 in enumerate(b):a[i+j]=(a[i+j]-t*u0)%mod
            trim(a)
        return a
    def gcd(a,b):
        while b:a,b=b,rem(a,b)
        if not a:return []
        I=iv(a[-1]);return [(v*I)%mod for v in a]
    guard=ev(guard_u[idx]); assert guard
    gg=gcd(guard,ev(front));assert len(gg)==2
    assert all(not rem(ev(q),gg) for q in rowsU)

def large_rank_loss_line(f):
    # Fraction-free subresultants in Q[h][u] avoid inverses of dense degree-111 elements.
    H,U=symbols('H U');dom=QQ.poly_ring(H)
    def qt(r):
        return Poly.from_dict({(j,):sum(QQ.to_sympy(QQ.convert(t))*H**int(i)
            for (i,k,v),t in r.to_dict().items() if k==j)
            for j in range(int(r.degrees()[1])+1)},U,domain=dom)
    sr=qt(u_rank0[0]).subresultants(qt(u_rank0[1]))
    assert [q.degree() for q in sr]==[8,5,4,3,2,1,0]
    A,B=sr[-2].all_coeffs()
    mod=fmpq_poly([int(t) for t in f.coeffs()]);mod=mod/mod.leading_coefficient()
    def pm(p):
        z=Poly(p,H,domain=QQ)
        return fmpq_poly([Q(int(c.numerator),int(c.denominator)) for c in reversed(z.all_coeffs())])%mod
    A,B=pm(A),pm(B);assert A
    # Homogeneous Horner: need not invert the nonzero slope in the large field.
    def ev(z):
        dd={}
        for (i,j,k),c in z.to_dict().items():
            assert not k
            dd.setdefault(int(j),{})[int(i)]=c
        W=fmpq_poly();powA=fmpq_poly([1])
        for j in range(int(z.degrees()[1]),-1,-1):
            cc=dd.get(j,{})
            a0=fmpq_poly([cc.get(i,0) for i in range(max(cc,default=0)+1)])%mod
            W=(W*(-B)+a0*powA)%mod
            powA=(powA*A)%mod
        return W
    assert not ev(Q1)
    for j,R in enumerate(rowsU):
        assert not ev(R)
        print('degree-111 true Q1-loss line divides row',j,flush=True)

def rational_fibre(h0):
    eta=Q(h0.numerator,h0.denominator)
    def ev(z):
        a=[Q(0)]*(int(z.degrees()[1])+1)
        for (i,j,k),r in z.to_dict().items():
            assert not k
            a[j]+=r*eta**int(i)
        return fmpq_poly(a)
    g=reduce(lambda x,y:x.gcd(y),map(ev,rowsU))
    idx=13 if eta==Q(1,2) else 5
    root=1 if eta==Q(1,2) else 0
    assert g==fmpq_poly([-root,1])**2
    for _ in range(2):
        d=g.gcd(ev(guard_u[idx]));assert d.degree()==1
        g,r=divmod(g,d);assert not r
    assert g.degree()==0
    print('rational h, exact forbidden u double root',eta,root,flush=True)

places={6:(17,14,16,8),5:(23,9,18,13),3:(19,6,6,10),111:(23,20,5,21)}
for f,e in GG.factor()[1]:
    de=f.degree()
    if de==1:
        eta=Q(-int(f[0]),int(f[1]))
        assert (eta,e) in ((Q(1,2),31),(Q(1),42))
        rational_fibre(eta)
        continue
    p,h0,u0,idx=places[de]
    assert isprime(p)
    hf=nmod_poly([int(c)%p for c in f.coeffs()],p)
    assert hf.degree()==de and hf(h0)==0 and hf.derivative()(h0)!=0
    def mod_u(P):
        cc=[0]*(int(P.degrees()[1])+1)
        for (i,j),d in P.to_dict().items():cc[j]=(cc[j]+int(d)*pow(h0,int(i),p))%p
        return nmod_poly(cc,p)
    rr=tuple(map(mod_u,fu));assert any(r.degree()==P.degrees()[1] for r,P in zip(rr,fu))
    assert reduce(lambda a,b:a.gcd(b),rr)==nmod_poly([-u0,1],p)
    if de==111:large_rank_loss_line(f)
    else:small_line(f,idx)
    print('true forbidden line exhaustive at',de,(p,h0,u0),[r.degree() for r in rr],idx,flush=True)
print('both literal opposite-D fourths excluded over every characteristic-zero field')
