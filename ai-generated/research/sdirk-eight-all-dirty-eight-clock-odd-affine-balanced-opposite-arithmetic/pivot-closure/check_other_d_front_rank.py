#!/usr/bin/env python3
"""Regular opposite-D fourth: eliminate simultaneous front affine rank zero."""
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
Q0,Q1,P0,P1=(strip(q,guh) for q in (Q0,Q1,P0,P1))
rr=None
for p in (Q1,P0,P1):
    q=Q0.resultant(p,"u")
    if not q:
        continue
    qq=hpoly(strip(q,gh))
    rr=qq if rr is None else rr.gcd(qq)
    print("front rank test",deg(p),qq.degree(),rr.degree(),flush=True)
    if rr.degree()==0:
        break
assert rr is not None
for hp,_ in rr.factor()[1]:
    hs=symbols("h")
    K=QQ.alg_field_from_poly(Poly(sum(hs**i*QQ.to_sympy(QQ.convert(hp[i]))
                                      for i in range(len(hp))),hs,domain=QQ))
    UR,z=ring("z",K)
    eta=K.unit
    def cp(q):
        out={}
        for (i,j,k),c in coeff3(q).items():
            assert not k
            idx=(j,)
            out[idx]=out.get(idx,K.zero)+K.convert(QQ.convert(c))*eta**i
        return UR.from_dict({ij:c for ij,c in out.items() if c})
    u0=UR.zero
    for s in (Q0,Q1,P0,P1):
        u0=u0.gcd(cp(s))
    assert u0
    raw=u0.degree()
    killed=[]
    for k,G in enumerate(guh):
        while u0.degree()>0:
            s=u0.gcd(cp(G))
            if s.degree()==0:
                break
            killed.append((k,s.degree()))
            u0=u0.exquo(s)
    print("rank h fibre",hp.degree(),raw,u0.degree(),killed,flush=True)
    assert u0.degree()==0
