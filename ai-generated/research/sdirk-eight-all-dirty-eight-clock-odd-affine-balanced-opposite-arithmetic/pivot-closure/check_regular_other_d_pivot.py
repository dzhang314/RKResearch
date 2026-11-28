#!/usr/bin/env python3
"""Other-D actual fourth: low-degree v projection on front affine endpoint scale."""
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
pro=[]
for j,f in enumerate((f1,f2),1):
    q0=strip(f0.resultant(f,"v"),guard_u)
    pro.append(q0)
    print("low degree v projection",j,deg(q0),flush=True)
for j,x in enumerate(pro,1):
    print("v projection factors",j,[(deg(f),e) for f,e in x.factor()[1]],flush=True)
if "--small-h" in __import__("sys").argv:
    p=min((f for f,e in pro[1].factor()[1]),key=lambda f:f.degrees()[1])
    assert deg(p)==(14,10,0)
    hh=hpoly(strip(front.resultant(p,"u"),gh))
    print("small rear-factor exact h",hh.degree(),[(f.degree(),e) for f,e in hh.factor()[1]],flush=True)
