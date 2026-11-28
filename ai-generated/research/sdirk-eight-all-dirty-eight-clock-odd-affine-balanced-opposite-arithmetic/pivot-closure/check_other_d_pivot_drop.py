#!/usr/bin/env python3
"""Opposite-D fourth, zero first front scale coefficient: exact fibres and good places."""
from itertools import combinations
from flint import fmpq as Q, fmpq_poly, fmpq_mpoly_ctx, fmpz_mod_poly_ctx
from sympy import QQ, Poly, symbols, primerange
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
# On the genuine loss of Q1, its row enforces Q0=0. The companion
# rank-zero proof excludes P1=0 as well because the second row would need P0=0.
q0,q1=strip(Q0,guh),strip(Q1,guh)
hh=hpoly(strip(q0.resultant(q1,"u"),gh))
print("rank drop h factors",[(f.degree(),e) for f,e in hh.factor()[1]],flush=True)
# Recovered z_+ = -P0/P1.  Its three exact rear tests are rebuilt without
# using beta_v as an algebraic denominator.
B0=exquo(P0,bu)
F1=P1*n(X)+B0*k1*(bu*X-au)
F2=P1*d1*n(Y)-B0*k1*c1*(bu*Y-au)
zz=-bu*P1
ww=-P0*Du
pp=bu*P0
t=-X
ff=t*t-h*h
y0=h*Dtr*L*(zz+ww)+Dtr*L*(zz-ww)*t+(-2*h*trC*pp-h*tr0*L*(zz+ww))*ff
y1=-h*Dtr*(zz+ww)+Dtr*(zz-ww)*t+h*tr0*(zz+ww)*ff
U=k1*(Td*y0+Tn*y1)+2*h*Dtr*Tn*k1*k1*ww-2*h*Dtr*Td*L4(t)*zz
pb=(*base,P0,P1)
f0,f1,f2=(strip(f,pb) for f in (F1,F2,U))
print("rear test degrees",deg(f0),deg(f1),deg(f2),flush=True)
gup=(*guh,P1,P0)
def cert(hp):
    for p in primerange(11,3500):
        R=fmpz_mod_poly_ctx(p)
        def ev(a0):
            return int(a0.numerator)*pow(int(a0.denominator),-1,p)%p
        try:
            hpol=R([ev(c) for c in hp])
        except ValueError:
            continue
        if hpol.degree()!=hp.degree():
            continue
        for s,e in hpol.roots():
            if e!=1:
                continue
            s=int(s)
            def up(pol):
                out=[0]*(int(pol.degrees()[1])+1)
                for (i,j,k),r in pol.to_dict().items():
                    assert not int(k)
                    out[int(j)]=(out[int(j)]+ev(r)*pow(s,int(i),p))%p
                return R(out)
            try:
                a,b=up(q0),up(q1)
                if a.degree()!=q0.degrees()[1] and b.degree()!=q1.degrees()[1]:
                    continue
                u_degrees=(a.degree(),b.degree())
                # The actual u is integral by at least one preserved unit leading.
                rr=a.gcd(b)
                if rr.degree()==0:
                    return p,s,"no common u",u_degrees
                roots=rr.roots()
                if sum(e for _,e in roots)!=rr.degree():
                    continue
                eliminations=[]
                for r,mult in roots:
                    if not all(up(f)(r) for f in gup):
                        break           # never discard a bad reduced guard
                    z=int(r)
                    def vp(pp):
                        out=[0]*(int(pp.degrees()[2])+1)
                        for (i,j,k),a0 in pp.to_dict().items():
                            i,j,k=int(i),int(j),int(k)
                            out[k]=(out[k]+ev(a0)*pow(s,i,p)*pow(z,j,p))%p
                        return R(out)
                    a,b,c=(vp(f) for f in (f0,f1,f2))
                    if all(D.degree()!=E.degrees()[2] for D,E in zip((a,b,c),(f0,f1,f2))):
                        break           # do not assume v is integral
                    if a.gcd(b).gcd(c).degree()!=0:
                        break
                    eliminations.append((z,(a.degree(),b.degree(),c.degree())))
                else:
                    return p,s,"all u have no common v",u_degrees,eliminations
            except ValueError:
                continue
    raise AssertionError("rank-loss factor needs additional exact work")

for f,_ in hh.factor()[1]:
    if f.degree()<=6:
        Hs=symbols("h")
        K=QQ.alg_field_from_poly(Poly(sum(Hs**i*QQ.to_sympy(QQ.convert(f[i]))
                                      for i in range(len(f))),Hs,domain=QQ))
        UR,j=ring("j",K)
        eta=K.unit
        def cp(p0):
            out={}
            for (i,j,k),a0 in coeff3(p0).items():
                assert not k
                out[(j,)]=out.get((j,),K.zero)+K.convert(QQ.convert(a0))*eta**i
            return UR.from_dict({i:a0 for i,a0 in out.items() if a0})
        r=cp(q0).gcd(cp(q1))
        pre=r.degree()
        rem=[]
        for k,g0 in enumerate(gup):
            while r.degree()>0:
                dd=r.gcd(cp(g0))
                if dd.degree()==0:
                    break
                rem.append((k,dd.degree()))
                r=r.exquo(dd)
        print("small h factor",f.degree(),pre,r.degree(),rem,flush=True)
        if r.degree()==0:
            continue
    print("degree",f.degree(),"safe place",cert(f),flush=True)
