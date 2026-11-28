#!/usr/bin/env python3
"""Odd-affine F, opposite doubled endpoints, linear M, both true triples read both D."""
from sympy import QQ, Poly
from sympy.polys.fields import field
from sympy.polys.rings import ring

H,h=field("h",QQ)
HR=H.ring
PR,t=ring("t",H)
Z,O=H.zero,H.one
m=1+h
def L4(x):
    return x**4-x*x*(6*m*m/7)+3*m**4/35
def kap(v):
    return 1+2*v-v*v
def den(v):
    return -2+v+4*v*v-v**3
def q(v):
    return 1+4*v-4*v*v+4*v*v*(3*v-2)/den(v)
def interp(xs,gs):
    p=PR.zero
    for i,(x,g) in enumerate(zip(xs,gs)):
        f=PR.one
        for j,y in enumerate(xs):
            if i!=j:
                f=f*(t-y)/(x-y)
        p+=g*f
    return p
def at(p,x):
    return sum((g if k==0 else g*x**k for (k,),g in p.items()),Z)
def strip(p,guards):
    if not p:
        return p
    for g in guards:
        while p.degree()>0:
            f=p.gcd(g.numer)
            if f.degree()==0:
                break
            p=p.exquo(f)
    return p.monic()
def safe(guards,fs):
    for f in fs:
        assert strip(f.denom,guards).degree()==0
def coeff(f,i):
    return f.get((i,),Z)

sigma=(h*h-3*m*m/5)/L4(h)
R=6*m*m/7+1/sigma-h*h
N=-sigma*t*(t*t-R)
d=kap(2*h)/2
J=-2*L4(h)/d
base=(m,h,L4(h),h*h-3*m*m/5,d)

def S(star):
    if star:
        return 2-3*h,d,(2*h-1,2*h-2)
    u=2*h
    g=q(u)/2
    return 3*h,g,(3*u-2,den(u),g)

def trace(M1,a0,a2):
    d1=-h*h*M1+sigma*a0
    d3=M1+sigma*a2
    return ((10-5*m/3)*d3+(10-10*m/9)*d1/(m*m)
           -35*((6-m)*a0+m*m*(6-5*m/3)*a2)/(12*m**4))

for star in (False,True):
    s,g,f=S(star)
    L=at(N,s)/g
    guards=(*base,*f,s,s-h,s+h,at(N,s))
    aD=-J*(O/2+d)/2
    aS=(L4(s)/g-J*g)/2
    a2=(aS-aD)/(s*s-h*h)
    a0=aD-h*h*a2
    odd=L4(s)/g+J*g-J*(d-O/2)*s/h
    T=trace(L/(2*s),a0,a2)
    safe(guards,(*guards,sigma,R,J,L,odd,T))
    a=strip(odd.numer,guards)
    b=strip(T.numer,guards)
    p=strip(a.gcd(b),guards)
    print("same law",star,"odd / trace",a.degree(),b.degree(),"gcd",p.degree(),flush=True)
    assert p.degree()==0

sf,gf,fg=S(False)
rs,gr,rg=S(True)
sr=-rs
g0,g1=at(N,sf)/gf,at(N,sr)/gr
A0=interp((-h,h,sf),(-J/2,-J*d,-J*gf))
A1=interp((-h,h,sf),(-J*d,-J/2,L4(sf)/gf))
M0=interp((sf,sr),(Z,g1))
M1=interp((sf,sr),(g0,Z))
E0,E1=at(A0,sr)-L4(sr)/gr, at(A1,sr)+J*gr
T0,T1=(trace(coeff(q,1),coeff(a,0),coeff(a,2)) for q,a in ((M0,A0),(M1,A1)))
gd=(*base,*fg,*rg,sf,sr,sf-h,sf+h,sr-h,sr+h,sf-sr,at(N,sf),at(N,sr))
safe(gd,(*gd,sigma,R,J,*N.values(),*A0.values(),*A1.values(),*M0.values(),*M1.values(),E0,E1,T0,T1))
det=(E0.numer*T1.numer*E1.denom*T0.denom
         -E1.numer*T0.numer*E0.denom*T1.denom)
assert det
p=strip(det,gd)
print("mixed guarded projection",p.degree(),flush=True)
# Actual fourth primitive from the literal A2 opening.
xs,gs=(-h,h,sf),(O/2,d,gf)
I=interp(xs,gs)
KJ=PR.from_dict({(i+1,):a/(i+1) for (i,),a in I.items()})
KJ-=at(KJ,-m)
jj=at(KJ,xs[0])/gs[0]
Qa=jj+(t-xs[0])*((at(KJ,xs[1])/gs[1])-jj)/(xs[1]-xs[0])
assert not (at(Qa,xs[2])*gs[2]-at(KJ,xs[2]))
L4p=L4(t)
safe(gd,(*I.values(),*KJ.values(),*Qa.values(),*L4p.values()))
for f,_ in p.factor_list()[1]:
    F=QQ.alg_field_from_poly(Poly(f.as_expr()))
    FR,y=ring("y",F)
    eta=F.unit
    def ev(hf):
        def fval(a):
            return sum((F.convert(c)*eta**j for (j,),c in a.items()), F.zero)
        D=fval(hf.denom)
        assert D
        return fval(hf.numer)/D
    def cp(p0):
        return FR.from_dict({(i,):ev(a) for (i,),a in p0.items()})
    rows=[tuple(ev(j) for j in pair) for pair in ((E0,E1),(T0,T1))]
    piv=next(((a,b) for a,b in rows if b),None)
    if piv is None:
        assert any(a for a,b in rows), ("rank zero admitted",f)
        print("mixed fiber",f.degree(),"no coefficient pivot, incompatible",flush=True)
        continue
    lam=-piv[0]/piv[1]
    if any(a+b*lam for a,b in rows) or not lam:
        print("mixed fiber",f.degree(),"incompatible or zero scale",flush=True)
        continue
    gd0=ev(d)
    if not (F.one/2-lam*gd0) or not (gd0-lam/2):
        print("mixed fiber",f.degree(),"coincident physical D pairs",flush=True)
        continue
    M=cp(M0)+lam*cp(M1)
    NN=cp(N)
    if M.degree()!=1 or M.gcd(NN).degree()!=0:
        print("mixed fiber",f.degree(),"denominator loses slope or has common root",flush=True)
        continue
    A=cp(A0)+lam*cp(A1)
    # This is lambda^2 times the actual eliminated nodal polynomial.
    # A=lambda*A_actual, M=lambda*M_actual, so B*lambda^2=J*lambda.
    U=cp(L4p)*M**2-A*M*NN-ev(J)*lam*NN**2
    dd=(y-ev(sf))*(y-ev(sr))
    nodal=U.exquo(dd)
    rk=lam*(cp(Qa)-1)*NN-cp(KJ-I)*M
    rem=nodal.gcd(rk)
    print("mixed fiber",f.degree(),"fourth gcd",rem.degree(),flush=True)
    for g in (y-ev(sf),y-ev(sr),y-ev(h),y+ev(h),M,NN):
        while rem.degree()>0:
            q=rem.gcd(g)
            if q.degree()==0:
                break
            rem=rem.exquo(q)
    print("mixed retained fourth gcd",rem.degree(),flush=True)
    assert rem.degree()==0
