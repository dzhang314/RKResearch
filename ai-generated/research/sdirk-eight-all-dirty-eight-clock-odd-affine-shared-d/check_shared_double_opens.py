#!/usr/bin/env python3
"""F nonzero odd affine, shared D endpoints; both end triples see both D."""
from itertools import product
from sympy import QQ, Poly
from sympy.polys.fields import field
from sympy.polys.rings import ring

H,d=field("d",QQ)
HR=H.ring
PR,t=ring("t",H)
Z,O=H.zero,H.one
def L4(x):
    return x**4-x*x*(O*6/7)+3*O/35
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

sigma=(d*d-3*O/5)/L4(d)
R=6*O/7+1/sigma-d*d
N=-sigma*(t+d)*(t*t-R)
J=-12*O/35
base=(d,L4(d),d*d-3*O/5)

def phase(sgn,law):
    a=sgn*d
    if law=="star":
        s=sgn*(2-a)
        g=kap(a)/2
        gD=g
        orders=(((Z,d,s),(O/2,gD,g)),((Z,s,d),(O/2,g,gD)))
        guards=(a,a-1,a-2,g)
    elif law=="A2":
        s=2*d
        u=a
        gD=kap(u)/2
        g=q(u)/2
        orders=(((Z,d,s),(O/2,gD,g)),)
        guards=(u,3*u-2,den(u),gD,g)
    else:
        s=d/2
        u=a/2
        gD=q(u)/2
        g=kap(u)/2
        orders=(((Z,s,d),(O/2,g,gD)),)
        guards=(u,3*u-2,den(u),gD,g)
    return s,g,gD,guards,orders

def trace(M,A):
    d1=-d*coeff(M,0)+sigma*coeff(A,0)
    d3=coeff(M,1)+sigma*coeff(A,2)
    a0,a2=coeff(A,0),coeff(A,2)
    return ((10-5*O/3)*d3+(10-10*O/9)*d1
           -35*(5*a0+(13*O/3)*a2)/12)
for lf,lr in product(("A2","A3","star"),repeat=2):
    sf,gf,df,fg,orders=phase(1,lf)
    sr,gr,dr,rg,_=phase(-1,lr)
    if not sf-sr:
        print("same S clock",lf,lr,flush=True)
        continue
    guards=(*base,*fg,*rg,sf,sf-d,sr,sr-d,sf-sr,at(N,sf),at(N,sr))
    if not all(guards):
        print("identically invalid role",lf,lr,flush=True)
        continue
    req=L4(d)+J*df*dr
    safe(guards,(*guards,sigma,R,*N.values(),req))
    p=strip(req.numer,guards)
    assert p,("identical product",lf,lr)
    print("products",lf,lr,"degree",p.degree(),flush=True)
    if p.degree()==0:
        continue
    A0=interp((Z,d,sf),(-J/2,-J*df,-J*gf))
    A1=interp((Z,d,sf),(-J/2,-J*dr,L4(sf)/gf))
    M0=interp((sf,sr),(Z,at(N,sr)/gr))
    M1=interp((sf,sr),(at(N,sf)/gf,Z))
    E0,E1=at(A0,sr)-L4(sr)/gr,at(A1,sr)+J*gr
    T0,T1=trace(M0,A0),trace(M1,A1)
    safe(guards,(*A0.values(),*A1.values(),*M0.values(),*M1.values(),E0,E1,T0,T1))
    for f,_ in p.factor_list()[1]:
        F=QQ.alg_field_from_poly(Poly(f.as_expr()))
        eta=F.unit
        def ev(hf):
            def fval(a):
                return sum((F.convert(c)*eta**j for (j,),c in a.items()), F.zero)
            D=fval(hf.denom)
            assert D
            return fval(hf.numer)/D
        rows=[tuple(ev(j) for j in pair) for pair in ((E0,E1),(T0,T1))]
        piv=next(((a,b) for a,b in rows if b),None)
        if piv is None:
            assert any(a for a,b in rows), ("rank zero admitted",lf,lr,f)
            print(" no affine pivot, incompatible",f.degree(),flush=True)
            continue
        lam=-piv[0]/piv[1]
        if any(a+b*lam for a,b in rows):
            print(" inconsistent affine rows",f.degree(),flush=True)
            continue
        if not lam:
            print(" forbidden zero mirror scale",f.degree(),flush=True)
            continue
        if lam==F.one:
            print(" duplicate physical endpoint pair",f.degree(),flush=True)
            continue
        raise AssertionError(("admissible affine scale survives",lf,lr,f,lam))
