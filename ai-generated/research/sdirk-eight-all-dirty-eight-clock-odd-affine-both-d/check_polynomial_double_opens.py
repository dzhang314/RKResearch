#!/usr/bin/env python3
"""Odd-affine F, opposite doubled endpoints, polynomial graph, both triples see both D."""
from sympy import QQ, Poly
from sympy.polys.fields import field
from sympy.polys.rings import ring

H,h=field('h',QQ)
HR=H.ring
PR,t=ring('t',H)
Z,O=H.zero,H.one
m=1+h
def L4(z):
    return z**4-z*z*(6*m*m/7)+3*m**4/35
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
pot=t*(t*t-R)
d=kap(2*h)/2
bh=-2*L4(h)/d
base=(m,h,L4(h),h*h-3*m*m/5,d)
def S(star):
    if star:
        return 2-3*h,d,(2*h-1,2*h-2)
    u=2*h
    g=q(u)/2
    return 3*h,g,(3*u-2,den(u),g)

for front_star,rear_star in ((False,False),(True,True),(False,True)):
    sf,gf,fg=S(front_star)
    rs,gr,rg=S(rear_star)
    sr=-rs
    g=(gf/at(pot,sf))*pot
    lam=at(g,sr)/gr
    B=bh/lam
    vals=(-B*(O/2+lam*d),-B*(d+lam/2),L4(sf)/gf-B*gf)
    A=interp((-h,h,sf),vals)
    rows=[at(A,sr)-L4(sr)/(lam*gr)+B*lam*gr]
    a0,a2=coeff(A,0),coeff(A,2)
    rows.append(((10-5*m/3)*sigma)*a2 + (10-10*m/9)*sigma*a0/(m*m)
       -35*((6-m)*a0+m*m*(6-5*m/3)*a2)/(12*m**4))
    guards=(*base,*fg,*rg,gf,gr,sf-h,sf+h,sr-h,sr+h,sf-sr,
          at(pot,sf),at(pot,sr),lam, O/2-lam*d,d-lam/2)
    assert all(guards)
    safe(guards,(*guards,sigma,R,B,*g.values(),*A.values(),*rows))
    p=HR.zero
    for a in rows:
        if a:
            p=p.gcd(a.numer) if p else a.numer
    p=strip(p,guards)
    print("end laws",front_star,rear_star,"guarded u degree",p.degree(),flush=True)
    assert p
    if p.degree()==0:
        continue
    U=L4(t)-g*(A+B*g)
    assert not at(U,sf)
    orders=(((-h,h,sf),(O/2,d,gf)),)
    if front_star:
        orders+=(((-h,sf,h),(O/2,gf,d)),)
    for xs,gs in orders:
        T=interp(xs,gs)
        J=PR.from_dict({(j+1,):a/(j+1) for (j,),a in T.items()})
        J-=at(J,-m)
        j0=at(J,xs[0])/gs[0]
        ja=j0+(t-xs[0])*((at(J,xs[1])/gs[1])-j0)/(xs[1]-xs[0])
        assert not (at(ja,xs[2])*gs[2]-at(J,xs[2]))
        rk=(ja-1)*g-(J-T)
        safe(guards,(*U.values(),*rk.values()))
        for f,_ in p.factor_list()[1]:
            K=QQ.alg_field_from_poly(Poly(f.as_expr()))
            Q,v=ring('v',K)
            alpha=K.unit
            def ev(hf):
                def fval(a):
                    return sum((K.convert(c)*alpha**j for (j,),c in a.items()), K.zero)
                return fval(hf.numer)/fval(hf.denom)
            def cp(p0):
                return Q.from_dict({(i,):ev(a) for (i,),a in p0.items()})
            pd=cp(U)
            sf1,sr1,hh=ev(sf),ev(sr),ev(h)
            pd=pd.exquo((v-sf1)*(v-sr1))
            rem=pd.gcd(cp(rk))
            print(" fourth fibre",f.degree(),"raw fourth gcd",rem.degree(),flush=True)
            for z in (v-sf1,v-sr1,v+hh,v-hh,cp(g)):
                while rem.degree()>0:
                    dd=rem.gcd(z)
                    if dd.degree()==0:
                        break
                    rem=rem.exquo(dd)
            print(" retained fourth gcd",rem.degree(),flush=True)
            assert rem.degree()==0
