#!/usr/bin/env python3
"""Opposite D endpoints, mixed (2,1), degree-one M, true one-D rear star."""
from sympy import QQ, Poly
from sympy.polys.fields import field
from sympy.polys.rings import ring

H,h=field("h",QQ)
HR=H.ring
PR,p=ring("p",H)
Z,O=H.zero,H.one
m=1+h
def L4(t):
    return t**4-t*t*(6*m*m/7)+3*m**4/35
def kap(v):
    return 1+2*v-v*v
def den(v):
    return -2+v+4*v*v-v**3
def q(v):
    return 1+4*v-4*v*v+4*v*v*(3*v-2)/den(v)
def strip(p,guards):
    if not p:
        return p
    for q in guards:
        while p.degree()>0:
            f=p.gcd(q.numer)
            if f.degree()==0:
                break
            p=p.exquo(f)
    return p.monic()
def safe(guards,terms):
    for t in terms:
        for x in PR(t).values():
            assert strip(x.denom,guards).degree()==0
def interp(xs,ys,C):
    p=[C(0)]*len(xs)
    for i,(x,z) in enumerate(zip(xs,ys)):
        r=[z]
        for j,y in enumerate(xs):
            if j==i:
                continue
            st=[C(0)]*(len(r)+1)
            iv=C(1)/(x-y)
            for k,w in enumerate(r):
                st[k]-=w*y*iv
                st[k+1]+=w*iv
            r=st
        p=[a+b for a,b in zip(p,r)]
    return p
def at(a,t,z=0):
    r=z
    for a0 in reversed(a):
        r=r*t+a0
    return r

sigma=(h*h-3*m*m/5)/L4(h)
R=6*m*m/7+1/sigma-h*h
def N(t):
    return -sigma*t*(t*t-R)
d=kap(2*h)/2
J=-2*L4(h)/d
a=h-1
S=2*a
base=(m,h,L4(h),h*h-3*m*m/5,d,S)

for front_star in (False,True):
    if front_star:
        s,g,fg=2-3*h,d,(2*h-1,2*h-2)
    else:
        u=2*h
        s,g,fg=3*h,q(u)/2,(3*u-2,den(u),q(u))
    Ls=N(s)/g
    guards=(*base,*fg,s-h,s+h,Ls)
    assert all(guards)
    # lambda*k = Lambda, k denotes normalized kappa(v).
    kappa=2-a*a+p
    M0=2*sigma*p*S
    M1=2*sigma*(R-S*S+p)
    La=(M0+s*M1)/Ls
    A0=interp((-h,h,s),(-J/2,-J*d,-J*g),H)
    A1=interp((-h,h,s),(2*L4(h),-J/2,L4(s)/g),H)
    A=[kappa*a+La*b for a,b in zip(A0,A1)]  # kappa * lambda * A2
    d1=-h*h*M1+sigma*A[0]
    d3=M1+sigma*A[2]
    T=(10-5*m/3)*d3+(10-10*m/9)*d1/(m*m) \
         -35*((6-m)*A[0]+m*m*(6-5*m/3)*A[2])/(12*m**4)
    U1=S*(S*S-2*p-6*m*m/7)-(A[1]+S*A[2])/2
    U0=p*p+p*(6*m*m/7-S*S)+3*m**4/35-(A[0]-p*A[2])/2-J*kappa*La/4
    hrows=[T,U1]
    guard_p=(kappa,a*a-p,a*a-p-1,M0,M1,M0*M0-R*M1*M1,
        La,2*d*kappa-La,2*d*La-kappa,
        *(x*x-S*x+p for x in (-h,h,s)),(R+p)**2-S*S*R)
    safe(guards,(*guards,Ls,M0,M1,La,*A,T,U1,U0,*guard_p))
    P0,P1=T.get((0,),Z),T.get((1,),Z)
    Q0,Q1=U1.get((0,),Z),U1.get((1,),Z)
    det=P0*Q1-P1*Q0
    assert det
    pro=strip(det.numer,guards)
    print("front star",front_star,"affine determinant degree",pro.degree(),flush=True)
    for f,_ in pro.factor_list()[1]:
        K=QQ.alg_field_from_poly(Poly(f.as_expr()))
        KR,z=ring("z",K)
        eta=K.unit
        def cv(hf):
            def ev(p0):
                return sum((K.convert(c)*eta**i for (i,),c in p0.items()),K.zero)
            den0=ev(hf.denom)
            assert den0
            return ev(hf.numer)/den0
        def cp(p0):
            return KR.from_dict({(i,):cv(e) for (i,),e in PR(p0).items()})
        rows=list(map(cp,(T,U1,U0)))
        rr=KR.zero
        for r in rows:
            if r:
                rr=rr.gcd(r) if rr else r
        if not rr:
            print("rank-zero + quadratic row zero",f.degree(),flush=True)
            raise AssertionError("genuine unconstrained p fiber")
        d0=rr.degree()
        for guard in guard_p:
            while rr.degree()>0:
                a0=rr.gcd(cp(guard))
                if a0.degree()==0:
                    break
                rr=rr.exquo(a0)
        print(" exact fiber",f.degree(),"row degrees",[r.degree() for r in rows],
              "raw",d0,"retained",rr.degree(),flush=True)
        assert rr.degree()==0
