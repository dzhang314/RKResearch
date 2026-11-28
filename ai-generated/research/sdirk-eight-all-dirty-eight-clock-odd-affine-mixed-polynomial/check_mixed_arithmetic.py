#!/usr/bin/env python3
"""Opposite D endpoints, mixed counts, constant M, true rear arithmetic."""
from sympy import Poly, QQ
from flint import fmpq_poly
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
    assert p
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

sigma=(h*h-3*m*m/5)/L4(h)
R=6*m*m/7+1/sigma-h*h
pot=t*(t*t-R)
d=kap(2*h)/2
J=-2*L4(h)/d
base=(m,h,L4(h),h*h-3*m*m/5,d)
def C(v):
    return 4*v**3-12*v*v+3*v+2
assert not (q(h)*den(h)+kap(h)*C(h))

def tr(A):
    a0,a2=A.get((0,),Z),A.get((2,),Z)
    return ((10-5*m/3)*sigma*a2+(10-10*m/9)*sigma*a0/(m*m)
             -35*((6-m)*a0+m*m*(6-5*m/3)*a2)/(12*m**4))

def clear(p,guards):
    D=HR.one
    for q0 in p.values():
        assert strip(q0.denom,guards).degree()==0
        D=D.lcm(q0.denom)
    coeff=[HR.zero]*(p.degree()+1)
    for (i,),q0 in p.items():
        coeff[i]=q0.numer*D.exquo(q0.denom)
    return [fmpq_poly([a.get((i,),QQ.zero) for i in range(a.degree()+1)] if a else [])
            for a in coeff]
def exact_sym(p):
    return HR.from_dict({(i,):QQ.convert(p[i]) for i in range(len(p)) if p[i]})
def prem(g,f):
    c=f[-1]
    g=g.copy()
    while len(g)>=len(f):
        l=len(g)-len(f)
        b=g[-1]
        g=[c*x for x in g]
        for j,y in enumerate(f):
            g[l+j]-=b*y
        assert not g[-1]
        g.pop()
        while g and not g[-1]:
            g.pop()
    return g+[fmpq_poly()]*(len(f)-1-len(g))
def norm(g,f):
    a,b,c=(prem([fmpq_poly()]*i+g,f) for i in range(3))
    return exact_sym(a[0]*(b[1]*c[2]-b[2]*c[1])
                    -a[1]*(b[0]*c[2]-b[2]*c[0])
                    +a[2]*(b[0]*c[1]-b[1]*c[0]))

for star in (False,True):
    if star:
        s,g,fg=2-3*h,d,(2*h-1,2*h-2)
    else:
        u=2*h
        s,g,fg=3*h,q(u)/2,(3*u-2,den(u),q(u))
    K=g/at(pot,s)
    G=K*pot
    A0=interp((-h,h,s),(-J/2,-J*d,-J*g))
    A1=interp((-h,h,s),(2*L4(h),-J/2,L4(s)/g))
    T0,T1=tr(A0),tr(A1)
    front=(*base,*fg,s,s-h,s+h,at(pot,s),K)
    safe(front,(*front,sigma,R,K,*A0.values(),*A1.values(),T0,T1))
    rank=strip(T0.numer.gcd(T1.numer),front)
    print("front star",star,"trace-rank-loss",rank.degree(),flush=True)
    assert rank.degree()==0
    guard=(*front,T0,T1,2*d*T1+T0)
    # Unique nonzero lambda = -T0/T1.
    v=t
    y1,y2=h-v,h-2*v
    P1=2*T1*at(G,y1)+T0*kap(v)
    P2=2*T1*at(G,y2)*den(v)-T0*kap(v)*C(v)
    f=clear(P1,guard)
    assert len(f)==4 and strip(exact_sym(f[-1]),guard).degree()==0
    U=-T0*L4(t)-(T1*A0-T0*A1)*G-J*T1*G**2
    Un=U.exquo(t-s)
    assert Un.degree()==5
    eqs=(P2,at(Un,y1),at(Un,y2))
    ret=None
    for eq in eqs:
        a=norm(clear(eq,guard),f)
        b=strip(a,guard)
        ret=b if ret is None else ret.gcd(b)
        print(" raw / guarded / common",a.degree(),b.degree(),ret.degree(),flush=True)
    back=(v,3*v-2,den(v),kap(v),C(v),
          *(y-x for y in (y1,y2) for x in (-h,h,s)),at(G,y1),at(G,y2))
    safe(guard,(*(a0 for p in back for a0 in PR(p).values()),))
    for a0,_ in ret.factor_list()[1]:
        K=QQ.alg_field_from_poly(Poly(a0.as_expr()))
        Q,w=ring("w",K)
        eta=K.unit
        def conv(e):
            def ev(p):
                return sum((K.convert(c)*eta**i for (i,),c in p.items()),K.zero)
            den0=ev(e.denom)
            assert den0
            return ev(e.numer)/den0
        def cp(P):
            return Q.from_dict({(i,):conv(e) for (i,),e in PR(P).items()})
        vpoly=cp(P1)
        assert vpoly.degree()==3
        for eq in eqs:
            vpoly=vpoly.gcd(cp(eq))
        raw=vpoly.degree()
        filtered=[]
        for i,g in enumerate(back):
            while vpoly.degree()>0:
                d0=vpoly.gcd(cp(g))
                if d0.degree()==0:
                    break
                filtered.append((i,d0.degree()))
                vpoly=vpoly.exquo(d0)
        print(" exact fiber",a0.degree(),raw,vpoly.degree(),filtered,flush=True)
        assert vpoly.degree()==0
