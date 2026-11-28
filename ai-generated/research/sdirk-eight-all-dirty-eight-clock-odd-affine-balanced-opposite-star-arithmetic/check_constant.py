#!/usr/bin/env python3
"""Opposite doubled endpoints, star vs arithmetic, constant M."""
from sympy import QQ, Poly
from sympy.polys.fields import field
from sympy.polys.rings import ring
from flint import fmpq_poly

H,h=field("h",QQ)
HR=H.ring
PR,v=ring("v",H)
Z,O=H.zero,H.one
m=1+h
a=h-1
S=2*a
def L4(x):
    return x**4-x*x*(6*m*m/7)+3*m**4/35
def kap(v):
    return 1+2*v-v*v
def den(v):
    return -2+v+4*v*v-v**3
def C(v):
    return 4*v**3-12*v*v+3*v+2
def at(poly,x):
    return sum((a if i==0 else a*x**i for (i,),a in poly.items()), Z)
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

def clear(p,guards):
    p=PR(p)
    if not p:
        return []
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
    d=len(f)-1
    cols=[prem([fmpq_poly()]*i+g,f) for i in range(d)]
    A=[[col[i] for col in cols] for i in range(d)]
    sign=1
    last=fmpq_poly([1])
    for k in range(d-1):
        pos=next((j for j in range(k,d) if A[j][k]),None)
        if pos is None:
            return HR.zero
        if k!=pos:
            A[k],A[pos]=A[pos],A[k]
            sign=-sign
        pivot=A[k][k]
        for i in range(k+1,d):
            for j in range(k+1,d):
                x,r=divmod(pivot*A[i][j]-A[i][k]*A[k][j],last)
                assert not r
                A[i][j]=x
            A[i][k]=fmpq_poly()
        last=pivot
    return exact_sym(sign*A[-1][-1])

sigma=(h*h-3*m*m/5)/L4(h)
R=6*m*m/7+1/sigma-h*h
def N(x):
    return -sigma*x*(x*x-R)
p=S*S-R
delta=a*a-p
k=2-delta
g=k/2
K=k/(2*S*p)
G=K*v*(v*v-R)
Pf=v*v+S*v+p
assert not (G-g).rem(Pf)
Qa=L4(v).rem(Pf)/g
A0=Qa+(2*L4(h)-at(Qa,-h))*Pf/at(Pf,-h)
T=g+(O/2-g)*Pf/at(Pf,-h)
def trace(A):
    a0,a2=A.get((0,),Z),A.get((2,),Z)
    d1,d3=sigma*a0,sigma*a2
    return ((10-5*m/3)*d3+(10-10*m/9)*d1/(m*m)
           -35*((6-m)*a0+m*m*(6-5*m/3)*a2)/(12*m**4))
E0,E1=trace(A0),-trace(T)
base=(m,h,L4(h),h*h-3*m*m/5,S,p,delta,delta-1,k,at(Pf,-h),at(Pf,h))
safe(base,(*base,sigma,R,K,G,Pf,A0,T,E0,E1))
loss=strip(E0.numer.gcd(E1.numer),base)
print("trace rank-zero degree",loss.degree(),flush=True)
assert loss.degree()==0
guards=(*base,E0,E1,-E0+4*L4(h)*E1)
x,y=h-v,h-2*v
nx,ny=N(x),N(y)
focus=(den(v)*ny+C(v)*nx).exquo(v)
assert focus.degree()==5 and not (focus[(5,)]+4*sigma)
A=E1*A0+E0*T
Un=(E1*L4(v)-A*G+E0*G**2).exquo(Pf)
assert Un.degree()==4
Gx=at(G,x)
D=E1*L4(h)*kap(v)**2-at(A,h)*Gx*kap(v)+E0*Gx**2
eqs=(at(Un,x),at(Un,y),D)
f=clear(focus,guards)
assert strip(exact_sym(f[-1]),guards).degree()==0
r=None
for eq in eqs:
    p0=norm(clear(eq,guards),f)
    assert p0
    s0=strip(p0,guards)
    r=s0 if r is None else r.gcd(s0)
    print("raw norm",p0.degree(),"guarded norm",s0.degree(),"remaining",r.degree(),flush=True)
vg=(v,3*v-2,kap(v),den(v),C(v),nx,ny,
      *(s-t for s in (x,y) for t in (-h,h)),
      at(Pf,x),at(Pf,y),
      -E0*Gx**2+L4(h)*E1*kap(v)**2)
safe(guards,(*vg,focus,*eqs))
for f,_ in r.factor_list()[1]:
    F=QQ.alg_field_from_poly(Poly(f.as_expr()))
    QR,z=ring("z",F)
    eta=F.unit
    def cv(hf):
        def ev(p0):
            return sum((F.convert(c)*eta**i for (i,),c in p0.items()),F.zero)
        den0=ev(hf.denom)
        assert den0
        return ev(hf.numer)/den0
    def cp(P):
        return QR.from_dict({(i,):cv(e) for (i,),e in PR(P).items()})
    rr=cp(focus)
    for eq in eqs:
        rr=rr.gcd(cp(eq))
    raw=rr.degree()
    removed=[]
    for i,g in enumerate(vg):
        while rr.degree()>0:
            dd=rr.gcd(cp(g))
            if dd.degree()==0:
                break
            removed.append((i,dd.degree()))
            rr=rr.exquo(dd)
    print("exact fibre",f.degree(),"raw",raw,"retained",rr.degree(),removed,flush=True)
    if rr.degree():
        print("RETAINED",f.as_expr(),rr,flush=True)
        raise AssertionError("needs actual fourth")
