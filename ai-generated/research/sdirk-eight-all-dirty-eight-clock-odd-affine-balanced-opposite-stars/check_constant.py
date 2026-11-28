#!/usr/bin/env python3
"""Opposite D endpoints, one-D stars at both ends, constant M."""
from sympy import QQ, Poly
from sympy.polys.fields import field
from sympy.polys.rings import ring

H,h=field("h",QQ)
HR=H.ring
PR,t=ring("t",H)
Z,O=H.zero,H.one
m=1+h
def L4(t):
    return t**4-t*t*(6*m*m/7)+3*m**4/35
def at(p,t):
    y=Z
    for j,a in p.items():
        y+=a if not j[0] else a*t**j[0]
    return y
def strip(p,guards):
    assert p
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

sigma=(h*h-3*m*m/5)/L4(h)
R=6*m*m/7+1/sigma-h*h
a=h-1
S=2*a
p=S*S-R
delta=a*a-p
k=2-delta
g=k/2
K=k/(2*S*p)
G=K*t*(t*t-R)
Af=-S*(S*S-2*p-6*m*m/7)/g
A=Af*t
B=4*L4(h)+2*h*Af
pf=t*t+S*t+p
pr=t*t-S*t+p
assert not ((G-g).rem(pf) or (G+g).rem(pr))
c0=p*p+p*(6*m*m/7-S*S)+3*m**4/35
constraint=c0-B*g*g
U= L4(t)-G*(A+B*G)
y=t+h
T=O/2+y-y*y/2
JT=y/2+y*y/2-y**3/6-O/6
Qa=-O/3+(k+4)*y/(3*k)
ks=1+2*t-t*t
js=t/2+t*t/2-t**3/6-O/6
assert not (2*js+ks/3-t*(ks+4)/3)
four=(Qa-1)*G-(JT-T)
def fourth(t,g):
    y=t+h
    tv=O/2+y-y*y/2
    jv=y/2+y*y/2-y**3/6-O/6
    qa=-O/3+(k+4)*y/(3*k)
    return (qa-1)*g-(jv-tv)

guards=(m,h,L4(h),h*h-3*m*m/5,S,p,delta,delta-1,k,B,B+4*L4(h),
         at(pf,h),at(pf,-h))
safe(guards,(*guards,sigma,R,K,G,Af,A,B,constraint,U,four,fourth(h,2*L4(h)/B)))
p0=strip(constraint.numer,guards)
print("paid h projection",p0.degree(),flush=True)
for f,_ in p0.factor_list()[1]:
    F=QQ.alg_field_from_poly(Poly(f.as_expr()))
    FR,y=ring("y",F)
    eta=F.unit
    def cv(hf):
        def ev(p0):
            return sum((F.convert(c)*eta**i for (i,),c in p0.items()),F.zero)
        den0=ev(hf.denom)
        assert den0
        return ev(hf.numer)/den0
    def cp(p0):
        return FR.from_dict({(i,):cv(e) for (i,),e in PR(p0).items()})
    # The literal stage-4 D at -h is independently forbidden by Qa(-h)=-1/3.
    assert cv(fourth(h,2*L4(h)/B)), ("opposite spare D can be fourth",f)
    assert cv(fourth(-h,-2*L4(h)/B)), ("front spare D can be fourth",f)
    nodal=cp(U).exquo(cp(pf)*cp(pr))
    assert nodal.degree()==2
    rem=nodal.gcd(cp(four))
    print("exact h field",f.degree(),"fourth S gcd degree",rem.degree(),flush=True)
    assert rem.degree()==0
