#!/usr/bin/env python3
"""Opposite D endpoints, one-D stars both ends, degree-one M."""
from sympy import QQ, Poly, cancel, symbols
from sympy.polys.fields import field
from sympy.polys.rings import ring

H,h=field("h",QQ)
HR=H.ring
PR,p=ring("p",H)
Z,O=H.zero,H.one
m=1+h
a=h-1
S=2*a
cm=6*m*m/7
c0=3*m**4/35
def L4(t):
    return t**4-cm*t*t+c0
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

# Independent rational identity check of the pairwise U solve.
hh,ss,cc,dd,pp,uu=symbols("H S C D p u")
qq=-hh*pp/(hh+2*pp)
gg=(uu+pp)/2
rr=-qq*gg/pp
a0=2*cc*(hh+pp)/(gg*hh)
a1=ss*pp*(dd+2*hh)/(gg*hh)
a2=dd*(hh+pp)/(gg*hh)
bb=(pp**2*(hh+dd)-cc*(hh+2*pp))/(gg**2*hh)
assert cancel(gg*(a1-ss*a2)+ss*(dd-2*pp))==0
assert cancel(rr*(a1+ss*a2)-ss*(dd-2*qq))==0
assert cancel(gg*(a0-pp*a2+bb*gg)-(pp**2-dd*pp+cc))==0
assert cancel(rr*(a0-qq*a2+bb*rr)-(qq**2-dd*qq+cc))==0

sigma=(h*h-3*m*m/5)/L4(h)
R=cm+1/sigma-h*h
P=R-S*S               # H in the prose
D=S*S-cm
u=2-a*a
g=(u+p)/2
dp0=P+2*p
q0=-P*p              # q=p_r=q0/dp0
L=P*(u+p)
Z0=u*P+(2*u-P)*p     # lambda=L/Z0, Z0=dp0*kappa_r
C0=2*c0*(P+p)        # C_i=(g*P)*a_i
C1=S*p*(D+2*P)
C2=D*(P+p)
Bsharp=p*p*(P+D)-c0*(P+2*p)
Td=(10-5*m/3)*sigma*(P+D)+(10-10*m/9)*sigma*(2*c0-h*h*P)/(m*m) \
      -35*((6-m)*2*c0+m*m*(6-5*m/3)*D)/(12*m**4)
Um=4*g*g*P*L4(h)-2*g*(C0-h*C1+h*h*C2)-Bsharp
Up=L4(h)*Z0*Z0-Z0*(C0+h*C1+h*h*C2)-P*Bsharp
guard_h=(m,h,S,L4(h),h*h-3*m*m/5,P)
guard_p=(p,dp0,u+p,Z0,L,P+p,p*p*S*S-R*(P+p)**2,
         a*a-p,a*a-p-1,dp0*a*a-q0,dp0*(a*a-1)-q0,
         *((x*x+S*x+p) for x in (-h,h)),
         *(dp0*(x*x-S*x)+q0 for x in (-h,h)),
         (q0-dp0*p)**2+2*S*S*(q0*dp0+p*dp0*dp0),
         Bsharp,Bsharp+4*L4(h)*g*g*P,P*Bsharp+L4(h)*Z0*Z0)
safe(guard_h,(*guard_h,Td,sigma,R,Um,Up,*guard_p))
f0=strip(Td.numer,guard_h)
print("paid h trace degree",f0.degree(),flush=True)
for f,_ in f0.factor_list()[1]:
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
    a,b=cp(Um),cp(Up)
    r=a.gcd(b)
    assert r,("both actual endpoint rows vanish identically",f)
    raw=r.degree()
    removed=[]
    for i,G in enumerate(guard_p):
        while r.degree()>0:
            j=r.gcd(cp(G))
            if j.degree()==0:
                break
            removed.append((i,j.degree()))
            r=r.exquo(j)
    print("exact h field",f.degree(),"endpoint rows",a.degree(),b.degree(),
              "raw gcd",raw,"retained",r.degree(),removed,flush=True)
    if r.degree():
        print("RETAINED",f.as_expr(),r,flush=True)
        raise AssertionError("needs actual fourth")
