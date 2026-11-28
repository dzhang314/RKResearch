#!/usr/bin/env python3
"""F=0, balanced opposite doubled endpoints, exact quartic precondition."""
from norm_tools import *

m=1/(1+a)
df=1-m
dr=m-1
assert not (df-a*m)

def l4(t):
    return t**4-t*t*(6*m*m/7)+3*m**4/35

g=(o/2,kap(u)/2,-kap(u)*C(u)/(2*D0(u)))
xs=(df,df+u,df+2*u)
M=interp(xs[1:],[x/h for x,h in zip(xs[1:],g[1:])])
T=interp(xs,g)
A0=interp(xs,[l4(x)/h for x,h in zip(xs,g)])
phase=(u,3*u-2,D0(u),kap(u),C(u))
role=tuple(x-d for x in xs[1:] for d in (z,df,dr))
front=(*phase,*role,M[1],M[0])
fix=(4-m)*M[1]
def tr(A):
    return -35*((6-m)*A[0]+m*m*(6-5*m/3)*A[2])/(12*m**4)
E0,E1=fix+tr(A0),-tr(T)
safe(front,*front,*M,*T,*A0,E0,E1)
t=strip(E0.numer.gcd(E1.numer),front)
print("trace-rank-loss degree",t.degree(),flush=True)
assert t.degree()==0
regular=(*front,E0,E1)

def kn(x):
    a=UF(x)
    assert a.denom.degree()==0
    return KP.from_sym(a.numer.quo_ground(a.denom.LC))

def common(xs):
    d=UR.one
    for q in xs:
        assert strip(q.denom,regular).degree()==0
        d=d.lcm(q.denom)
    return (KP.from_sym(d), [KP.from_sym(q.numer*d.exquo(q.denom)) for q in xs])

class VP:
    """A polynomial in the rear gap with exact polynomial coefficients in u."""
    def __init__(self,c):
        if not isinstance(c,list):
            c=[c if isinstance(c,KP) else kn(c)]
        self.c=c.copy()
        while self.c and not self.c[-1]:
            self.c.pop()
    def __neg__(self):
        return VP([-a for a in self.c])
    def __add__(self,p):
        if not isinstance(p,VP):
            p=VP(p)
        q=self.c.copy()
        q.extend([KP()]*max(0,len(p.c)-len(q)))
        for i,r in enumerate(p.c):
            q[i]=q[i]+r
        return VP(q)
    __radd__=__add__
    def __sub__(self,p):
        return self+ -VP(p) if not isinstance(p,VP) else self+-p
    def __rsub__(self,p):
        return (-self)+p
    def __mul__(self,p):
        if not isinstance(p,VP):
            p=VP(p)
        if not self.c or not p.c:
            return VP([])
        a=[KP()]*(len(self.c)+len(p.c)-1)
        for i,b in enumerate(self.c):
            for j,c in enumerate(p.c):
                a[i+j]=a[i+j]+b*c
        return VP(a)
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        p=VP(1)
        for _ in range(n):
            p=p*self
        return p
    def at(self,y):
        q=VP(0)
        for c in reversed(self.c):
            q=q*y+c
        return q
    def div_lin(self,c):
        a=self.c.copy()
        b=[KP()]*(len(a)-1)
        for i in range(len(a)-1,0,-1):
            b[i-1]=a[i]
            a[i-1]=a[i-1]+c*a[i]
        assert not a[0]
        return VP(b)
    def dict(self):
        return VR.from_dict({(i,):UF(c.to_sym()) for i,c in enumerate(self.c) if c})

Md,Mc=common(M)
Ed,(e0,e1)=common((E0,E1))
Ad,Aall=common((*A0,*T))
Ag,Tg=VP(Aall[:3]),VP(Aall[3:])
Mg=VP(Mc)
V=VP([KP(),KP(1)])
x1,x2=kn(xs[1]),kn(xs[2])
y1,y2=VP(dr)-V,VP(dr)-2*V
M1,M2=Mg.at(y1),Mg.at(y2)
focus=(-y1*M2*C(V)-y2*M1*D0(V)).div_lin(KP())
f=focus.c
assert len(f)==5 and f[-1]
assert not (f[-1].to_sym()+6*Mc[1].to_sym())
assert strip(f[-1].to_sym(),regular).degree()==0
print("quartic guard-leading projection ready",flush=True)
# S is scaled by Ed*Ad*Md^2, introducing no off-guard zero.
Sv=(VP(e1*Ad)*l4(V)*Mg**2
    -(VP(e1)*Ag+VP(e0)*Tg)*V*Mg*Md+VP(e0*Ad*Md*Md)*V**2)
S4=Sv.div_lin(x1).div_lin(x2)
assert len(S4.c)==5
y0=2*y1*Md
z0=M1*kap(V)                         # lambda=y0/z0, both units on true rear S
terminal=(4*VP(e1*Ad)*l4(dr)*z0**2
          -2*(VP(e1)*Ag.at(VP(dr))+VP(e0)*Tg.at(VP(dr)))*y0*z0
          +VP(e0*Ad)*y0**2)
eqs=(S4.at(y1),S4.at(y2),terminal)
ret=None
for eq in eqs:
    n=norm(eq.c,f)
    print("raw norm degree",n.degree(),flush=True)
    w=strip(n,regular)
    print("guarded norm degree",w.degree(),flush=True)
    ret=w if ret is None else ret.gcd(w)
    print("retained projection degree",ret.degree(),flush=True)
assert ret is not None
rear_guards=(V,3*V-2,D0(V),kap(V),C(V),M1,M2,
    *(y-d for y in (y1,y2) for d in (z,df,dr,x1,x2)))
for p,_ in ret.factor_list()[1]:
    raw,valid,filtered=fiber(tuple(x.dict() for x in (focus,*eqs)), tuple(x.dict() for x in rear_guards),p)
    print("fiber",p.degree(),"raw",raw,"retained",valid,"removed guard(s)",filtered,flush=True)
    assert valid==0
