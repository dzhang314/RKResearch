"""Exact old-second-alias clock, divided cofactor and affine fourth replay."""
import argparse
from runpy import run_path
from pathlib import Path
import sympy as S
from fractions import Fraction
from flint import nmod_poly
p0=argparse.ArgumentParser()
p0.add_argument('--projection',type=Path,default=Path(__file__).resolve().parent.parent/'dirk11-thirteen-invisible-pointwise-zero-z1-no-early-finite'/'project.py')
p0.add_argument('--prime',type=int,default=103)
args=p0.parse_args()
src=run_path(str(args.projection))
X,z,u,H,J4,J5=[src[t] for t in ['X','z','u','H','J4','J5']]
D=src['D1']
rr=S.Poly(S.rem(H,src['m'],X),X,domain=S.QQ[z,u])
aa,bb=[S.Poly(rr.nth(i)/z**(i+1),u,domain=S.QQ[z]) for i in range(2)]
for n in [2,1]:
    aq,br=aa.pdiv(bb)
    assert br.degree()==n
    assert bb.LC()**(aa.degree()-bb.degree()+1)*aa==aq*bb+br
    cc,br=br.primitive()
    assert S.Poly(cc,z,domain=S.QQ).gcd(D).is_one
    aa,bb=bb,br
n0,n1=(S.Poly(bb.nth(i),z,domain=S.QQ).rem(D) for i in range(2))
# Projection of the paid fourth primitive through two actual ghost roots.
t,ell,mu=S.symbols('t ell mu')
mold=X**2+t*X-(5*t+3)/10
old=S.Poly((X-1)*mold,X)
s0,s1,s2=[old.nth(j) for j in range(3)]
IP_Rscaled=S.rem(S.integrate(X*old.as_expr(),(X,0,X))/X,old.as_expr(),X)
L,r=S.div(IP_Rscaled,X-1,X)
assert r==0
L=S.Poly(L,X)
lam=S.Rational(1,4)-ell
pScaled=lam*(s1*mu-(S.Rational(1,2)-ell)*s0)
F0=(S.Rational(1,3)-ell)*pScaled+mu**3-lam*s2*mu*mu
U=S.Poly(S.rem((ell*X-mu)*(mu*mu*X*X+pScaled*X+lam*s0*mu),mold,X),X)
F1=U.nth(0)*L.nth(1)-U.nth(1)*L.nth(0)
rho=S.Poly(S.resultant(F0,F1,ell),mu,t,domain=S.QQ)
rs=rho.factor_list()[1]
assert [(f.degree(mu),f.degree(t),n) for f,n in rs]==[(0,1,8),(1,0,1),(1,0,3),(2,4,1)]
for (f,n),g in zip(rs[:3],[5*t+3,mu+1,mu]):assert f.monic()==S.Poly(g,mu,t,domain=S.QQ).monic()
FR=rs[-1][0].as_expr()
qa,qb=S.cancel(F0.subs(mu,-1)/(ell+1)),S.cancel(F1.subs(mu,-1)/(ell+1)/(5*t+3)**2)
assert S.expand(80000*qb-240*qa-8*(5*t+3)*ell-30*t-2)==0
lbad=-(15*t+1)/(20*t+12)
assert S.cancel(240*qa.subs(ell,lbad)+10*(25*t*t+68*t+51)/(5*t+3))==0
# Explicit division-free polynomial combination yielding a linear ell row.
HL=[S.Poly(q,ell) for q in [ell*F0,F0,ell*F1,F1]]
M=S.Matrix([[q.nth(j) for j in [4,3,2]] for q in HL])
CF=[co*(-1)**j for j,co in enumerate([S.expand(M[[k for k in range(4) if k!=j],:].det()) for j in range(4)])]
Fell=S.Poly(S.expand(sum(c*q.as_expr() for c,q in zip(CF,HL))),ell)
assert Fell.degree()==1
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**j*e*det([[v for k,v in enumerate(row) if k!=j] for row in M[1:]])
               for j,e in enumerate(M[0]))

def Ext(conf,base):
    n=len(conf)
    class E:
        def __init__(self,v):self.v=v
        @staticmethod
        def c(t):return t if isinstance(t,E) else E([base(t)]+[base(0)]*(n-1))
        @staticmethod
        def gen():
            if n==1:return E.c(-conf[0])
            return E([base(0),base(1)]+[base(0)]*(n-2))
        def __add__(self,t):return E([a+b for a,b in zip(self.v,E.c(t).v)])
        __radd__=__add__
        def __neg__(self):return E([-a for a in self.v])
        def __sub__(self,t):return self+-E.c(t)
        def __rsub__(self,t):return E.c(t)+-self
        def __mul__(self,t):
            arr=[base(0)]*(2*n-1)
            for i,a in enumerate(self.v):
                for j,b in enumerate(E.c(t).v):arr[i+j]+=a*b
            for i in range(2*n-2,n-1,-1):
                for j in range(n):arr[i-n+j]-=arr[i]*conf[j]
            return E(arr[:n])
        __rmul__=__mul__
        def __pow__(self,k):
            aa=E.c(1);bb=self
            while k:
                if k%2:aa*=bb
                bb*=bb;k//=2
            return aa
        def __eq__(self,b):return self.v==E.c(b).v
        def norm(self):
            M=list(zip(*[(self*E.gen()**j).v for j in range(n)]))
            return det(M)
        def inv(self):
            if n==1:return E.c(self.v[0].inv())
            M=list(zip(*[(self*E.gen()**j).v for j in range(n)]))
            cof=[(-1)**j*det([[v for k,v in enumerate(row) if k!=j] for row in M[1:]]) for j in range(n)]
            d=sum(a*b for a,b in zip(cof,M[0])).inv()
            u=E([c*d for c in cof]);assert self*u==1
            return u
        def __truediv__(self,b):return self*E.c(b).inv()
        def __rtruediv__(self,b):return E.c(b)*self.inv()
    return E

def run(p):
    assert S.isprime(p) and p>11
    def rr(t):
        t=S.Rational(t)
        return int(t.p)*pow(int(t.q),-1,p)%p
    def nmp(t):
        if not isinstance(t,S.Poly):t=S.Poly(t,z,domain=S.QQ)
        return nmod_poly([rr(t.nth(i)) for i in range(t.degree()+1)] if not t.is_zero else [],p)
    mod=nmp(D)
    assert mod.degree()==24 and mod[24]==1
    class E:
        def __init__(self,t):
            if isinstance(t,E):self.q=t.q
            elif isinstance(t,nmod_poly):self.q=t%mod
            else:
                t=Fraction(t)
                self.q=nmod_poly([t.numerator*pow(t.denominator,-1,p)%p],p)
        def __add__(self,t):return E(self.q+E(t).q)
        __radd__=__add__
        def __neg__(self):return E(-self.q)
        def __sub__(self,t):return self+-E(t)
        def __rsub__(self,t):return E(t)+-self
        def __mul__(self,t):return E(self.q*E(t).q)
        __rmul__=__mul__
        def __pow__(self,k):
            aa=E(1);bb=self
            while k:
                if k%2:aa*=bb
                bb*=bb;k//=2
            return aa
        def __eq__(self,t):return self.q==E(t).q
        def inv(self):
            gg,g0,g1=self.q.xgcd(mod)
            assert gg==1, 'nonunit degree '+str(gg.degree())
            v=E(g0)
            assert self*v==1
            return v
        def __truediv__(self,t):return self*E(t).inv()
        def __rtruediv__(self,t):return E(t)*self.inv()
    def pea(t):return E(nmp(t))
    def ev(cs,t,cast):
        a=cast(0)
        for v in reversed(cs):a=a*t+cast(v)
        return a
    Z=E(nmod_poly([0,1],p))
    v0=-pea(n0)/pea(n1)
    coeff=[pea(S.Poly(H,X).nth(j))/pea(S.Poly(H,X).nth(4)) for j in range(5)]
    Z.inv()
    def P(t):return t*t*t-(6*t*t)/5+3*t/10
    def IP(t):return t*t*(t-1)*(5*t-3)/20
    def IIP(t):return t*t*t*(t-1)**2/20
    def poly_ring(Q):
        class Poly:
            def __init__(self,l):self.l=l
            @classmethod
            def _c(cls,a):
                if isinstance(a,cls):return a
                return cls([Q(a)])
            def __add__(self,b):
                a=self.l;b=self._c(b).l
                return Poly([(a[i] if i<len(a) else Q(0))+(b[i] if i<len(b) else Q(0)) for i in range(max(len(a),len(b)))])
            __radd__=__add__
            def __neg__(self):return Poly([-j for j in self.l])
            def __sub__(self,b):return self+-self._c(b)
            def __rsub__(self,b):return self._c(b)+-self
            def __mul__(self,b):
                b=self._c(b)
                out=[Q(0)]*(len(self.l)+len(b.l)-1)
                for i,x in enumerate(self.l):
                    for j,y in enumerate(b.l):out[i+j]+=x*y
                return Poly(out)
            __rmul__=__mul__
            def __pow__(self,k):
                out=self._c(1)
                for _ in range(k):out*=self
                return out
            def truncate(self):
                while len(self.l)>1 and self.l[-1]==0:self.l.pop()
                return self
            def ev(self,t,k):return ev(self.l,t,k)
        return Poly
    t0=v0; u0=-(5*t0+3)/10
    u0.inv()
    (25*t0*t0+68*t0+51).inv()
    c1=coeff[3]-t0; c0=coeff[2]-u0-t0*c1
    assert coeff[1]==t0*c0+u0*c1 and coeff[0]==u0*c0
    Sh=[-u0,u0-t0,t0-1,E(1)]
    qq=S.Poly(FR,mu,domain=S.QQ[t])
    def ect(f):
        g=S.Poly(f,t,domain=S.QQ)
        if g.is_zero:return E(0)
        return ev([E(rr(g.nth(i))) for i in range(g.degree()+1)],t0,E)
    hull=[ect(qq.nth(i)) for i in range(3)]
    hull[2].inv()
    Ma=Ext([j/hull[2] for j in hull[:2]],E); Q=Ma.c; amp=Ma.gen()
    amp.inv()
    def ect2(f):
        g=S.Poly(f,mu,domain=S.QQ[t])
        if g.is_zero:return Q(0)
        return ev([ect(g.nth(i)) for i in range(g.degree()+1)],amp,Q)
    el=-ect2(Fell.nth(0))/ect2(Fell.nth(1)); q=amp/el
    la=Q(1)/4-el
    q.inv(); (q-1).inv(); (el+1).inv(); la.inv()
    P1=la*(Q(Sh[1])*amp-(Q(1)/2-el)*Q(Sh[0]))/amp**2
    P0=la*Q(Sh[0])/amp
    def sm(x,k):return ev(Sh,x,k)
    def R0(x,k):return x*sm(x,k)
    def P(x,k):return x*(x*x+k(P1)*x+k(P0))
    def IP(x,k):return x*x*(x*x/4+k(P1)*x/3+k(P0)/2)
    def IIP(x,k):return x*x*x*(x*x/20+k(P1)*x/12+k(P0)/6)
    def M(x,k):return x**4*(x*x/6+k(P1)*x/5+k(P0)/4)
    def IR0(x,k):return sum(k(Sh[i])*x**(i+2)/(i+2) for i in range(4))
    def J(x,k):return sum(k(Sh[i])*x**(i+3)/(i+3) for i in range(4))
    def Hc(x,k):
        z0=k(Z)*x
        return x*(42*z0**4-84*z0**3+56*z0*z0-14*z0+1)
    sm(q,Q).inv()
    Old=Ext([Q(c) for c in Sh[:3]],Q); k=Old.c; x=Old.gen()
    px=P(x,k); px.inv()
    B=lambda x,k:k(el)*(x-k(q))
    pc=(IIP(x,k)/px).v
    C=lambda x,k:ev(pc,x,k)
    assert IP(x,k)==B(x,k)*px and C(q,Q)==0
    Br=B(Q(1),Q); dr=Br/(1+el)
    assert C(Q(1),Q)==dr*Br
    JK=J(Q(1),Q); hc=JK/Hc(Q(1),Q)
    sig=((q*q*Br+(1-q*q)*dr)*P(Q(1),Q)-M(Q(1),Q))/JK
    O0=((k(hc)*Hc(x,k)-J(x,k))/px).v
    T0=((M(x,k)+k(sig)*J(x,k))/px).v
    ou=-ev(O0,q,Q)/sm(q,Q); tu=-ev(T0,q,Q)/sm(q,Q)
    Br.inv()
    F=Ext([Q(c0),Q(c1)],Q); k=F.c; b=F.gen(); a=-k(Q(c1))-b
    (a-b).inv(); R0(b,k).inv(); b.inv()
    Ob=ev(O0,b,k)+k(ou)*sm(b,k); Tb=ev(T0,b,k)+k(tu)*sm(b,k)
    Poly=poly_ring(k); c=Poly._c
    gamma=Poly([k(0),k(1)])
    U=gamma-P(b,k); G=gamma*B(b,k)-IP(b,k); JJ=gamma*C(b,k)-IIP(b,k)
    er=gamma*Ob-Hc(b,k)*k(hc)
    d=(er+J(b,k))*c((b*R0(b,k)).inv())
    tap=(JJ-d*G)*c(Br.inv())
    F0=JJ-c(b-k(q))*(G-d*U)-c(k(q)-1)*tap
    F1=G*k(q*q)+c(1-k(q*q))*tap+c(b*b-k(q*q))*d*U+M(b,k)-gamma*Tb-c(sig)*er
    assert len(F0.l)==3 and F0.l[2]==0
    gc=-F0.l[0]/F0.l[1]
    m0=F1.ev(gc,k)
    m0.norm().norm().inv()
    print('Both complementary assignments: the exact affine fourth and paid next primitive are incompatible.')
if __name__=='__main__':
    print(f'Exact resultant (M+1) times quadratic after live guards at {args.prime}.')
    run(args.prime)
