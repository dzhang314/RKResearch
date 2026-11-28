"""Finite exact clock replay for both three-prefix monomial terminal degrees."""
import sympy as S
from flint import nmod_poly
from fractions import Fraction
import argparse
ap=argparse.ArgumentParser()
ap.add_argument('--prime',type=int,default=103)
ap.add_argument('--d',type=int,choices=[1,3],action='append')
args=ap.parse_args()
X,z,t,u,v,w=S.symbols('X z t u v w')
J4=lambda t:42*t**4-84*t**3+56*t*t-14*t+1
J5=lambda t:(2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)
def projection(d):
    old=X**3+(t*X if d==1 else t*X**2)+u
    raw=S.Poly(132*old*(X**2+v*X+w)-J5(X)-z*J4(X),X).all_coeffs()
    gb=S.groebner(raw,t,u,v,w,z,domain=S.QQ,method="buchberger")
    gs=[p.as_expr() for p in gb.polys]
    assert len(gs)==5
    D=S.Poly(gs[-1],z,domain=S.QQ).monic(); assert D.degree()==6
    co=[]
    for leader,h in zip([t,u,v,w],gs):
        a=S.expand(leader-h)
        assert a.free_symbols<=set([z])
        co.append(a)
    # The coefficient recovery really gives the same Jacobi hull.
    assert all(S.Poly(k.subs(dict(zip([t,u,v,w],co))),z,domain=S.QQ).rem(D).is_zero for k in raw)
    return D,co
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

def run(p,deg):
    assert S.isprime(p) and p>11
    def rr(t):
        t=S.Rational(t)
        return int(t.p)*pow(int(t.q),-1,p)%p
    def nmp(t):
        if not isinstance(t,S.Poly):t=S.Poly(t,z,domain=S.QQ)
        return nmod_poly([rr(t.nth(i)) for i in range(t.degree()+1)] if not t.is_zero else [],p)
    D,co=projection(deg)
    mod=nmp(D)
    assert mod.degree()==6 and mod[6]==1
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
    t0,u0,v0,w0=[pea(q) for q in co]
    Sh=[u0,t0 if deg==1 else E(0),E(0) if deg==1 else t0,E(1)]
    Old=Ext(Sh[:3],E); ob=Old.c; x=Old.gen(); x.inv()
    def ev(c,t,k):
        a=k(0)
        for v in reversed(c):a=a*t+k(v)
        return a
    def so(t,k):return ev(Sh,t,k)
    def R(t,k):return t*so(t,k)
    def I(t,k):return sum(k(Sh[i])*t**(i+2)/(i+2) for i in range(4))
    def J(t,k):return sum(k(Sh[i])*t**(i+3)/(i+3) for i in range(4))
    kam=(-I(x,ob)/x**deg).v
    ac=(J4(x)/x**deg).v
    oc=(-J(x,ob)/x**(deg+1)).v
    assert kam[0]==0
    def K(t,k):return ev(kam,t,k)
    def A(t,k):return t*ev(ac,t,k)
    def O0(t,k):return t*ev(oc,t,k)
    def H(t):return t*J4(t)
    fac=(deg+2)*(deg+3)
    Fourth=Ext([w0,v0],E); Q=Fourth.c; b=Fourth.gen(); a=-Q(v0)-b
    (a-b).inv(); R(a,Q).inv(); R(b,Q).inv(); b.inv(); a.inv()
    def norm(x,n):
        for _ in range(n):x=x.norm()
        return x
    # Terminal ghost followed immediately by the actual fourth b.
    D0=H(b)-A(b,Q)*b**deg
    D0.inv()
    gb=(b*R(b,Q)/(deg+2)-I(b,Q))/K(b,Q)
    ub=gb-b**deg
    Db=H(b)-A(b,Q)*gb
    ub.inv(); Db.inv()
    delta=b**3*ub/(fac*Db)
    eps=((b*b*R(b,Q))/(deg+2)-J(b,Q)-O0(b,Q)*gb)/Db
    def om(t,k):return O0(t,k)-k(eps)*A(t,k)
    Pr=poly_ring(Q); q=Pr._c; rr=Pr([Q(0),Q(1)])
    def pol_eval(co,t):
        a=q(co[-1])
        for c in reversed(co[:-1]):a=a*t+c
        return a
    Kr=pol_eval(kam,rr); Ar=rr*pol_eval(ac,rr); Om=rr*pol_eval(oc,rr)-q(eps)*Ar
    f0=Om-q(b)*Kr
    f1=rr**3*q(Fraction(1,fac))+q(b*ub/R(b,Q))*(q(b)-rr)*Kr+q(delta)*Ar
    assert f0.l[0]==0 and f1.l[0]==0
    assert len(f0.l)==4 and len(f1.l)==4 # before dividing the genuine factor X
    f0.l[-1].inv()
    Chal=Ext([j/f0.l[-1] for j in f0.l[1:-1]],Q)
    norm(ev(f1.l[1:],Chal.gen(),Chal.c),2).inv()
    print('Terminal ghost, fourth, second ghost: the two quadratics are incompatible.')
    # Adjacent fifth before another ghost: two undivided true quadratics.
    gamma=Pr([Q(0),Q(1)])
    U=gamma-a**deg
    D=gamma*om(a,Q)+eps*H(a)
    h0=gamma*K(a,Q)+I(a,Q)
    h1=D+J(a,Q)
    da=(h1-q(b)*h0)*q(((a-b)*R(a,Q)).inv())
    tap=(h0-da*R(a,Q))*q(R(b,Q).inv())
    f0=q(a)*(da-q(a/(deg+2)))*U+q(b*ub)*tap
    f1=tap*(b*b*ub)+q(a*a)*da*U-q(a**3/(deg+3))*U-q(delta)*(q(H(a))-gamma*A(a,Q))
    assert len(f0.l)==3 and len(f1.l)==3
    f0.l[-1].inv()
    Cha=Ext([j/f0.l[-1] for j in f0.l[:-1]],Q)
    norm(f1.ev(Cha.gen(),Cha.c),2).inv()
    print('Terminal ghost, fourth, fifth: the two genuine quadratic pure rows are incompatible.')

    # A different second ghost before the fourth can only use K0's second root.
    r=Q(-kam[1]/kam[2])
    r.inv(); A(r,Q).inv()
    assert K(r,Q)==0
    delta=-r**3/(fac*A(r,Q))
    eps=O0(r,Q)/A(r,Q)
    da=(gamma*K(b,Q)+I(b,Q))*q(R(b,Q).inv())
    f0=da*(b*R(b,Q))-J(b,Q)-gamma*(O0(b,Q)-eps*A(b,Q))-eps*H(b)
    assert len(f0.l)==2
    f0.l[-1].inv()
    gB=-f0.l[0]/f0.l[1]
    Db=da.ev(gB,Q); ub=gB-b**deg
    tap=b*(b/(deg+2)-Db)*ub/r
    f1=r*r*tap+b*b*Db*ub-b**3*ub/(deg+3)-delta*(H(b)-A(b,Q)*gB)
    f1.inv()
    print('Terminal ghost, second ghost, fourth: the exact affine shadow contradicts the next paid primitive.')

for d in args.d or [1,3]:
    print('Monomial degree',d,'over the full monic sextic and both ordered complement roles at',args.prime)
    run(args.prime,d)
