"""Exact replay over the full degree-24 old-alias clock tower at one good place."""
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
    # H divides into the two *other* paid old roles and both assignments
    # of the remaining fourth/fifth.
    v1=v0; v2=-(5*v1+3)/10
    c1=coeff[3]-v1; c0=coeff[2]-v2-v1*c1
    assert coeff[1]==v1*c0+v2*c1 and coeff[0]==v2*c0
    Sh=[-v2,v2-v1,v1-1,E(1)]
    Old=Ext(Sh[:3],E); t=Old.gen()
    P(t).inv()
    bB=(IP(t)/P(t)).v; cC=(IIP(t)/P(t)).v
    assert bB[2]==0
    bB=bB[:2] # B is known to be affine from the actual paid ingress
    def B(t,k):return ev(bB,t,k)
    def C(t,k):return ev(cC,t,k)
    def So(t,k):return ev(Sh,t,k)
    def R0(t,k):return t*So(t,k)
    def IR0(t,k):return sum(k(Sh[i])*t**(i+2)/(i+2) for i in range(4))
    def J(t,k):return sum(k(Sh[i])*t**(i+3)/(i+3) for i in range(4))
    def M(t):return t**6/6-6*t**5/25+3*t**4/40
    assert IR0(E(1),E)==0 and B(E(1),E)==0 and C(E(1),E)==0
    JK=J(E(1),E); JK.inv()
    sig=-M(E(1))/JK
    K=(-IR0(t,Old.c)/P(t)).v
    def K0(t,k):return ev(K,t,k)
    Fourth=Ext([c0,c1],E); F=Fourth.c; bb=Fourth.gen(); aa=-F(c1)-bb
    (bb-aa).inv(); bb.inv(); (bb-1).inv()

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
    def norm(v,depth):
        for _ in range(depth):v=v.norm()
        return v
    def Hcal(t,k):
        xx=k(Z)*t
        return t*(42*xx**4-84*xx**3+56*xx*xx-14*xx+1)
    hc=JK/Hcal(E(1),E)
    T0=((M(t)+Old.c(sig)*J(t,Old.c))/P(t)).v
    O0=((Old.c(hc)*Hcal(t,Old.c)-J(t,Old.c))/P(t)).v

    # Chronology one: both first ghosts precede the actual fourth b.
    r=F(-K[1]/K[2]-1)
    assert K0(r,F)==0
    (r-1).inv(); So(r,F).inv()
    Br=B(r,F); Cr=C(r,F); dr=Cr/Br
    O3=-ev(O0,r,F)/So(r,F)
    T3=(Br+(r*r-1)*dr-ev(T0,r,F))/So(r,F)
    OB=ev(O0,bb,F)+O3*So(bb,F)
    TB=ev(T0,bb,F)+T3*So(bb,F)
    PF=poly_ring(F); f=PF._c; gg=PF([F(0),F(1)])
    U=gg-P(bb); G=gg*B(bb,F)-IP(bb); JJ=gg*C(bb,F)-IIP(bb)
    e=gg*OB-Hcal(bb,F)*F(hc)
    diag=(e+J(bb,F))*f((bb*R0(bb,F)).inv())
    tap=(JJ-diag*G)*f(Br.inv())
    V0=JJ-f(bb-1)*(G-diag*U)-f(1-r)*tap
    V1=G+f(r*r-1)*tap+f(bb*bb-1)*diag*U+M(bb)-gg*TB-f(sig)*e
    # The apparent quadratic coefficient is identically zero in characteristic zero:
    # (b-1)+(1-r)B(b)/B(r)=0, since B is affine and B(1)=0.
    assert len(V0.l)==3 and V0.l[2]==0
    gamma=-V0.l[0]/V0.l[1]
    V1.ev(gamma,F).inv()
    print('Both first ghosts before b: exact affine tap and second weighted primitive contradict.')

    # Chronologies two and three: b is immediately after the first ghost.
    Ba=B(bb,F); Ca=C(bb,F); Ub=P(bb); Ib=IP(bb); Jb=IIP(bb)
    a0=Jb*(Ib+(bb-1)*Ub)-(bb-1)*Ib**2
    a1=-Jb*(Ba+bb-1)-Ca*(Ib+(bb-1)*Ub)+2*(bb-1)*Ba*Ib
    a2=Ca*(Ba+bb-1)-(bb-1)*Ba**2
    assert a0==3*bb**4*(bb-1)**4/400
    a0.inv(); a2.inv()
    Adj=Ext([a0/a2,a1/a2],F); Q=Adj.c; gam=Adj.gen()
    b=Q(bb); a=Q(aa)
    u=gam-Q(Ub); gb=gam*Q(Ba)-Q(Ib); jb=gam*Q(Ca)-Q(Jb)
    db=jb/gb
    gam.inv(); So(b,Q).inv()
    eb=db*b*R0(b,Q)-J(b,Q)
    T3=(gb+(b*b-1)*db*u+M(b)-Q(sig)*eb-gam*ev(T0,b,Q))/(gam*So(b,Q))
    O3=(eb+Q(hc)*Hcal(b,Q)-gam*ev(O0,b,Q))/(gam*So(b,Q))
    def T(t,k):return ev(T0,t,k)+k(T3)*So(t,k)
    def Om(t,k):return ev(O0,t,k)+k(O3)*So(t,k)

    # Chronology two: an arbitrary-number second ghost is between b and a.
    PQ=poly_ring(Q); q=PQ._c; r=PQ([Q(0),Q(1)])
    def peval(co,x):
        ret=q(co[-1])
        for c in reversed(co[:-1]):ret=ret*x+c
        return ret
    Br=peval(bB,r); Cr=peval(cC,r); Sr=peval(Sh,r)
    Tr=peval(T0,r)+q(T3)*Sr
    Omr=peval(O0,r)+q(O3)*Sr
    tap=Omr*q((b*R0(b,Q)).inv())
    diag=(r-1)*Br+q((1-b)*u)*tap-Cr
    V0=(r-1)*(Cr-tap*gb)-Br*diag
    V1=Br+q((b*b-1)*u)*tap-Tr-q(sig)*Omr+(r+1)*diag
    def divide_one(poly):
        coeff=poly.l[:]
        for i in range(len(coeff)-1,0,-1):coeff[i-1]+=coeff[i]
        assert coeff[0]==0
        return coeff[1:]
    f0,f1=map(divide_one,[V0,V1])
    assert len(f0)==4 and len(f1)==4, (len(f0),len(f1)) # analytic degree caps, before any modular trim
    f1[-1].inv()
    Mid=Ext([v/f1[-1] for v in f1[:-1]],Q); rr=Mid.gen()
    norm(ev(f0,rr,Mid.c),3).inv()
    print('Second ghost between b and a: exact arbitrary-number cubics are incompatible.')

    # Chronology three: a comes immediately after b, before the second ghost.
    gamma=PQ([Q(0),Q(1)])
    U=gamma-P(a); G=gamma*B(a,Q)-IP(a); JJ=gamma*C(a,Q)-IIP(a)
    Den=q((a-1)*gb)*U+q((1-b)*u)*G
    L=q((a-1)*gb)*G+q((1-b)*u)*JJ-q(gb)*JJ
    A0=G+M(a)-gamma*T(a,Q)+q(sig)*J(a,Q)
    A1=(b*b-1)*u-Q(sig)*b*R0(b,Q)
    A2=q(a*a-1)*U-q(sig)*a*R0(a,Q)
    Read=A0*q(gb)*Den+(JJ*Den-L*G)*A1+q(gb)*L*A2
    assert len(Read.l)==3
    Read.l[-1].inv()
    Fifth=Ext([co/Read.l[-1] for co in Read.l[:-1]],Q); v=Fifth.gen(); w=Fifth.c
    d=L.ev(v,w)/Den.ev(v,w)
    t=(JJ.ev(v,w)-d*G.ev(v,w))/w(gb)
    residual=t*w(b*R0(b,Q))+d*w(a*R0(a,Q))-w(J(a,Q))-v*w(Om(a,Q))+w(Q(hc)*Hcal(a,Q))
    norm(residual,3).inv()
    print('Both b and a before second ghost: exact geometry-independent pure E fifth contradiction.')

if __name__=='__main__':
    print(f'Exact monic normalized clock and all chronological roles at {args.prime}.')
    run(args.prime)
