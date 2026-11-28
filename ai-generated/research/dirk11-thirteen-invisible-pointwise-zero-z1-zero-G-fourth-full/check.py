"""Stable finite-free exclusions for all zero-G fourth chronological branches."""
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
D=src['D2']
aa,bb=src['a'],src['b']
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
    a0=v0
    s2=coeff[3]+a0; s1=coeff[2]+a0*s2; s0=coeff[1]+a0*s1
    Sh=[s0,s1,s2,E(1)]
    assert coeff[0]==-a0*s0 and 1*E(1)/5+s2/4+s1/3+s0/2==0
    Old=Ext(Sh[:3],E); t=Old.gen()
    P(t).inv()
    bB=(IP(t)/P(t)).v; cC=(IIP(t)/P(t)).v
    assert bB[2]==0
    bB=bB[:2]
    def B(t,k):return ev(bB,t,k)
    def C(t,k):return ev(cC,t,k)
    def So(t,k):return ev(Sh,t,k)
    def R0(t,k):return t*So(t,k)
    def J(t,k):return sum(k(Sh[i])*t**(i+3)/(i+3) for i in range(4))
    def M(t):return t**6/6-6*t**5/25+3*t**4/40
    JK=J(E(1),E); JK.inv()
    sig=-M(E(1))/JK
    rho=R0(E(1),E)/(-P(E(1))); rho.inv()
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

    # The normalized anchor b=1 has first live V, G=0, and zero diagonal.
    # Test each degree-preserving projection with the full finite-free basis.
    def Fquad(a,k):
        ba,ca,ua,ia,ja=B(a,k),C(a,k),P(a),IP(a),IIP(a)
        v0=ja*(ia+(a-1)*ua)-(a-1)*ia**2
        v1=-ja*(ba+a-1)-ca*(ia+(a-1)*ua)+2*(a-1)*ba*ia
        v2=ca*(ba+a-1)-(a-1)*ba**2
        return [v0,v1,v2]
    def evp(co,PX,ctor):
        x=ctor(co[-1])
        for c in reversed(co[:-1]):x=x*PX+c
        return x
    def pquot1(l,root):
        x=l[:]
        for i in range(len(l)-1,0,-1):x[i-1]+=x[i]*root
        assert x[0]==0
        return x[1:]
    v=Fquad(a0,E)
    Fe=Ext([x/v[-1] for x in v[:-1]],E); L=Fe.c; ga=Fe.gen(); a=L(a0)
    ua=ga-P(a); gg=ga*B(a,L)-IP(a); jj=ga*C(a,L)-IIP(a); da=jj/gg
    ga.inv(); So(a,L).inv()
    ea=L(rho)*(gg-da*ua)+da*a*R0(a,L)-J(a,L)
    Ta=(gg+(a*a-1)*da*ua+M(a)-L(sig)*ea-ga*ev(T0,a,L))/(ga*So(a,L))
    Oa=(ea+L(hc)*Hcal(a,L)-ga*ev(O0,a,L))/(ga*So(a,L))
    PX=poly_ring(L); c=PX._c; r=PX([L(0),L(1)])
    br=evp(bB,r,c); cr=evp(cC,r,c); sr=evp(Sh,r,c)
    om=evp(O0,r,c)+c(Oa)*sr; tr=evp(T0,r,c)+c(Ta)*sr
    lr=L(rho); br1=a*R0(a,L)-lr*ua
    denom=-c(gg*lr)-br*br1
    tu=-c(lr)*cr-br*(om-c(lr)*br)
    du=c(gg)*(om-c(lr)*br)-cr*br1
    eq0=(cr-(r-1)*br)*denom-c((1-a)*ua)*tu+(r-1)*du
    eq1=(br-tr-c(sig)*om)*denom+c((a*a-1)*ua)*tu+(r*r-1)*du
    assert len(eq0.l)==5 and len(eq1.l)==6
    eq0.l[-1].inv()
    K=Ext([q/eq0.l[-1] for q in eq0.l[:-1]],L)
    norm(eq1.ev(K.gen(),K.c),2).inv()
    print('a then first ghost: the undivided degree-4/5 row polynomials are incompatible.')
    # First ghost r is before actual a in both other chronologies.
    PX=poly_ring(E); c=PX._c; xx=PX([E(0),E(1)])
    br=evp(bB,xx,c); cr=evp(cC,xx,c)
    W=cr*(br+xx-1)-(xx-1)*br**2
    assert len(W.l)==4
    W.l[-1].inv()
    Fa=Ext([v/W.l[-1] for v in W.l[:-1]],E); L=Fa.c; r=Fa.gen(); a=L(a0)
    delta=C(r,L)/B(r,L); Br=B(r,L)
    Ome=(Br-delta)*L(rho)
    Tr=Br+(r*r-1)*delta-L(sig)*Ome
    TT=(Tr-ev(T0,r,L))/So(r,L); OO=(Ome-ev(O0,r,L))/So(r,L)
    def T(j,k):return ev(T0,j,k)+k(TT)*So(j,k)
    def O(j,k):return ev(O0,j,k)+k(OO)*So(j,k)

    # A next, both independent genuinely marked pure rows.
    PX=poly_ring(L); c=PX._c; g=PX([L(0),L(1)])
    u=g-P(a); gg=g*B(a,L)-IP(a); jj=g*C(a,L)-IIP(a)
    Dn=c((a-1)*Br)*u+c(1-r)*gg
    Ln=c((a-1)*Br)*gg+c(1-r)*jj-c(Br)*jj
    t1=jj*Dn-Ln*gg
    ea=g*O(a,L)-L(hc)*Hcal(a,L)
    x0=(c(rho)*gg-J(a,L)-ea)*c(Br)*Dn-c(rho)*t1+c(Br)*Ln*(c(a*R0(a,L))-c(rho)*u)
    x1=(gg+M(a)-g*T(a,L)-c(sig)*ea)*c(Br)*Dn+c(r*r-1)*t1+c((a*a-1)*Br)*Ln*u
    assert len(x0.l)==3 and len(x1.l)==3
    x0.l[-1].inv()
    W0=Ext([v/x0.l[-1] for v in x0.l[:-1]],L)
    norm(x1.ev(W0.gen(),W0.c),2).inv()
    print('First ghost then a: the two genuine quadratic pure rows are incompatible.')
    # Another ghost s immediately, arbitrary and distinct from r.
    sx=PX([L(0),L(1)])
    Bs=evp(bB,sx,c); Cs=evp(cC,sx,c); Ss=evp(Sh,sx,c)
    OmS=evp(O0,sx,c)+c(OO)*Ss
    TS=evp(T0,sx,c)+c(TT)*Ss
    np=OmS*c(L(rho).inv())
    # After a symbolic first (s-r) factor, both residuals also vanish
    # at s=r by the real first-ghost primitive equations. Degree caps are
    # literal and do not use dropping a reduced leading coefficient.
    v0=(1+c(bB[1]))*Cs-Bs**2+c(B(L(1),L))*np
    v1=sx*sx*Bs-TS-c(sig)*OmS-(sx+r)*Cs+c(r-1)*(sx-1)*np
    assert len(v0.l)==4 and len(v1.l)==5
    f0,f1=map(lambda p:pquot1(p.l,r),[v0,v1])
    f0[-1].inv()
    R=Ext([i/f0[-1] for i in f0[:-1]],L)
    norm(ev(f1,R.gen(),R.c),2).inv()
    print('Two ghosts before a: after two exact same-number factors, the reduced quadratic/cubic are incompatible.')

if __name__=='__main__':
    print(f'Exact monic zero-G clock and all chronological roles at {args.prime}.')
    run(args.prime)
