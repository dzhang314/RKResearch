"""Exact fixed-shape live-G repeated-root and constant-Psi exclusions."""
import sympy as S
from flint import nmod_poly
from fractions import Fraction
import argparse
A=argparse.ArgumentParser()
A.add_argument('--prime',type=int,default=103)
A.add_argument('--coeff',choices=['-2','-3/4'],default='-2')
args=A.parse_args()
p0=S.Rational(args.coeff)
u0=p0*p0/(p0+6)
clocks=24
X,z,u=S.symbols('X z u')
J4=lambda t:42*t**4-84*t**3+56*t*t-14*t+1
J5=lambda t:(2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)
assert S.Poly(J4(X),X).gcd(S.Poly(J5(X),X)).is_one
H,rr=S.div(J5(z*X)*J4(z)-J4(z*X)*J5(z),X-1,X)
assert rr==0
c,_=S.div(H,X-u,X)
p=S.Poly(c,X)
aa=S.Poly(H.subs(X,u)/z,u,domain=S.QQ[z])
bb=S.Poly(S.expand((2*p0**3*p.nth(3)-3*p0*p0*p.nth(2)+(p0*p0+6*p0)*p.nth(1)-(p0*p0+9*p0+18)*p.nth(0))/z),u,domain=S.QQ[z])
rr=S.Poly(S.resultant(aa,bb,u),z,domain=S.QQ)
fs=rr.factor_list()[1]
assert rr.degree()==56
assert [(q.degree(),e) for q,e in fs]==[(1,16),(4,4),(clocks,1)]
assert fs[0][0].monic()==S.Poly(z,z,domain=S.QQ)
assert fs[1][0].monic()==S.Poly(J4(z),z,domain=S.QQ).monic()
D24=fs[2][0].monic()
assert D24.is_irreducible
for n in [2,1]:
    aq,br=aa.pdiv(bb)
    assert br.degree()==n
    assert bb.LC()**(aa.degree()-bb.degree()+1)*aa==aq*bb+br
    cc,br=br.primitive()
    assert S.Poly(cc,z,domain=S.QQ).gcd(D24).is_one
    aa,bb=bb,br
n0,n1=(S.Poly(bb.nth(i),z,domain=S.QQ).rem(D24) for i in range(2))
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
    mod=nmp(D24)
    assert mod.degree()==clocks and mod[clocks]==1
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
            def ev(self,t,k):return ev(self.l,t,k)
        return Poly
    def norm(v,depth):
        for _ in range(depth):v=v.norm()
        return v
    pc0,uc0=E(rr(p0)),E(rr(u0))
    def P(t):return t*(t*t+t*pc0+uc0)
    def IP(t):return t**4/4+t**3*pc0/3+t*t*uc0/2
    def IIP(t):return t**5/20+t**4*pc0/12+t**3*uc0/6
    def M(t):return t**6/6+t**5*pc0/5+t**4*uc0/4
    a0=v0
    s2=coeff[3]+a0; s1=coeff[2]+a0*s2; s0=coeff[1]+a0*s1
    Sh=[s0,s1,s2,E(1)]
    assert coeff[0]==-a0*s0
    assert 2*pc0**3-3*s2*pc0**2+s1*(pc0**2+6*pc0)-s0*(pc0**2+9*pc0+18)==0
    Old=Ext(Sh[:3],E); t=Old.gen(); k=Old.c
    ps=P(t); ps.inv()
    bB=(IP(t)/ps).v; cC=(IIP(t)/ps).v
    assert bB[2]==0
    bB=bB[:2]
    def B(t,k):return ev(bB,t,k)
    def C(t,k):return ev(cC,t,k)
    def So(t,k):return ev(Sh,t,k)
    def R0(t,k):return t*So(t,k)
    def IR0(t,k):return sum(k(Sh[i])*t**(i+2)/(i+2) for i in range(4))
    def J(t,k):return sum(k(Sh[i])*t**(i+3)/(i+3) for i in range(4))
    def Hc(t,k):
        zt=k(Z)*t
        return t*(42*zt**4-84*zt**3+56*zt*zt-14*zt+1)
    b0=E(1); Ub=IP(b0)/B(b0,E)-P(b0); Ub.inv()
    Gb=Ub+P(b0); Gb.inv()

    K0=(-IR0(t,k)/ps).v
    def K(t,k):return ev(K0,t,k)
    assert K(b0,E)*Gb==-IR0(b0,E)
    rb=R0(b0,E); rb.inv()
    # Four actual pure samples pin each cubic modulo the same invisible D.
    A4=(Hc(t,k)/ps).v
    O4=(-J(t,k)/ps).v
    T4=(M(t)/ps).v
    A3=(Hc(b0,E)/Gb-ev(A4,b0,E))/So(b0,E)
    O3=(-J(b0,E)/Gb-ev(O4,b0,E))/So(b0,E)
    T3=(M(b0)/Gb-ev(T4,b0,E))/So(b0,E)
    def Ai(t,k):return ev(A4,t,k)+k(A3)*So(t,k)
    def Oi(t,k):return ev(O4,t,k)+k(O3)*So(t,k)
    def Ti(t,k):return ev(T4,t,k)+k(T3)*So(t,k)
    def pol_eval(co,x,c):
        p=c(co[-1])
        for z0 in reversed(co[:-1]):p=p*x+z0
        return p
    def p_div(vec,root):
        vv=vec[:]
        for i in range(len(vv)-1,0,-1):vv[i-1]+=vv[i]*root
        assert vv[0]==0
        return vv[1:]
    Pre=poly_ring(E); c=Pre._c
    r=Pre([E(0),E(1)])
    Br=pol_eval(bB,r,c); Cr=pol_eval(cC,r,c)
    F0=Cr*(Br+r-1)-(r-1)*Br**2
    assert len(F0.l)==4  # actual cubic cap
    F0.l[-1].inv()
    Ra=Ext([j/F0.l[-1] for j in F0.l[:-1]],E)
    Q=Ra.c; rr=Ra.gen(); aa=Q(a0)
    Br=B(rr,Q); Cr=C(rr,Q)
    Br.inv(); Ai(rr,Q).inv()
    dr=Cr/Br
    ds=Ai(rr,Q)
    ep=(Oi(rr,Q)-K(rr,Q))/ds
    nu=(Ti(rr,Q)-(Br+(rr*rr-1)*dr))/ds

    # Second later ghost before a, with arbitrary and distinct clock.
    PQ=poly_ring(Q); c=PQ._c
    s=PQ([Q(0),Q(1)])
    Cs=pol_eval(cC,s,c); Bs=pol_eval(bB,s,c); Ss=pol_eval(Sh,s,c)
    Os=pol_eval(O4,s,c)+c(O3)*Ss; Ts=pol_eval(T4,s,c)+c(T3)*Ss; As=pol_eval(A4,s,c)+c(A3)*Ss
    Ks=pol_eval(K0,s,c); pp0=Ks*c(Ub/rb)
    H0=Os-c(ep)*As-Ks
    H1=s*s*Bs-Ts+c(nu)*As-(s+rr)*Cs+c(rr-1)*(s-1)*pp0
    assert len(H0.l)==4 and len(H1.l)==4
    f0,f1=map(lambda p:p_div(p.l,rr),[H0,H1])
    f0[-1].inv()
    Sa=Ext([j/f0[-1] for j in f0[:-1]],Q); sz=Sa.gen()
    norm(ev(f1,sz,Sa.c),2).inv()
    print('Two ghosts after b before a: exact quadratics, with the same-number factor removed, are incompatible.')

    # Proper a immediately follows first later ghost r.
    gamma=PQ([Q(0),Q(1)])
    a=aa; G=gamma*B(a,Q)-IP(a); JJ=gamma*C(a,Q)-IIP(a); U=gamma-P(a)
    D=c(Hc(a,Q))-gamma*Ai(a,Q)
    h0=gamma*K(a,Q)+IR0(a,Q)
    h1=gamma*Oi(a,Q)+c(ep)*D+J(a,Q)
    da=(h1-h0)*c(((a-1)*R0(a,Q)).inv())
    pb=(h0-da*R0(a,Q))*c(Ub/rb)
    tr=(JJ-da*G)*c(Br.inv())
    f0=G-pb-tr-da*U
    f1=pb+c(rr*rr)*tr+c(a*a)*da*U+M(a)-gamma*Ti(a,Q)-c(nu)*D
    assert len(f0.l)==3 and len(f1.l)==3
    f0.l[-1].inv()
    Aa=Ext([j/f0.l[-1] for j in f0.l[:-1]],Q); ag=Aa.gen()
    norm(f1.ev(ag,Aa.c),2).inv()
    print('One ghost after b, then a: actual marked rows are incompatible.')
    # If a precedes first ghost, its actual adjacent state.
    Pre=poly_ring(E); c=Pre._c
    g=Pre([E(0),E(1)])
    a=a0; G=g*B(a,E)-IP(a); JJ=g*C(a,E)-IIP(a); U=g-P(a)
    F=JJ*(G+c(a-1)*U)-c(a-1)*G**2
    assert len(F.l)==3
    F.l[-1].inv()
    Af=Ext([q/F.l[-1] for q in F.l[:-1]],E); Q=Af.c; ga=Af.gen()
    a=Q(a0); g=G.ev(ga,Q); j=JJ.ev(ga,Q); u=U.ev(ga,Q); d=j/g
    DA=Hc(a,Q)-Ai(a,Q)*ga
    g.inv(); DA.inv()
    pp=(g-d*u)/Ub
    ep=(pp*Q(rb)+d*a*R0(a,Q)-J(a,Q)-Oi(a,Q)*ga)/DA
    nu=(g+(a*a-1)*d*u+M(a)-Ti(a,Q)*ga)/DA
    PK=poly_ring(Q); c=PK._c
    r=PK([Q(0),Q(1)])
    Cs=pol_eval(cC,r,c); Bs=pol_eval(bB,r,c); Ss=pol_eval(Sh,r,c)
    Os=pol_eval(O4,r,c)+c(O3)*Ss; Ts=pol_eval(T4,r,c)+c(T3)*Ss; As=pol_eval(A4,r,c)+c(A3)*Ss
    Ks=pol_eval(K0,r,c)
    ta=(Os-c(ep)*As-Ks)*c(((a-1)*R0(a,Q)).inv())
    pb=(Ks-ta*R0(a,Q))*c(Ub/rb)
    td=Bs-pb-ta*u
    f0=Cs-(r-1)*pb-(r-c(a))*ta*u
    f1=pb+c(a*a)*ta*u+r*r*td-Ts+c(nu)*As
    assert len(f0.l)==5 and len(f1.l)==6
    f0.l[-1].inv()
    Rb=Ext([q/f0.l[-1] for q in f0.l[:-1]],Q)
    norm(f1.ev(Rb.gen(),Rb.c),2).inv()
    print('Fifth immediately after b, then arbitrary ghost: the degree-four and degree-five rows are incompatible.')

if __name__=='__main__':
    print(f'Fixed p={p0}: exact degree-56 projection to irreducible D24 and full tower at {args.prime}.')
    run(args.prime)
