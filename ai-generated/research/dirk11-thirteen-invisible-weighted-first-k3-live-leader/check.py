"""Whole D264 closure of the K3 affine-leader-loss subcase."""
from fractions import Fraction
from flint import nmod_poly, fmpq_poly, fmpq
import sympy as S
import argparse
from itertools import combinations
from pathlib import Path
A=argparse.ArgumentParser()
A.add_argument('--candidate',type=Path,default=Path(__file__).resolve().parent/'physical.txt')
args=A.parse_args()
X,z=S.symbols('X z')
J4=lambda t:42*t**4-84*t**3+56*t*t-14*t+1
J5=lambda t:(2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)
H,rem=S.div(J5(z*X)*J4(z)-J4(z*X)*J5(z),X-1,X)
assert rem==0
H=S.Poly(H,X)
assert S.expand(H.LC()-132*z**5*J4(z))==0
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

def run(prime,mod):
    assert S.isprime(prime) and prime>11
    class Base:
        def __init__(self,t):
            if isinstance(t,Base):self.n=t.n
            elif isinstance(t,nmod_poly):self.n=t%mod
            else:
                f=Fraction(t); self.n=nmod_poly([f.numerator*pow(f.denominator,-1,prime)%prime],prime)
        def __add__(self,t):return Base(self.n+Base(t).n)
        __radd__=__add__
        def __neg__(self):return Base(-self.n)
        def __sub__(self,t):return self+-Base(t)
        def __rsub__(self,t):return Base(t)+-self
        def __mul__(self,t):return Base(self.n*Base(t).n)
        __rmul__=__mul__
        def __pow__(self,k):
            a=Base(1);b=self
            while k:
                if k&1:a*=b
                b*=b;k//=2
            return a
        def __eq__(self,t):return self.n==Base(t).n
        def inv(self):
            g,h,k=self.n.xgcd(mod)
            if g!=1:raise ValueError('nonunit residue')
            u=Base(h);assert self*u==1
            return u
        def __truediv__(self,t):return self*Base(t).inv()
        def __rtruediv__(self,t):return Base(t)*self.inv()
    Z=Base(nmod_poly([0,1],prime)); Z.inv()
    def ev(cs,t,cast):
        a=cast(0)
        for v in reversed(cs):a=a*t+cast(v)
        return a
    def subz(f):
        g=S.Poly(f,z,domain=S.QQ)
        return ev([g.nth(j) for j in range(g.degree()+1)],Z,Base)
    c0=[subz(H.nth(i)) for i in range(5)]
    coeff=[v/c0[-1] for v in c0]
    def recover(T,H,cap,stage):
        n=cap; x=T.gen()
        rows=[(H*x**i).v for i in range(n)]
        for J in combinations(range(n),n-1):
            mat=[rows[i] for i in J]
            co=[(-1)**i*det([[v for k,v in enumerate(row) if k!=i] for row in mat]) for i in range(n)]
            if co[0]!=0:
                assert J==tuple(range(n-1))
                print('verified live old-filter cofactor',stage,'row indices',J,flush=True)
                return co[1]/co[0]
        raise ValueError('no rank-safe first cofactor for '+stage)
    Fifth=Ext(coeff[:4],Base); Q=Fifth.c; aa=Fifth.gen()
    sa2=Q(coeff[3])+aa; sa1=Q(coeff[2])+aa*sa2; sa0=Q(coeff[1])+aa*sa1
    assert Q(coeff[0])==-aa*sa0
    param=lambda s2,s1,s0:[-9*s0,(6*s1-9*s0)/2,(s1-3*s2-s0)/2]
    def assemble(s0,s1,s2,C):
        T4=[-s0,s0-s1,s1-s2,s2-1]
        W=Ext(T4,C);cw=W.c;x=W.gen()
        IR=x**5/5+cw(s2)*x**4/4+cw(s1)*x**3/3+cw(s0)*x*x/2
        JJ=x**6/6+cw(s2)*x**5/5+cw(s1)*x**4/4+cw(s0)*x**3/3
        hc=x*(42*(cw(C(Z))*x)**4-84*(cw(C(Z))*x)**3+56*(cw(C(Z))*x)**2-14*cw(C(Z))*x+1)
        Mat=list(zip((IR-JJ).v,hc.v,(x*hc).v))
        v=[(-1)**i*det(Mat[:i]+Mat[i+1:]) for i in range(4)]
        def cal(z):return sum(a*b for a,b in zip(v,z.v))
        return [cal(x**j) for j in range(8)],cal((1-x)*IR),cal(x*(IR-JJ))
    tab,vr,vd=assemble(sa0,sa1,sa2,Q)
    def v_t(p,Cast):
        mon=[Cast(0),p*p,p*(p+6),p+6]
        V=sum(mon[i]*Cast(tab[i+3])/((i+1)*(i+2)*(i+3)) for i in range(1,4))
        T=sum(mon[i]*Cast(tab[i+3]-tab[i+2])/((i+1)*(i+2)) for i in range(1,4))
        return V,T
    def lost(p,s2,s0,Cast):
        V,T=v_t(p,Cast); t=T-2*V
        L=p*p*(Cast(s2)-p)-(p+6)*Cast(s0)
        h=12*L;ell=3*L-p**3;mu=p*(p+6)*Cast(s0)
        c0=6*(p+1)*h
        c1=(5*p+6)*h-(18*p+30)*ell+(12*p+24)*mu
        c2=2*p*ell-(7*p+6)*mu-p*h
        c3=p*mu
        return c0*V**3+c1*t*V**2+c2*t**2*V+c3*t**3
    Pold=Ext(param(sa2,sa1,sa0),Q); pp=Pold.gen()
    d0=lost(pp,sa2,sa0,Pold.c)
    a0=recover(Fifth,d0.norm(),4,'fifth ordinary a')
    assert ev(coeff,a0,Base)==0 and ev(d0.norm().v,a0,Base)==0
    a0.inv();(a0-1).inv()
    s2=Base(coeff[3])+a0;s1=Base(coeff[2])+a0*s2;s0=Base(coeff[1])+a0*s1
    assert coeff[0]==-a0*s0
    tab,vr,vd=assemble(s0,s1,s2,Base)
    ph=param(s2,s1,s0)
    PP0=Ext(ph,Base); pr=PP0.gen()
    p0=recover(PP0,lost(pr,s2,s0,PP0.c),3,'weighted cubic p')
    assert ev(ph+[Base(1)],p0,Base)==0 and lost(p0,s2,s0,Base)==0
    E=Base
    p0.inv(); (p0+6).inv(); (2*p0+3).inv()
    u0=p0*p0/(p0+6)
    Sh=[s0,s1,s2,Base(1)]
    print('Necessary a and p full rank recovery checked.',flush=True)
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
    def P(t):return t*(t*t+t*p0+u0)
    def IP(t):return t**4/4+t**3*p0/3+t*t*u0/2
    def IIP(t):return t**5/20+t**4*p0/12+t**3*u0/6
    def M(t):return t**6/6+t**5*p0/5+t**4*u0/4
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
        zt=k(E(Z))*t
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
        return vv[1:]
    Pre=poly_ring(E); c=Pre._c
    r=Pre([E(0),E(1)])
    Br=pol_eval(bB,r,c); Cr=pol_eval(cC,r,c)
    F0=Cr*(Br+r-1)-(r-1)*Br**2
    assert len(F0.l)==4  # actual cubic cap
    V,T=v_t(p0,E);V.inv()
    tg=(T-2*V)/V
    (1-bB[1]*tg).inv()
    Q=E; rr=(1+bB[0]*tg)/(1-bB[1]*tg); aa=E(a0)
    assert ev(F0.l,rr,E)==0
    print('Actual first ghost uniquely recovered by affine loss with live V3 and inverse pole.',flush=True)
    Br=B(rr,Q); Cr=C(rr,Q)
    Br.inv(); Ai(rr,Q).inv()
    dr=Cr/Br
    ds=Ai(rr,Q)
    ep=(Oi(rr,Q)-K(rr,Q))/ds
    nu=(Ti(rr,Q)-(Br+(rr*rr-1)*dr))/ds

    py=[E(0),u0,p0,E(1)]
    I0,I1,I2=[sum(py[i]*tab[i+n+2]/((i+n+1)*(i+n+2)) for i in range(1,4)) for n in range(3)]
    Glead=O3-ep*A3
    Llead=T3-nu*A3
    dl=I1-rr*I0+(rr-1)*(Ub/rb)*vr
    assert dl==0
    E0=Glead*(-I2+rr*I1+(1-rr)*(Ub/rb)*vr)-(1-Llead)*vd
    coords=list(map(int,E0.n.coeffs()))
    assert coords==[45]
    print('Actual E0 at the lost-affine clock field is a nonzero constant:',coords,flush=True)

P=fmpq_poly([fmpq(x) for x in args.candidate.read_text().splitlines()])
assert P.degree()==264 and [(f.degree(),e) for f,e in P.factor()[1]]==[(264,1)]
P/=P.leading_coefficient()
prime=103;mod=nmod_poly([37,1],prime)
m=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,prime)%prime for c in P.coeffs()],prime)
assert m.degree()==264 and m.leading_coefficient()==1 and mod in [a for a,k in m.factor()[1]]
print('Good place of exact irreducible D264: prime 103, z+37.',flush=True)
run(prime,mod)
print('VERIFIED the exactly-three branch has nonzero actual affine leader.',flush=True)
