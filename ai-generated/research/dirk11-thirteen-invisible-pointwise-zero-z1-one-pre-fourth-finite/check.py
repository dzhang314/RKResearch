"""One pre-fourth ghost: exact full monic driver/fourth projection."""
from fractions import Fraction
import sympy as S
import argparse
from pathlib import Path
from runpy import run_path
A=argparse.ArgumentParser()
A.add_argument('--prime',type=int,default=1009)
A.add_argument('--z',type=int)
A.add_argument('--projection',type=Path,default=Path(__file__).resolve().parent.parent/'dirk11-thirteen-invisible-pointwise-zero-z1-foreign-first-amplitude'/'project.py')
args=A.parse_args()
if args.z is None:args.z={1009:2,1013:3}[args.prime]
proj=run_path(str(args.projection))
du,dm,ds2,ds1,ds0=[proj[t] for t in ["ell","mu","s2","s1","s0"]]
F0,F1,Amp=[proj[t] for t in ["F0","F1","amp"]]
ell0,ell1=[S.Poly(F,du,domain=S.QQ[dm,ds2,ds1,ds0]) for F in [F0,F1]]
assert ell0.degree()==3 and ell1.degree()==6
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

def run(prime,z_value):
    assert S.isprime(prime) and prime>11
    class Base:
        def __init__(self,t):
            if isinstance(t,Base):self.n=t.n
            else:
                f=Fraction(t); self.n=f.numerator*pow(f.denominator,-1,prime)%prime
        def __add__(self,t):return Base(self.n+Base(t).n)
        __radd__=__add__
        def __neg__(self):return Base(-self.n)
        def __sub__(self,t):return self+-Base(t)
        def __rsub__(self,t):return Base(t)+-self
        def __mul__(self,t):return Base(self.n*Base(t).n)
        __rmul__=__mul__
        def __pow__(self,n):return Base(pow(self.n,n,prime))
        def __eq__(self,t):return self.n==Base(t).n
        def inv(self):return Base(pow(self.n,-1,prime))
        def __truediv__(self,t):return self*Base(t).inv()
        def __rtruediv__(self,t):return Base(t)*self.inv()
    Z=Base(z_value)
    Z.inv()
    def ev(cs,t,cast):
        a=cast(0)
        for v in reversed(cs):a=a*t+cast(v)
        return a
    coeff=[Base(H.nth(i).subs(z,z_value))/Base(H.nth(4).subs(z,z_value)) for i in range(5)]
    Fifth=Ext(coeff[:4],Base); Q=Fifth.c; a0=Fifth.gen()
    a0.inv(); (a0-1).inv()
    s2=Q(coeff[3])+a0; s1=Q(coeff[2])+a0*s2; s0=Q(coeff[1])+a0*s1
    assert Q(coeff[0])==-a0*s0
    s0.inv()
    def cp(f,k,var,vals):
        h=S.Poly(f,*var,domain=S.QQ)
        return sum(k(co)*mul([v**i for v,i in zip(vals,powers)],k) for powers,co in h.terms())
    def mul(ys,k):
        q=k(1)
        for y in ys:q*=y
        return q
    ap=S.Poly(Amp,dm,domain=S.QQ[ds2,ds1,ds0])
    aa=[cp(ap.nth(i),Q,[ds2,ds1,ds0],[s2,s1,s0]) for i in range(4)]
    aa[-1].inv()
    AmpF=Ext([j/aa[-1] for j in aa[:-1]],Q); E=AmpF.c; mm=AmpF.gen()
    mm.inv(); a0=E(a0)
    Sh=[E(s0),E(s1),E(s2),E(1)]
    cofs=[[cp(f.nth(i),E,[dm,ds2,ds1,ds0],[mm,Sh[2],Sh[1],Sh[0]]) for i in range(f.degree()+1)] for f in [ell0,ell1]]

    # 7 exact rows, degrees 7,...,2 and one low coefficient column.
    # Numerical determinants use Gaussian elimination only at the test place.
    def fast_det(rows):
        n=len(rows); rows=[r[:] for r in rows]; d=E(1)
        for i in range(n):
            for j in range(i,n):
                try: iv=rows[j][i].inv()
                except (ValueError,AssertionError,ZeroDivisionError):continue
                break
            else:
                raise ValueError('no common checked unit pivot')
            if j!=i:rows[i],rows[j]=rows[j],rows[i]; d=-d
            d*=rows[i][i]
            for j in range(i+1,n):
                q=rows[j][i]*iv
                for k in range(i+1,n):rows[j][k]-=q*rows[i][k]
        return d
    models=[(i,cofs[0]) for i in range(5)]+[(i,cofs[1]) for i in range(2)]
    def row_matrix(i):
        js=[7,6,5,4,3,2,i]
        return [[f[k-j] if 0<=k-j<len(f) else E(0) for k in js] for j,f in models]
    slope=-fast_det(row_matrix(0))/fast_det(row_matrix(1))
    slope.inv()
    l0=E(1)/4-slope; l0.inv()
    q=mm/slope; q.inv()
    assert ev(cofs[0],slope,E)==0 and ev(cofs[1],slope,E)==0
    p0=l0*(Sh[1]*mm-(E(1)/2-slope)*Sh[0])/mm**2
    u0=l0*Sh[0]/mm
    def P(t):return t*(t*t+t*p0+u0)
    def IP(t):return t**4/4+t**3*p0/3+t*t*u0/2
    def IIP(t):return t**5/20+t**4*p0/12+t**3*u0/6
    def M(t):return t**6/6+t**5*p0/5+t**4*u0/4
    def So(t,k):return ev(Sh,t,k)
    def IR0(t,k):return sum(k(Sh[i])*t**(i+2)/(i+2) for i in range(4))
    def J(t,k):return sum(k(Sh[i])*t**(i+3)/(i+3) for i in range(4))
    def Hc(t,k):
        zz=k(E(Z))*t
        return t*(42*zz**4-84*zz**3+56*zz**2-14*zz+1)
    def B(t,k):return k(slope)*(t-k(q))
    Old=Ext(Sh[:3],E); k=Old.c; t=Old.gen(); po=P(t); po.inv()
    bB=(IP(t)/po).v
    assert bB==[-mm,slope,E(0)]
    cC=(IIP(t)/po).v
    K0=(-IR0(t,k)/po).v
    def C(t,k):return ev(cC,t,k)
    def K(t,k):return ev(K0,t,k)
    assert C(q,E)==0 and K(q,E)==0
    So(q,E).inv()
    print('Exact 7-row affine slope, all first-ghost driver guards and cubic amplitudes live.',flush=True)

    def lc(poly,val):
        return (val-ev(poly,q,E))/So(q,E)
    Ao,Oo,To=(Hc(t,k)/po).v,(-J(t,k)/po).v,(M(t)/po).v
    al,ol,tl=[lc(c,E(0)) for c in [Ao,Oo,To]]
    def Ai(t,k):return ev(Ao,t,k)+k(al)*So(t,k)
    def Oi(t,k):return ev(Oo,t,k)+k(ol)*So(t,k)
    def Ti(t,k):return ev(To,t,k)+k(tl)*So(t,k)

    def poly_ring(k):
        class Poly:
            def __init__(self,l):self.l=l
            @classmethod
            def c(cls,a):
                return a if isinstance(a,cls) else cls([k(a)])
            def __add__(self,a):
                x,y=self.l,self.c(a).l
                return Poly([(x[i] if i<len(x) else k(0))+(y[i] if i<len(y) else k(0)) for i in range(max(len(x),len(y)))])
            __radd__=__add__
            def __neg__(self):return Poly([-e for e in self.l])
            def __sub__(self,a):return self+-self.c(a)
            def __rsub__(self,a):return self.c(a)+-self
            def __mul__(self,a):
                a=self.c(a)
                v=[k(0)]*(len(self.l)+len(a.l)-1)
                for i,x in enumerate(self.l):
                    for j,y in enumerate(a.l):v[i+j]+=x*y
                return Poly(v)
            __rmul__=__mul__
            def __pow__(self,n):
                w=self.c(1)
                for _ in range(n):w*=self
                return w
            def ev(self,t,k):return ev(self.l,t,k)
        return Poly
    def ev_poly(f,y,k):
        t=k(f[-1])
        for c in reversed(f[:-1]):t=t*y+k(c)
        return t
    def monic_after_known_root(f,root):
        v=f.l[:]
        for i in reversed(range(1,len(v))):v[i-1]+=v[i]*root
        assert v[0]==0
        return v[1:]
    b=E(1); Rb=So(b,E); Rb.inv()
    Ab,Ob,Tb,Hb=Ai(b,E),Oi(b,E),Ti(b,E),Hc(b,E)
    Jb,Ib,Kb=J(b,E),IR0(b,E),K(b,E)
    PP=poly_ring(E); c=PP.c; theta=PP([E(0),E(1)])
    ub=theta-P(b); gb=theta*B(b,E)-IP(b); jb=theta*C(b,E)-IIP(b)
    db=(c(Ib)+theta*Kb)*c(Rb.inv())
    true_b=jb-db*gb  # N²V: first q produces no earlier derivative.
    assert len(true_b.l)==3
    true_b.l[-1].inv()
    Bquad=Ext([x/true_b.l[-1] for x in true_b.l[:-1]],E)
    W=Bquad.c; gamma=Bquad.gen(); a=W(a0)
    ub=ub.ev(gamma,W); gb=gb.ev(gamma,W); db=db.ev(gamma,W)
    Db=W(Hb)-W(Ab)*gamma; Db.inv()
    eps=(db*W(Rb)-W(Jb)-W(Ob)*gamma)/Db
    nu=(W(q*q)*gb+(1-W(q*q))*db*ub+W(M(b))-W(Tb)*gamma)/Db
    print('Fourth marked quadratic and full pure calibrated coefficient live.',flush=True)

    # First q, fourth b, then next ghost r before fifth.
    PP=poly_ring(W); c=PP.c
    rr=PP([W(0),W(1)])
    Sx=ev_poly(Sh,rr,c)
    Ar=ev_poly(Ao,rr,c)+c(al)*Sx
    Or=ev_poly(Oo,rr,c)+c(ol)*Sx
    Tr=ev_poly(To,rr,c)+c(tl)*Sx
    Kr=ev_poly(K0,rr,c)
    Br=ev_poly(bB[:2],rr,c); Cr=ev_poly(cC,rr,c)
    p=Kr*c(ub/W(Rb))
    D=(rr-c(q))*Br+(c(q)-1)*p-Cr
    f0=Or-c(eps)*Ar-Kr
    f1=c(q*q)*Br+(1-c(q*q))*p+(rr+c(q))*D-Tr+c(nu)*Ar
    assert len(f0.l)==4 and len(f1.l)==4
    u,v=[monic_after_known_root(f,W(q)) for f in [f0,f1]]
    U0=Ext([v/u[-1] for v in u[:-1]],W)
    N0=ev(v,U0.gen(),U0.c)
    N0.inv()
    print('One first q then b then ghost r: genuine quadratic pair incompatible.',flush=True)

    # First q, fourth b, then fifth a before any further ghost.
    gamma_a=PP([W(0),W(1)])
    # Explicit cast through the old base, then fourth parameter algebra.
    aP=a*(a*a+a*W(p0)+W(u0))
    aI=a**4/4+a**3*W(p0)/3+a*a*W(u0)/2
    aII=a**5/20+a**4*W(p0)/12+a**3*W(u0)/6
    aM=a**6/6+a**5*W(p0)/5+a**4*W(u0)/4
    ga=gamma_a*B(a,W)-aI; ja=gamma_a*C(a,W)-aII; ua=gamma_a-aP
    La=a*So(a,W); La.inv()
    h0=gamma_a*K(a,W)+IR0(a,W)
    Da=c(Hc(a,W))-gamma_a*Ai(a,W)
    h1=gamma_a*Oi(a,W)+c(eps)*Da+J(a,W)
    da=(h1-h0)*c(((a-1)*La).inv())
    tb=(h0-da*La)*c(W(Rb).inv())
    f0=ja-tb*gb-da*ga
    f1=c(q*q)*ga+(1-c(q*q))*tb*ub+(c(a*a)-c(q*q))*da*ua+aM-gamma_a*Ti(a,W)-c(nu)*Da
    assert len(f0.l)==3 and len(f1.l)==3
    f0.l[-1].inv()
    U1=Ext([v/f0.l[-1] for v in f0.l[:-1]],W); tau=U1.gen()
    f1.ev(tau,U1.c).inv()
    print('One first q then b then a: genuine quadratic pair incompatible.',flush=True)

if __name__=='__main__':
    print(f'Degree-stable one-pre-fourth full tower at z={args.z} mod {args.prime}.',flush=True)
    run(args.prime,args.z)
