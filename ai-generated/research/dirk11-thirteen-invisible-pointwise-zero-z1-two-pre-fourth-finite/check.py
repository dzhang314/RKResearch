"""Two pre-fourth ghosts: exact cofactor recovery and finite ordinary clock."""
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
    slope.inv(); (1+slope).inv()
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

    # Model for a second distinct pre-fourth ghost, no selected a or mu.
    r=-K0[1]/K0[2]-q
    (r-q).inv()
    assert K(r,E)==0
    Br=B(r,E); Br.inv()
    dr=Br/(1+slope); assert C(r,E)==dr*Br
    def lc(poly,val):
        return (val-ev(poly,q,E))/So(q,E)
    ao=(Hc(t,k)/po).v
    oo=(-J(t,k)/po).v
    to=(M(t)/po).v
    al,ol,tl=[lc(c,E(0)) for c in [ao,oo,to]]
    def Ai(t,k):return ev(ao,t,k)+k(al)*So(t,k)
    def Oi(t,k):return ev(oo,t,k)+k(ol)*So(t,k)
    def Ti(t,k):return ev(to,t,k)+k(tl)*So(t,k)
    Ar=Ai(r,E); Ar.inv()
    eps=Oi(r,E)/Ar
    nu=(Ti(r,E)-q*q*Br-(r*r-q*q)*dr)/Ar

    # Actual weighted fourth: two independent errors calibrate an affine row.
    b=E(1); Rb=So(b,E); Rb.inv()
    Ab=Ai(b,E); Ob=Oi(b,E); Tb=Ti(b,E); Hb=Hc(b,E)
    Jb=J(b,E); Ib=IR0(b,E); Kb=K(b,E)
    gamma=(Jb-Ib+eps*Hb)/(Kb-Ob+eps*Ab)
    d=(Ib+Kb*gamma)/Rb
    pb=gamma-P(b); gb=B(b,E)*gamma-IP(b); jb=C(b,E)*gamma-IIP(b)
    tau=(jb-d*gb)/Br
    mark=q*q*gb+(r*r-q*q)*tau+(1-q*q)*d*pb+M(b)-Tb*gamma-nu*(Hb-Ab*gamma)
    mark.inv()
    print('All two-pre-fourth fourths give a nonzero genuinely paid marked residual.',flush=True)

if __name__=='__main__':
    print(f'Degree-stable whole-tower certificate at z={args.z} mod {args.prime}.',flush=True)
    run(args.prime,args.z)
