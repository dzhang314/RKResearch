"""Guarded moving fourth physical contact for the correlated restore."""
import importlib.util
from pathlib import Path
import sympy as S

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "three", HERE.parent/"dirk14-correlated-restore-constant-cofactor-three/replay.py"
)
bas = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bas)
B, P, Mat = bas.B, bas.P, bas.Mat
bas.ctx.dps = 225
ZERO, ONE = B(0), B(1)
KAP = B("1e-35")
X = P([0,1])
xx=S.Symbol("X")
a=S.Rational(89,1000)
vv,uu=1-a,1+S.Rational(5,3)*a
d=B(str(1+a))
old=[ONE,B(str(uu)),B(str(vv))]
B3=P.from_roots(old)
delta=B(str(S.Rational(71,264)*a**6))
link=bas.nz(B3(d)/delta)


def polys():
    w=S.Poly((xx-1)*(xx-uu),xx)
    def m(k):
        return sum(w.nth(j)/S.Rational(k+j+1)for j in range(3))
    rs=[]
    for n in (5,6):
        g=S.Matrix([[m(i+j)for j in range(n)]for i in range(n)])
        c=list(g.inv()*S.Matrix([-m(i+n)for i in range(n)]))
        rs.append(S.Poly(xx**n+sum(v*xx**j for j,v in enumerate(c)),xx))
    r5,r6=rs
    q=r6(vv)/r5(vv)
    assert q!=0
    v=S.Poly(xx-vv,xx)
    s0=(r6*S.Poly(xx,xx)-vv*q*r5).exquo(v)
    s1=(-r6+q*r5).exquo(v)
    return [B(str(s0.nth(j)))for j in range(7)],[B(str(s1.nth(j)))for j in range(6)]


S0,S1=polys()


class A:
    __slots__=("v","d")
    def __init__(self,t,ds=None):
        if isinstance(t,A):
            self.v,self.d=t.v,t.d
        else:
            self.v=B(t);self.d=(ZERO,)*3 if ds is None else tuple(ds)
    def __add__(self,b):
        b=A(b);return A(self.v+b.v,(u+v for u,v in zip(self.d,b.d)))
    __radd__=__add__
    def __neg__(self):
        return A(-self.v,(-z for z in self.d))
    def __sub__(self,b):
        return self+-A(b)
    def __rsub__(self,b):
        return A(b)+-self
    def __mul__(self,b):
        b=A(b);return A(self.v*b.v,(u*b.v+self.v*v for u,v in zip(self.d,b.d)))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=A(b);v=self.v/bas.nz(b.v)
        return A(v,((u-v*w)/b.v for u,w in zip(self.d,b.d)))
    def __rtruediv__(self,b):
        return A(b)/self
    def __pow__(self,n):
        v=A(1)
        for _ in range(n):v=v*self
        return v


def ev(p,t):
    q=A(0)
    for c in reversed(p):
        q=q*t+c
    return q


def data(seq):
    x,y,z=[A(v,(ONE if i==j else ZERO for j in range(3)))for i,v in enumerate(seq)]
    s=x+y
    p=x*y
    t=2*z*p/(6*p-z*s)
    hz=z*(s*z-4*p)/(2*(4*z-3*s))
    # Simplification of W/U at the unique fourth contact.
    ht=2*z*p**2*(-2*z*s+9*p)*(-z*s+4*p)/(
        (-z*s+6*p)**2*(-4*z*p-z*s*s+7*p*s))
    a0=ev(S0,t)-KAP*link*ev(S0,A(d))*(t-d)*ht
    a1=ev(S1,t)-KAP*link*ev(S1,A(d))*(t-d)*ht
    w=-a0/a1
    const=link*(ev(S0,A(d))+w*ev(S1,A(d)))
    seq=[x,y,z,t]
    hh=[x*x/2,y*y/2,hz,ht]
    fs=[ev(S0,q)+w*ev(S1,q)-KAP*const*(q-d)*h for q,h in zip(seq,hh)]
    return fs[:3],seq,hh,w,const


def cert():
    z=list(map(B,(".02685",".13635",".3133")))
    def jac(es):return Mat([v.d for v in es])
    for _ in range(14):
        es,*_=data(z)
        dx=jac(es).solve(Mat([[v.v]for v in es]))
        z=[(u-v).mid()for u,v in zip(z,dx)]
        if max(abs(v).upper()for v in dx)<B("1e-150"):break
    ctr=[B(v.str(145,False))for v in z]
    r=B("1e-112")
    box=[v+B(0,r.upper())for v in ctr]
    ec,*_=data(ctr)
    eb,tt,hh,w,p=data(box)
    jac0=jac(ec)
    t=jac0.inv()
    Q=Mat([[t[i,j].mid()for j in range(3)]for i in range(3)])
    bas.nz(Q.det())
    J=Mat([[int(i==j)for j in range(3)]for i in range(3)])-Q*jac(eb)
    bd=max(sum(abs(J[i,j]).upper()for j in range(3))for i in range(3))
    dx=Q*Mat([[v.v]for v in ec])
    err=max(abs(v).upper()for v in dx)
    assert bd<B("0.5") and err<r/2
    print("Exact common root for first four heights: radius 1e-112, offset",err.str(9),"derivative",bd.str(9))
    print("Moving extra-density parameter",w.v.str(16))
    return [v.v for v in tt],[bas.nz(v.v)for v in hh],w.v,bas.nz(p.v)


def fourth_certificate():
    s,p,c,x=S.symbols("s p c X")
    ell=x*x-s*x+p
    M=(x-c)*ell
    k=-2*(c*c-2*c*s+6*p)/(3*(-c*s+4*p))
    l=-2*(-c*s+3*p)/(3*(-c*s+4*p))
    H=x*x/2-2*c*ell/(4*c-3*s)
    hc=c*(s*c-4*p)/(2*(4*c-3*s))
    actual3=(s+c)*(c**3/3+4*c*hc/3)-(p+s*c)*(c*c/2+hc)+p*c*c
    assert S.cancel((actual3-c**4/4)/hc-(3*x*x/2+k*ell).subs(x,c))==0
    mark1=actual3/2+c*c*(hc-c*c/2)/3
    assert S.cancel(mark1/hc-(x*x+l*ell).subs(x,c))==0
    def T(f):
        return sum(S.expand(f).coeff(x,j)*v for j,v in
                   enumerate((0,1,4*x/3,3*x*x/2+k*ell)))
    def J(f):
        v=S.integrate(f,x)
        return v-v.subs(x,0)
    V0=x-T(H)
    V1=x*x+l*ell-T(x*H)
    U=S.factor(V1-x*V0)
    W=S.factor(J(x*H)-x*J(H))
    u=(-4*c*c*p*s -12*c*c*s*s*x +20*c*c*s*x*x +64*c*p*s*x
       -96*c*p*x*x -3*c*s*s*x*x +12*p*s*x*x)
    assert S.cancel(U+u/(12*(-4*c+3*s)*(-c*s+4*p)))==0
    h=S.factor(W/U)
    actual=M*(h*V0-J(H))-(J(M)+h*T(M))*(h-H)
    expected=-4*c*s*x*x*M*M*((6*p-c*s)*x-2*c*p)**2/u**2
    assert S.cancel(actual-expected)==0
    D=2*c*p/(6*p-c*s)
    hD=2*c*p*p*(-2*c*s+9*p)*(-c*s+4*p)/(
        (-c*s+6*p)**2*(-4*c*p-c*s*s+7*p*s))
    assert S.cancel(h.subs(x,D)-hD)==0
    assert S.cancel(J(M).subs(x,D)+hD*T(M).subs(x,D))==0
    U0,W0=map(lambda f:S.together(f).as_numer_denom()[0],(U,W))
    R=(576*c*c*p-128*c*c*s*s-144*c*p*s+48*c*s**3+9*p*s*s)
    assert S.factor(S.resultant(U0,W0,x)-256*c**6*p**3*s*s*(-5*c*s+24*p)**2*R)==0
    print("Exact squared fourth gate, pole resultant and zero fourth self tap.")


def check_nonpolar(A0,B0,C,D,h):
    s,p=A0+B0,A0*B0
    u=(-4*C*C*p*s-12*C*C*s*s*D+20*C*C*s*D*D+64*C*p*s*D
       -96*C*p*D*D-3*C*s*s*D*D+12*p*s*D*D)
    U=-bas.nz(u)/(12*bas.nz(-4*C+3*s)*bas.nz(-C*s+4*p))
    W=-D*D*(24*C*p-8*C*s*D+3*s*D*D)/(24*bas.nz(-4*C+3*s))
    assert 0 in W/U-h


def build():
    t,h,w,p=cert()
    S6=P(S0)+w*P(S1)
    roots=bas.isolate(S6,[
        ("-.095","-.068"),(".026",".028"),(".135",".138"),
        (".311",".315"),(".524",".529"),(".737",".742")
    ],"1e-89")
    Om=B3*S6
    gg=[bas.nz(bas.integ(Om//P([-x,ONE]))/bas.nz(Om.derivative()(x)))
        for x in [*old,*roots]]
    T=P(list(Mat([[x**j for j in range(6)]for x in roots]).solve(
        Mat([[-p**2/bas.nz(v*Om.derivative()(x))]for x,v in zip(roots,gg[3:])]))))
    u=[B("1e12"),B("2e12")]
    P2=P.from_roots(u)
    target=[-T(x)/bas.nz(p*(x-d)*y*P2(x))for x,y in zip(t,h)]
    rr=Mat([[x**j for j in range(4)]for x in t]).solve(
        Mat([[v-x**4]for x,v in zip(t,target)]))
    P4=P(list(rr)+[ONE])
    base=sorted([*roots,*bas.isolate(P4,[
        ("-.095","-.068"),(".026",".028"),(".135",".138"),(".311",".315")
    ],"1e-73"),*u])
    sep=min(bas.nz(b-a).lower()for a,b in zip(base,base[1:]))
    assert sep>0
    L=S6*P2*P4+KAP*T
    class FactoredL:
        def __call__(self,x):
            return S6(x)*(x-u[0])*(x-u[1])*P4(x)+KAP*T(x)
        def derivative(self):
            return L.derivative()
    late=bas.isolate(FactoredL(),[(z.mid()-sep/8,z.mid()+sep/8)for z in base],"1e-55")
    for x in late:
        for z in [*old,d,*roots]:
            bas.nz(x-z)
    for x,y in zip(t,h):
        assert 0 in S6(x)-KAP*p*(x-d)*y and 0 in L(x)
        assert sum(0 in x-z for z in late)==1
    weights=[bas.nz(gg[i]+KAP*p**2/bas.nz(Om.derivative()(x)*L(x)))for i,x in enumerate(old)]
    latew=[bas.nz(KAP*p**2/bas.nz(Om(x)*L.derivative()(x)))for x in late]
    r=[Om(x)/p for x in late]
    G=[p/bas.nz(B3(x)*(x-d)*L.derivative()(x))for x in late]
    gamma=[u-delta*B3(x)/bas.nz(B3(d))for x,u in zip(late,r)]
    assert all(0 in bas.dot([*weights,*latew],[x**j for x in [*old,*late]])-ONE/(j+1)for j in range(14))
    assert all(0 in bas.dot(latew,[u*x**j for x,u in zip(late,r)])for j in range(8))
    assert all(0 in bas.dot(latew,[u*u*x**j for x,u in zip(late,r)])for j in range(2))
    assert all(0 in bas.dot(G,[u*x**j for x,u in zip(late,gamma)])for j in range(6))
    print("All 15 weights live and all early scalar/linear/quadratic/correlated moments paid. Scaffold gap",sep.str(9))

    A0,B0,C,D=t
    check_nonpolar(A0,B0,C,D,h[3])
    s=A0+B0
    p0=A0*B0
    el=lambda x:x*x-s*x+p0
    k=-2*(C*C-2*C*s+6*p0)/(3*bas.nz(-C*s+4*p0))
    ell=-2*(-C*s+3*p0)/(3*bas.nz(-C*s+4*p0))
    Ts=[lambda _:ZERO,lambda _:ONE,lambda x:4*x/3,lambda x:3*x*x/2+k*el(x)]
    Rs=[lambda x:x,lambda x:x*x+ell*el(x)]
    rows=[]
    for i,(x,y) in enumerate(zip(t,h)):
        z=list(Mat([[t[j]**m for j in range(i+1)]for m in range(i+1)]).solve(
          Mat([[x**(j+1)/(j+1)+y*Ts[j](x)]for j in range(i+1)])))
        rows.append(z+[ZERO]*(3-i))
    print("Third/fourth self taps",rows[2][2].str(15),rows[3][3].str(15))
    assert 0 in rows[2][2]-C/3 and 0 in rows[3][3]
    for j in range(6):
        vals=[bas.dot(row,[x**j for x in t])for row in rows]
        if j<4:
            want=[x**(j+1)/(j+1)+y*Ts[j](x)for x,y in zip(t,h)]
        else:
            pol=P(list(Mat([[x**i for i in range(4)]for x in t]).solve(
                Mat([[(v-x**(j+1)/(j+1))/y]for v,x,y in zip(vals,t,h)]))))
            want=[x**(j+1)/(j+1)+y*pol(x)for x,y in zip(t,h)]
        assert all(0 in u-v for u,v in zip(vals,want)),j
    for j in range(4):
        vals=[bas.dot(row,[x**j*y for x,y in zip(t,h)])for row in rows]
        if j<2:
            want=[y*Rs[j](x)for x,y in zip(t,h)]
        else:
            pol=P(list(Mat([[x**i for i in range(4)]for x in t]).solve(
                Mat([[v/y]for v,y in zip(vals,h)]))))
            want=[y*pol(x)for x,y in zip(t,h)]
        assert all(0 in u-v for u,v in zip(vals,want)),j
    bas.nz(D);bas.nz(h[3]-D*D/2)
    print("Four true chronological rows and forty scalar/marked reads. Fourth contact", D.str(18))


if __name__=="__main__":
    fourth_certificate()
    build()
