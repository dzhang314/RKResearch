"""Multivariate exact symbolic fourth elimination."""
import sympy as s
from constants import receipt

x,u,w,X=s.symbols("x u w X")
q=x*x-4*x+1
d=5*x*x-14*x+5
m=(x-2)*(2*x-1)
y=-x*(x+1)/q
phi=lambda z:(6*(1-x)**2*z-x*(x+1))/(5*m)
mu=q/(10*m)
p3=X*(X-1)*(X-x)
p4=(X-y)*p3
ca=s.cancel
def I(p):
    return s.Poly(p,X).integrate().as_expr()
def ev(p,z):
    return ca(p.subs(X,z))
def poly(p,*variables):
    return s.Poly(ca(p),*variables,domain=s.QQ).as_expr()
def same(p,q):
    r=ca(p/q)
    assert r.is_Rational and r != 0
def check(p,q):
    assert ca(p-q) == 0

def main():
    L=I(p3); K=I(X*p4)
    ps=(s.Integer(1),x,y)
    cs=[ca(s.prod(u-b for b in ps if b!=a)/s.prod(a-b for b in ps if b!=a)) for a in ps]
    psi=ca(sum(c*ev(K,j)/ev(L,j) for c,j in zip(cs,ps)))
    alp=phi(u)-y
    Ax=phi(x)-y
    de=alp*w+mu*u
    je=phi(x)-u-de+Ax*w
    P=ev(p4,u); N=w*P-ev(L,u)
    Sig=de**2*u*(u-x)*(x-1)*(x-y)
    Vraw=Ax*je*(ev(K,u)+N*psi-u*P*de)+Sig*(ev(K,x)/ev(L,x)-u*Ax)*cs[1]
    ly=q*(u-y)
    Q=poly(10*m*q*(alp*w*w+(alp+mu*u-(u-y))*w+mu*u),x,u,w)
    V=poly(250*(x-2)**3*(2*x-1)**2*q**4*d*Vraw/(u*(u-1)*x*(x-u)*ly),x,u,w)
    assert [s.Poly(P,x,u,w).degree_list() for P in (Q,V)]==[(4,1,2),(14,3,2)]

    a=x**4-11*x**3+38*x*x-43*x+3
    b=4*x**4-18*x**3+12*x*x+24*x-10
    c0=3*x**3-18*x*x+28*x-5
    g0=x*x-3*x+1
    r3=x**3-4*x*x+6*x-5
    k4=x**4-5*x**3+10*x*x-19*x+25
    h5=7*x**5-68*x**4+223*x**3-281*x*x+100*x-5
    assert s.gcd(a,b)==1
    check(a,(x-3)*(x**3-8*x*x+14*x-1))
    same(s.resultant(Q,V,w),u**2*x**4*m**2*(x-1)**4*ly**2*q**6*(a*u+b)**2)

    u0=-b/a
    W1=3*r3*w-(2*x**3-13*x*x+22*x-5)
    W2=(5*x**4-32*x**3+60*x*x-31*x+4)*w-(x**4-7*x**3+14*x*x-7*x+1)
    check(Q.subs(u,u0),-2*(x+1)*W1*W2/a)
    e=poly(a**3*V.subs(u,u0)/((x+1)**2*W1),x,w)
    assert s.degree(e,w)==1
    same(s.resultant(e,W2,w),a*x*(x-2)**3*(x-1)**4*q**2*g0**2*h5)
    check(s.resultant(W1,W2,w),q*h5)
    assert s.gcd(s.Poly(W2,w).LC(),W2.subs(w,0))==1
    check(u0,-2*(x+1)*(2*x-5)*g0/a)

    w0=(2*x-5)*q/(3*r3)
    assert ca(W1.subs(w,w0))==0
    def cv(f):
        return ca(ca(f.subs(u,u0)).subs(w,w0))
    check(Ax,3*x*r3/(5*(x-2)*q))
    check(u0-y,-(x-2)*(x-1)*(x+1)*c0/(a*q))
    check(cv(je),d*k4/(5*(x-2)*a))
    check(cv(de),-(x+1)*(2*x-5)*c0/(5*(x-2)*a))
    check(cv(N),2*(x-2)*(x+1)**2*(2*x-5)**3*(2*x-1)*g0*(x*x-2*x-1)*r3/(3*(x-3)*a**3))
    check(-cv(Sig)/(cv(N)*Ax*cv(je)),
          -(x-3)*(x-2)*(x-1)**3*(x+1)*c0**2/((2*x-1)*(x*x-2*x-1)*d*r3*k4))
    receipt()

if __name__ == "__main__":
    main()
