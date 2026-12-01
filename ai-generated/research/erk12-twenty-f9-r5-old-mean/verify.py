"""Symbolic identities for the genuine quadratic old-mean reverse obstruction."""
import sympy as S
X=S.symbols("X")
Q=S.Rational
def z(x):assert S.cancel(x)==0
def I(p,x):
    y=S.symbols("Y")
    return S.integrate(p.subs(X,y),(y,0,x))
def main():
    g=S.Poly(S.jacobi(5,1,1,2*X-1),X).monic().as_expr()
    R=S.cancel(g/(2*X-1))
    K=4*X*(1-X); P=X*(X-1)
    assert S.degree(R,X)==4
    assert I(g*R,1)==0 and I(X*g*R,1)==I(X*X*g*R,1)==I(g*g,1)/2
    assert I(K*R,1)==Q(4,3465) and I(K*X*R,1)==Q(2,3465)
    z(I(X*g*g,1)-g.subs(X,1)*I(X*g,1))
    z(I(g*g,1)-2*g.subs(X,1)*I(X*g,1))
    z(I(P,X)-X*X*(2*X-3)/6)
    assert I(X*P,Q(3,2))!=0
    h=X*(X-1)*(2*X-1)
    z(I(h,X)-(X*(X-1))**2/2)
    z(I(h*(2*X-1)**2,X)/I(h,X)-(1+2*(2*X-1)**2)/3)
    r=S.symbols('r')
    q=P*(X-r)
    z(I(q,1)-(2*r-1)/12)
    z(q-I(q,1)/I(P,1)*P-P*(X-Q(1,2)))
    z(I(P*(X-Q(1,2)),X)-(X*(X-1))**2/4)
    print("Exact G5 parity/paired moment constants, half-primitive ratios, and common first-primitive exclusions.")
    # The true old shifted moments are read on the first three indices of b_R L.
    a,b,m=S.symbols("a b m")
    nom=b+a
    z((nom*m/3-a*b/6).subs(m,Q(1,4))-(a+b-2*a*b)/12)
    z((nom*m/3-a*b/6).subs(m,0)+a*b/6)
    print("Guarded old rank-one quadratic-prefix alternatives retain the m3=0 branch.")

if __name__=="__main__":
    main()
