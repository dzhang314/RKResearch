#!/usr/bin/env python3
"""Universal moment representative, pole cubic and a real, open interpolation fixture."""
from math import factorial
import sympy as s

X,Y,d,e=s.symbols('X Y d eta')
F=X*(132*X**5-330*X**4+300*X**3-120*X**2+20*X-1)
M=lambda i,j:s.Rational(factorial(i)*factorial(j),factorial(i+j+1))
moment=lambda p,j:sum(c*M(i,j) for (i,),c in s.Poly(p,X).terms())
L=s.expand(sum(v*sum((s.Rational(1,k-i)-s.Rational(1,42))*X**i for i in range(k)) for (k,),v in s.Poly(F,X).terms()))
def main():
    gram=s.Matrix(5,5,lambda j,i:M(i+1,j+1));assert gram.det()==s.Rational(1,31052236723200000)
    moments=s.Matrix([e,1,3*d,8*d**2,20*d**3])
    coeff=gram.inv()*moments
    P=sum(c*X**(i+1) for i,c in enumerate(coeff))
    m0=s.expand(moment(P,0)-P.subs(X,1)/42)
    assert s.expand(m0-(2640*d**3-2640*d**2+900*d+20*e-120))==0
    assert moment(F,0)==F.subs(X,1)/42 and all(moment(F,j)==0 for j in range(1,6))
    assert all(s.expand(moment(P,j)-moments[j-1])==0 for j in range(1,6))
    print('quintic representative: five-moment determinant 1/31052236723200000 and terminal alias checked')
    N=d*d*(4*d*e-1);D=1-4*d*d*e*e-3*d*e+2*d*d*m0
    j0=(Y-d)*(Y-2*d)*(D*Y**2-(2*d*D+2*e*N)*Y+N)
    J=j0.subs(Y,1-X)
    R=s.Poly(s.rem(L*P*J,F,X),X,domain=s.QQ[d,e])
    assert R.degree()==3 and not R.nth(0)
    H=s.Poly(s.cancel(R.as_expr()/X),e)
    assert H.degree()==3 and s.factor(H.LC()+4*d**2*(X+d-1)*(X+2*d-1))==0
    print('universal pole quadratic in X is cubic in eta with leader -4*d^2*(X+d-1)*(X+2*d-1)')
    D0={d:s.Rational(1,4),e:s.Rational(7,8)}
    p=s.factor(P.subs(D0)); assert s.expand(p-105*X*(30*X**3-48*X**2+21*X-2)/2)==0
    j=s.Poly(J.subs(D0),X).monic()
    assert s.expand(j.as_expr()-(X-s.Rational(1,2))*(X-s.Rational(3,4))*(X**2+2*X-1))==0
    rr=s.Poly(s.rem(L*p*j.as_expr(),F,X),X);assert s.factor(rr.as_expr()-7*X*(2*X-1)*(6*X-5)/64)==0
    xi=s.Rational(5,6);assert rr.eval(xi)==0 and rr.diff().eval(xi)!=0 and F.subs(X,xi)!=0
    assert j.count_roots(-s.oo,s.oo)==4 and j.gcd(j.diff()).degree()==0 and j.eval(1)!=0
    actual=p+1000*F;Q=X-xi;h=s.Poly(F-Q*actual,X)
    assert h.degree()==7 and h.count_roots(-s.oo,s.oo)==7 and h.gcd(h.diff()).degree()==0
    assert h.gcd(j).degree()==0 and h.eval(0)==0 and h.eval(1)!=0 and h.eval(xi)!=0
    # Cauchy identity with its genuinely nonzero T, not only a scalar pole zero.
    H7=h.monic().as_expr();Rphys=s.rem(L*actual*j.as_expr(),F,X)
    T=s.Poly(s.cancel(H7.subs(X,xi)*Rphys/(F.subs(X,xi)*Q)),X)
    assert not T.is_zero and T.degree()==2 and s.rem(L*H7*j.as_expr()+T.as_expr()*Q**2,F,X)==0
    print('d=1/4, eta=7/8, xi=5/6: seven simple real early roots, four disjoint simple real late roots, and full nonzero Cauchy congruence')
    # Synthetic residue identity; do not divide by F at fixed roots.
    a,b,u,v=s.symbols('a b u v');K=(Y-a)*(Y-b)*(Y-u)*(Y-v)
    for z in [a,b,u]: # v=2*d, u=d for the actual four measured clocks
        ell=s.cancel(K/((Y-z)*s.diff(K,Y).subs(Y,z)))
        assert s.cancel((v-z)*s.diff(K,Y).subs(Y,z)*s.diff(ell,Y).subs(Y,v)-s.diff(K,Y).subs(Y,v))==0
    print('three nondouble Hermite cardinals give the same backward ratio whenever division by F is allowed')
if __name__=='__main__':main()
