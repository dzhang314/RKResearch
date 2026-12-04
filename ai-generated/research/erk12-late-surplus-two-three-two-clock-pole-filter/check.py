#!/usr/bin/env python3
"""Cubic reduction, a real separating fixture and the independently soluble generic-inlet test."""
from math import factorial
import sympy as s
import flint

def D5(X):return 132*X**5-330*X**4+300*X**3-120*X**2+20*X-1

def hermite_geometry():
    # Four distinct node scores; applying D=(Y-d)(Y-2d) leaves precisely two atoms.
    a,b,d,m,n=s.symbols('a b d m n')
    q=[m*a**j*(a-d)*(a-2*d)+n*b**j*(b-d)*(b-2*d) for j in range(4)]
    cross=s.Matrix(q[:3]).cross(s.Matrix(q[1:]))
    delta=m*n*(a-b)**2*(a-d)*(a-2*d)*(b-d)*(b-2*d)
    assert all(s.factor(c-delta*i)==0 for c,i in zip(cross,[a*b,-(a+b),1]))
    X,u=s.symbols('X u');z=s.symbols('z:6');w=s.symbols('w:6')
    # The two highest coefficients of F/(X-z_j) are f6 and f5+z_j f6.
    A=s.symbols('a:7');F=sum(A[i]*X**i for i in range(7));g=s.div(F-F.subs(X,u),X-u,X)[0]
    assert s.expand(g).coeff(X,5)==A[6] and s.expand(g).coeff(X,4)==A[5]+A[6]*u
    print('two-atom Hankel determinant and both vanished leading coefficients checked symbolically')

def fixture():
    X,Y=s.symbols('X Y');F=X*D5(X);Q=X-2;d=s.Rational(1,4)
    M=lambda k,j:s.factorial(k)*s.factorial(j)/s.factorial(k+j+1)
    mom=lambda P,j:sum(c*M(k,j) for (k,),c in s.Poly(P,X).terms())
    L=s.expand(sum(c*sum((s.Rational(1,k-i)-s.Rational(1,42))*X**i for i in range(k)) for (k,),c in s.Poly(F,X).terms()))
    P=s.expand(105*X*(30*X**3-48*X**2+21*X-2)/2+1000*F)
    m=[mom(P,j) for j in range(6)];m[0]-=P.subs(X,1)/42
    assert m==[s.Rational(-5,4),s.Rational(7,8),1,s.Rational(3,4),s.Rational(1,2),s.Rational(5,16)]
    assert m[3:]==[3*d*m[2],8*d**2*m[2],20*d**3*m[2]]
    h=[m[i+2]-3*d*m[i+1]+2*d*d*m[i] for i in range(4)]
    c=s.Matrix(h[:3]).cross(s.Matrix(h[1:]));assert c[2]!=0
    J=s.Poly(((Y-d)*(Y-2*d)*sum(c[i]*Y**i for i in range(3))).subs(Y,1-X),X).monic()
    jj=(X-s.Rational(1,2))*(X-s.Rational(3,4))*(X**2+2*X-1)
    assert s.expand(J.as_expr()-jj)==0 and J.count_roots(-s.oo,s.oo)==4
    prop=s.Poly(F-Q*P,X);assert prop.degree()==7 and prop.gcd(prop.diff()).degree()==0 and prop.count_roots(-s.oo,s.oo)==7
    assert prop.gcd(J).degree()==0 and prop.eval(0)==0 and prop.eval(2)!=0
    G=P*J.as_expr(); ell=lambda q:mom(q,0)-q.subs(X,1)/42
    assert s.factor(ell(G))==s.factor(ell(X*G))==0
    R=s.Poly(s.rem(L*G,F,X),X)
    assert s.expand(R.as_expr()-7*X*(2*X-1)*(6*X-5)/64)==0 and R.eval(2)==s.Rational(147,32)
    print('real interpolation fixture: seven simple real prefix roots and four distinct real late roots, disjoint; Hermite holds and monic pole residual is 147/32')

def generic():
    p=1009;X=flint.nmod_poly([0,1],p);cv=lambda j:X[1]*j;t,z,r,x=map(cv,[1004,6,187,230])
    Pz=3*z*z-15*z+20;l0=D5(2*t);lam=(8*D5(z*t)/(z*z*Pz)-l0)/(z-2);xi=t*(2-l0/lam);F=X*D5(X)
    m=lambda f,j:sum((w*(factorial(i)*factorial(j)*pow(factorial(i+j+1),-1,p)%p) for i,w in enumerate(f.coeffs())),cv(0))
    values=[]
    for y in (258,555): # The genuine stage-11 quadratic at the pinned simple generic inlet place.
        H=X*(X-2*t)*(X-z*t)*(X-r*t)*(X-x*t)*(X-y*t);h=H(xi);f=F(xi);assert int(h)!=0 and int(f)!=0
        P,rr=divmod(F*h-f*H,X-xi);assert not rr
        a=[m(P,j)/w for j,w in zip(range(2,6),[1,3,8,20])];b=[m(H,j)/w for j,w in zip(range(2,6),[1,3,8,20])]
        W=lambda i,j:a[i]*b[j]-a[j]*b[i]
        A,B,C=W(2,3),-W(1,3),W(1,2);E,Ff,G=W(1,2)+W(0,3),-W(0,2),W(0,1)
        values.append(int(A*(E*G-Ff**2)-B*(B*G-Ff*C)+C*(B*Ff-E*C)))
    assert int(xi)==444 and values==[883,349]
    print('generic inlet: both original stage-11 candidates fail the parameter-free Hermite determinant (883, 349 modulo 1009)')
if __name__=='__main__':hermite_geometry();fixture();generic()
