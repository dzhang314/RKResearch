"""Independent symbolic scope checks for singular recurrence and zero-constant branches."""
import sympy as S

def rank_one():
    q,D,k,M=S.symbols("q D k M")
    a=(k+5)*q-4*D-(k+1)*M
    b=(k+6)*q**2-5*D*q-(k+2)+D*M
    c=(k+7)*q**3-6*D*q*q-(k+3)*q+2*D
    Ds=S.solve(c,D)[0]; Ms=S.solve(a,M)[0]
    target=(q*q-1)**2*((2*q*q-1)*k+5*q*q-2)/(3*q*q-1)**2
    assert S.cancel(b.subs(M,Ms).subs(D,Ds)-target)==0
    K=(2-5*q*q)/(2*q*q-1)
    assert S.cancel(Ds.subs(k,K)-q*(3*q*q-1)/(2*(2*q*q-1)))==0
    assert S.cancel(Ms.subs(D,Ds).subs(k,K)-q*(q*q+1)/(3*q*q-1))==0
    assert S.cancel((2*q**3-q-Ms-3*(q-Ms)*q*q).subs(D,Ds).subs(k,K))==0
    print("Exact rank-one scalar reduction and surviving nominal y root.")

def ordinary_denom():
    e=S.Symbol("e")
    det=S.factor(S.Matrix(5,5,
       lambda i,j:1/S.S(i+j+3)-e/S.S(i+j+2)).det())
    D=462*e**5-1260*e**4+1260*e**3-560*e**2+105*e-6
    assert S.cancel(det/D).is_Rational and S.cancel(det/D)!=0
    print("Literal signed ordinary Vandermonde Gram denominator verified:",S.cancel(det/D))

def theta_zero():
    X,e,d=S.symbols("X e d")
    Q=S.Rational
    j4=X**4-2*X**3+Q(14,11)*X**2-Q(3,11)*X+Q(1,66)
    pi=(X-Q(1,2))*j4
    assert all(S.integrate(X*(X-1)*pi*X**i,(X,0,1))==0 for i in range(5))
    mod=j4.subs(X,e)
    plus=lambda v:S.Poly(v,e).rem(S.Poly(mod,e)).as_expr()
    J=(X-1)*S.div(pi,X-e,X)[0]
    R=X*(X-e)
    mu=S.Poly(R*(X-d)*S.diff(J,X)*(X-e/2),X)
    m=[plus(sum(a/Q(i+j+1)for (i,),a in mu.terms()))for j in range(4)]
    assert all(plus(v)==0 for v in (m[2]-e*m[1],m[3]-e*m[2]))
    coef=S.Poly(m[1],d).nth(1)
    assert plus(m[1]-(d-e)*coef)==0
    assert S.Poly(coef,e).gcd(S.Poly(mod,e)).degree()==0
    assert plus(m[1]-e*m[0]-d*e*e/11088)==0
    print("All four non-midpoint zero-constant scales: determinant vanishes only at d=0,e.")

if __name__=='__main__':
    rank_one()
    ordinary_denom()
    theta_zero()
