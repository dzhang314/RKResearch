"""Exact sixth-step eliminants for the complete quadratic Jacobi pencil."""
import sys
from math import factorial
import sympy as s
mode=sys.argv[1]
assert mode in ("fast","direct")
t,a,b=s.symbols("t a b")
K=s.QQ.frac_field(a)
def p(v):return s.Poly(v,t,domain=K)
D=p(1-27*t+225*t*t-825*t**3+1485*t**4-1287*t**5+429*t**6)
data=[
 (2,2,2,1,21,2,-143,378,52270200125,3919104,2),
 (2,2,2,1,91,10,-11,98,301558846875,153664,2),
 (2,2,2,1,39,5,-33,91,69590503125,134456,2),
 (1,1,3,2,33,5,-2,3,-2296486603125,686,3),
 (0,1,4,2,11,2,-42,11,304839807129,64,4),
]
def sylv(f,g):
    m,n=f.degree(),g.degree()
    rows=[[0]*i+f.all_coeffs()+[0]*(n-i-1) for i in range(n)]
    rows += [[0]*i+g.all_coeffs()+[0]*(m-i-1) for i in range(m)]
    return s.Matrix(rows).det(method="domain-ge")
for sig,row in zip(range(-7,-2),data):
    m=-sig-1
    def op(n):
        mu=lambda j:s.Rational(factorial(j+1),s.rf(2-sig,j))
        if mode=="fast":
            G=s.Matrix(n,n,lambda i,j:mu(i+j))
            C=G.inv()*s.Matrix([-mu(n+j)for j in range(n)])
            q=p(t**n+sum(C[i]*t**i for i in range(n)))
        else:
            raw=s.diff(t**(n+1)*(1-t)**(n+m),t,n)
            q=p(s.cancel(raw/(t*(1-t)**m))).monic()
        assert all(sum(q.nth(i)*mu(i+j)for i in range(n+1))==0 for j in range(n))
        return q
    P,Q=op(3),op(4)
    # Fixed proper repeated clock guard, with no division by P3(b).
    B=P.as_expr().subs(t,b)*Q.as_expr()-Q.as_expr().subs(t,b)*P.as_expr()
    E=p(t*(t-1)*B.subs(b,a)).integrate().as_expr().subs(t,a)
    E=s.Poly(E,a)
    Db=s.Poly(D.as_expr().subs(t,a),a)
    if mode=="fast":
        assert s.gcd(E,Db).degree()==0 and s.gcd(P.as_expr(),Q.as_expr(),t)==1
    else:
        for prime in (1237,1361):
            assert int(Db.LC())%prime!=0
            def val(poly,x):
                y=0
                for c in poly.all_coeffs():
                    num,den=c.as_numer_denom()
                    y=(y*x+int(num)*pow(int(den),-1,prime))%prime
                return y
            roots=[r for r in range(prime)if val(Db,r)==0]
            assert len(roots)==6 and all(val(Db.diff(),r) and val(E,r)for r in roots)
        assert s.resultant(P.as_expr(),Q.as_expr(),t)!=0
    U=Q+P.mul_ground(a)
    V=U*p(t-1)
    f=p(t)*V
    R=(D*P.invert(U)).rem(U)
    assert R.degree()<=2
    kA,kB,dA,dB,la,lb,num,den,cnum,cden,power=row
    l=la*a+lb
    assert s.cancel(R.eval(1)-s.Rational(num,den)*l)==0
    W=p(t)*P+(p(t)*U).mul_ground(s.cancel((1/R.eval(1)-P.eval(1))/U.eval(1)))
    assert W.eval(0)==0 and (R*W-p(t)*D).rem(V).is_zero
    inv=W.invert(V)
    J=lambda g:g.integrate()
    qf,qw,qtw=[(J(g)*inv).rem(V)for g in (f,W,p(t)*W)]
    assert [q.degree()for q in (qf,qw,qtw)]==[2,1,2]
    X=p(t)*D
    A=R*J(f)-X*qf; B=X*qw-R*J(W)
    G=f*R*B-A*(X-R*W)
    M=R*J(J(W))-X*(p(t)*qw-qtw)
    g=G.exquo(f*f).exquo(p(t-1)**kA)
    h=M.exquo(f).exquo(p(t-1)**kB)
    assert (g.degree(),h.degree())==(dA,dB)
    ans=g.resultant(h) if mode=="fast" else sylv(g,h)
    assert s.cancel(ans-s.Rational(cnum,cden)/l**power)==0
    print(f"sigma {sig}: no interposed proper repeat and no sixth-clock root for any admissible pencil")
