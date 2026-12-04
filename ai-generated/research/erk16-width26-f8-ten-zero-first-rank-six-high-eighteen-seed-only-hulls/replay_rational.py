from itertools import permutations
from flint import fmpq, fmpq_poly
import sympy as s

def five_columns():
    a=fmpq_poly([0,1])
    j=[-fmpq(4,35)*a**3, fmpq(6,7)*a**2, -fmpq(12,7)*a, fmpq_poly([1])]
    F=[-a*j[0]]+[j[k-1]-a*j[k] for k in range(1,4)]+[j[3]]
    # Rows are integrals of X^i times X(1-X), columns are X^j times F.
    M=[[sum(c/fmpq((k+i+j+2)*(k+i+j+3)) for k,c in enumerate(F))
        for j in range(5)] for i in range(6)]
    perms=[(t,(-1)**sum(t[i]>t[j] for i in range(5) for j in range(i+1,5)))
           for t in permutations(range(5))]
    def det(rows):
        D=fmpq_poly([])
        for t,sign in perms:
            z=fmpq_poly([sign])
            for i,j in zip(rows,t):z*=M[i][j]
            D+=z
        return D
    P,Q=det((0,1,2,3,4)),det((0,1,2,3,5))
    assert P.degree()==Q.degree()==20 and P.gcd(Q)==1
    print("scaled cubic plus proper root: two degree-20 minors, gcd 1",flush=True)

def one_parameter():
    T,a,u,U=s.symbols('T a u U')
    J=T**3+u*T**2-s.Rational(6,5)*(u+1)*T+s.Rational(3,10)*u+s.Rational(2,5)
    assert all(s.expand(s.integrate(T**i*J,(T,0,1)))==0 for i in (1,2))
    K={i:s.Poly(s.diff(s.legendre(i+1,2*U-1),U),U,domain=s.QQ).monic() for i in (6,7)}
    for i,Kj in K.items():
        for k in range(i):
            assert s.integrate(U**(k+1)*(1-U)*Kj.as_expr(),(U,0,1))==0
    assert K[6].gcd(K[7]).degree()==0
    K={i:f.as_expr() for i,f in K.items()}
    W=s.expand(K[7].subs(U,a*T)*K[6].subs(U,a)-K[6].subs(U,a*T)*K[7].subs(U,a))
    rr=s.Poly(s.rem(W,J,T),T)
    # Divide out only nonzero rational constants and powers of the nonzero a.
    sc=[a/s.Integer(30673500),a/s.Integer(30673500),a*a/s.Integer(15336750)]
    raw=[rr.nth(i) for i in range(3)]
    assert all(s.Poly(z,u).content()==h for z,h in zip(raw,sc))
    M=[s.cancel(z/h) for z,h in zip(raw,sc)]
    P=s.Poly(s.resultant(M[0],M[1],u),a,domain=s.QQ)
    Q=s.Poly(s.resultant(M[0],M[2],u),a,domain=s.QQ)
    assert (P.degree(),Q.degree())==(120,115)
    assert P.gcd(Q).monic()==s.Poly(a**25*K[6].subs(U,a)**5,a,domain=s.QQ)
    print("one-parameter cubic: resultant degrees 120,115; gcd a^25 K6^5",flush=True)

if __name__=="__main__":
    five_columns()
    one_parameter()
