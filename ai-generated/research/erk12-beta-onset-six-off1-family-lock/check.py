"""Exact symbolic finite elimination for the moving off-one compensation bank."""
import sympy as s
from math import comb
X,E,Y,D=s.symbols('X E Y D')
q=s.Rational
def pol(a,*xs):return s.Poly(a,*xs,domain=s.QQ)
def pp(a,*xs):return pol(a,*xs).clear_denoms()[1].primitive()[1].as_expr()
def integ(a,k=0):
    z=s.Poly(a,X)
    return s.expand(sum(c*sum(q((-1)**j*comb(k,j),i[0]+j+1)for j in range(k+1))for i,c in z.terms()))
def jac(n):
    M=s.Matrix(n,n,lambda i,j:q(1,i+j+2))
    z=M.inv()*s.Matrix([-q(1,n+i+2)for i in range(n)])
    return s.Poly(X**n+sum(v*X**j for j,v in enumerate(z)),X)

J5,J6=jac(5),jac(6)
Q0=s.Poly(J6.as_expr()*J5.eval(Y)-J5.as_expr()*J6.eval(Y),X).exquo(s.Poly(X-Y,X)).as_expr()
Q0=pp(Q0,X,Y);Q=Q0.subs(X,E)
R0=X**2*(X-E)**2
R1=R0*X*(X-E)
P=R0*(3*Y*(Y-E)-2*X*(X-E))
assert s.expand(R0*s.diff(R1,X).subs(X,Y)-R1*s.diff(R0,X).subs(X,Y)
                -Y*(Y-E)*(2*Y-E)*P)==0
PX=P.subs(X,E/2)
G=s.expand(P*(E/2)*Q0.subs(X,E/2)-PX*X*Q0)
g,remainder=s.div(G,X*(X-E/2)*(X-E),X)
assert s.expand(E*remainder+2*PX*Q*X*(X-E/2))==0
G3=pp(g.subs(X,D),E,Y,D)
assert s.Poly(Q,E,Y).degree_list()==(5,5)
assert s.Poly(G3,E,Y,D).degree_list()==(9,7,3)
print('Q/G degree',s.Poly(Q,E,Y).degree_list(),s.Poly(G3,E,Y,D).degree_list(),flush=True)

def computations(k):
    A=X*(X-E)*(X-E/2)*(X-Y)
    m=[integ(A*X**j,k)for j in range(5)]
    H=pp(s.Matrix(3,3,lambda i,j:m[i+j]).det(),E,Y)
    L=[m[j+1]-D*m[j]for j in range(4)]
    R=pp(s.expand(L[0]*L[2]-L[1]**2),E,Y,D)
    E0=pp(s.resultant(Q,H,Y),E)
    print('k',k,'H degree',s.Poly(H,E,Y).degree_list(),'E0 factor',[(s.degree(a,E),m)for a,m in s.factor_list(E0)[1]],flush=True)
    assert [(s.degree(a,E),m)for a,m in s.factor_list(E0)[1]]==[(45,1)]
    return H,R,E0

if __name__=='__main__':
 for k in [1,2]:
    H,R,E0=computations(k)
    G1=pp(s.resultant(G3,R,D),E,Y)
    assert s.Poly(G1,E,Y).degree_list()==(30,20)
    print('D resultant deg',s.Poly(G1,E,Y).degree_list(),flush=True)
    # Do not expand the broad Y resultant: use the finite E-polynomial
    # factors as exact coefficient fields.
    for h,j in s.factor_list(E0)[1]:
        if s.degree(h,E)<=1:
            print('linear exceptional projection',h,flush=True);continue
        EE=s.Poly(h,E)
        EE=EE.set_domain(s.QQ)
        K=s.QQ.algebraic_field((EE,E))
        def convert(G):
            a=s.Poly(G,Y)
            coeff={i:K(s.Poly(c,E,domain=s.QQ).rem(EE).all_coeffs())for i,c in a.terms()}
            return s.Poly.from_dict(coeff,Y,domain=K)
        U,V,W=[convert(F)for F in [Q,H,G1]]
        k1=s.gcd(U,V);k2=s.gcd(k1,W)
        assert k1.degree()==1 and k2.degree()==0
        print('branch E deg',EE.degree(),'common Y degrees',k1.degree(),k2.degree(),flush=True)
