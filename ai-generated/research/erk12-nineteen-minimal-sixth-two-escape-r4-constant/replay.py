"""Exact degree-seven quadratic quiet origin tests for a constant Ad coefficient."""
from itertools import combinations
import sympy as s

X,x,Y,t=s.symbols("X x Y t")
G=X**2-s.Rational(6,5)*x*X+s.Rational(3,10)*x*x
z=3*x/4
g0=G.subs(x,1)
assert s.expand(s.integrate(X*(X-1)*g0,(X,0,t))-t*t*(t-1)**2*(4*t-3)/20)==0
assert all(s.expand(s.integrate(X**j*G,(X,0,x)))==0 for j in (1,2))
def pr(f): return s.Poly(f,x).clear_denoms()[1].primitive()[1]
def mk(J):
 R=[s.Poly(s.rem(c,G,X),X) for c in J]
 return s.Matrix([[f.subs(X,x) for f in J],[f.subs(X,z) for f in J],
                  [q.nth(1) for q in R],[q.nth(0) for q in R]])
def dense(c): return s.Poly(sum(v*x**j for j,v in enumerate(c)),x,modulus=13)
def coeff(f):return [int(c)%13 for c in reversed(f.all_coeffs())]
L=[s.expand(s.legendre(k,2*X-1)) for k in (5,6,7)]
M=mk(L)
raw=[pr(M[list(rows),:].det()) for rows in combinations(range(4),3)]
assert [p.degree() for p in raw]==[17,18,17,17]
assert s.gcd(s.gcd(raw[0],raw[1]),s.gcd(raw[2],raw[3])).monic()==s.Poly(x*x,x,domain="QQ")
A0,B0=[s.Poly(pr(s.cancel(q.as_expr()/x**2)),x,modulus=13) for q in raw[:2]]
assert (A0.degree(),B0.degree(),A0.LC()%13,B0.LC()%13)==(15,16,8,3)
assert A0.resultant(B0)%13==4
assert dense([8,7,5,6,9,10,3,3,0,7,8,1,0,7,7,11])*A0 + dense([2,3,8,4,12,0,12,4,2,4,3,4,3,12,1])*B0==dense([1])
print("raw origin: degree 15/16 after x², resultant 4 mod 13")
J=[s.expand(s.jacobi(k,0,1,2*X-1)) for k in (4,5,6,7)]
M=mk(J)
D=pr(M.det())
assert D.degree()==21 and min(j for (j,),c in D.terms())==5
A=pr(s.cancel(D.as_expr()/x**5))
co=[(-1)**j*M[[0,1,2],[k for k in range(4) if k!=j]].det() for j in range(4)]
H=pr(co[-1])
P=sum(f*g for f,g in zip(co,J))
Q,r=s.div(P,G*(X-x)*(X-z),X)
assert s.degree(Q,X)==3
assert all(s.rem(c,A.as_expr(),x)==0 for c in s.Poly(r,X).all_coeffs())
U=s.integrate(G,(X,Y,1)).subs(Y,X).expand()
assert s.degree(U,X)==3 and U.subs(X,1)==0
R=pr(s.resultant(Q,U,X))
assert (A.degree(),H.degree(),R.degree())==(16,14,51)
assert s.gcd(A,H).degree()==s.gcd(A,R).degree()==0
A,H,R=[s.Poly(q,x,modulus=13) for q in (A,H,R)]
assert (A.degree(),H.degree(),R.degree())==(16,14,51)
assert (A.LC()%13,H.LC()%13,R.LC()%13)==(7,1,11)
assert A.resultant(H)%13==2 and A.resultant(R)%13==3
HR,RR=H.rem(A),R.rem(A)
assert coeff(HR)==[0,0,6,9,4,12,3,2,2,9,9,6,8,9,1]
assert coeff(RR)==[2,4,3,1,5,10,9,10,8,7,12,5,0,3,0,11]
assert dense([10,2,8,10,9,4,0,12,0,5,10,1,2,9,9,3])*HR + dense([1,2,11,0,2,11,11,5,10,0,0,7,1,7])*A==dense([1])
assert dense([1,5,10,2,7,6,11,12,5,1,9,8,1,6,1,1])*RR + dense([12,10,1,3,5,12,8,5,3,5,2,12,11,3,4])*A==dense([1])
print("living origin: degrees 16/14/51 preserved; exact resultant residues 2 and 3 mod 13")
