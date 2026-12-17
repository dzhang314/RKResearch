"""Exact quiet-eight repeated checkpoint, equal both-raw 11/12."""
from sympy import Matrix, Poly, QQ, Rational, cancel, expand, integrate, resultant, symbols

Y, a, X, R = symbols("Y a X R")
L = Y*(Y-1)**2/4
M = Y**2*(6*Y**2-15*Y+10)/120
Q = (Y-X)*L-M

def I(p):
    return expand(integrate(expand(Y*p),Y)/Y)

def affine(p):
    f = cancel(p/Q)
    return cancel(((X-R)*f.subs(Y,1)+(R-1)*f.subs(Y,X))/(X-1))

H2 = 6*X**2-15*X+10
N1 = (4*X-5)*R-6*X**2+11*X-5
N2 = (4*X**3-18*X**2+25*X-10)*R+2*X**3-3*X**2
assert cancel(affine(I(Q)) + X*N1/H2) == 0
assert cancel(affine(I(M)) - (R-X)/(4*(X-1)) + N2/(4*(X-1)*H2)) == 0
assert expand(resultant(N1,N2,R) - (2*X-1)*(2*X**2-6*X+5)*H2) == 0
ratio = [Rational(1,2), Rational(-1,3)]
assert expand(N1.subs(X,ratio[0])) == -3*R-1
assert N2.subs(dict(zip((X,R),ratio))) == 0

H = Poly((Y-a)*(2*Y-a)*(6*Y**2-6*a*Y+a*a),Y)
def moment(k):
    return expand(sum(c*Rational(1,(k+j+2)*(k+j+3)) for (j,),c in H.terms()))

B = Matrix(4,3,lambda j,k:moment(j+k))
D = [Poly(B.extract(rows,(0,1,2)).det(),a,domain=QQ) for rows in ((0,1,2),(0,2,3))]
degrees = [p.degree() for p in D]
assert degrees == [12,12] and D[0].gcd(D[1]) == Poly(1,a,domain=QQ)
print("quiet eight repeated equal both raws",ratio,degrees,"gcd 1")
