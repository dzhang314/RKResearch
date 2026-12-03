from sympy import Poly, Rational as Q, factor, integrate, jacobi, symbols
X,R,U=symbols("X R U")
T=1-X
def I(p):return integrate(p.expand(),(X,0,1))
J=Poly(jacobi(5,1,1,2*X-1),X).monic().as_expr()
for j in range(5):assert I(X*T*J*X**j)==0
for j in range(3):assert I(X*T*J*(X-R)*(X-U)*X**j)==0
assert factor(I(X*T*J*(X-R)*(X-U)*X**3)-I(X*T*J**2))==0
print("exact common Jacobi factor pays four true low moments and the actual degree-12 scalar correction")

# Functional proportionality is checked on 1,X and the true two-node
# quadratic. Rank and live m0 are enforced in the separate real box.
m0,m1,m2,f,b,la,lb=symbols("m0 m1 m2 f b la lb")
L=[la+lb,la*f+lb*b,la*f*f+lb*b*b]
assert factor(L[2]-(f+b)*L[1]+f*b*L[0])==0
assert factor((L[2]*m0-L[0]*m2)-(f+b)*(L[1]*m0-L[0]*m1)+L[0]*(m2-(f+b)*m1+f*b*m0))==0
print("two original low moment equations certify the full quadratic source-functional proportionality")
