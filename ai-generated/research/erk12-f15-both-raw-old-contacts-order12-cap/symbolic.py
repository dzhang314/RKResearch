"""Original cardinal/tap and Fubini identities; no numerical ranks."""
from sympy import Matrix, Rational, factor, integrate, prod, symbols
A,B,S,t,x,u=symbols("A B S t x u", nonzero=True)
a,b,w=1-A,1-B,1-S
raw=[a,b,w,1]
def eq(x,y=0):
    assert factor(x-y)==0,(x,y)
kappas=[prod((x-c)/(d-c) for c in raw if c!=d) for d in raw]
for j in range(1,4):
    eq(sum((1-d)**j*L for d,L in zip(raw,kappas)),(1-x)**j)
print("original raw cardinal reconstruction: all three terminal-vanishing marks")
def J(t,D):
    return A*D*t/2-(A+D)*t**2/3+t**3/4
eq(integrate(u*(A-u)*(S-u),(u,0,t)),t*J(t,S))
eq(integrate(u*(A-u)*(B-u),(u,0,t)),t*J(t,B))
mb=A*A*(3*S-2*A)/(6*B*(S-B))
mw=A*A*(2*A-3*B)/(6*S*(S-B))
Db=B*(b-a)*(b-w);Dw=S*(w-a)*(w-b)
eq(B*mb+S*mw,A*A/2)
eq(B**2*mb+S**2*mw,A**3/3)
d3=B**3*mb+S**3*mw-A**4/4
eq(d3-Db*mb,-A*J(A,S))
eq(d3-Dw*mw,-A*J(A,B))
eq(J(A,S)*J(S,B)-J(A,B)*J(S,S),-A**2*S*(A-S)**2*(B-S)/24)
for D in (B,S):
    P=(1-x)*J(1-x,D)
    Q=(1-x)*(x-a)*(x-(1-D))
    eq(P.expand().coeff(x,4),Rational(1,4))
    eq(Q.expand().coeff(x,3),-1)
eq(-Rational(1,4)-Rational(1,9),-Rational(13,36))
print("quiet-two: original two column comparisons, real moment-error sign, undivided determinant")
def k(t):
    return Matrix([t/2,t**2/3,t**3/4])
def d(t):
    return Matrix([1,t,t**2])
eq(Matrix.hstack(k(S),d(S),k(t)).det(),S**2*t*(t-S)**2/24)
for j in range(3):
    eq(integrate(u**(j+1),(u,0,t)),t*k(t)[j])
print("reflected primitive/cardinal determinant: S^2*t*(t-S)^2/24")
