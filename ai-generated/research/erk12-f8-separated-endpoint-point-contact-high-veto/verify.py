"""Exact point-contact primitives, Jacobi correction, and missing-moment sign."""
from sympy import Matrix, Poly, QQ, Symbol, diff, expand, factor, integrate, prod, symbols
X, r, p, u, v = symbols("X r p u v")
I=lambda f,x:expand(integrate(expand(f),(X,0,x)))
h0=X*(X-p)
h1=h0*(X-p/2)
assert factor(I(h0,p))==-p**3/6
assert expand(I(h1,r)-r*r*(r-p)**2/4)==0
assert I(h1,p)==0
H=X**2*(X-p)**2*(X-u)**2
h=diff(H,X)
assert Poly(h,X).degree()==5 and all(h.subs(X,y)==0 for y in (0,p,u))
assert I(h,p)==I(h,u)==0
assert expand(I(h,v)-v*v*(v-p)**2*(v-u)**2)==0
print("Point contact: live contact moment, squared ratio witness and third-last primitive")

T=Symbol("T")
w=T*(1-T)
def I1(f):return integrate(expand(f),(T,0,1))
def J(n):
    M=Matrix([[I1(w*T**(i+j))for j in range(n)]for i in range(n)])
    b=Matrix([-I1(w*T**(i+n))for i in range(n)])
    c=M.inv()*b
    f=T**n+sum(c[i]*T**i for i in range(n))
    assert all(I1(w*T**j*f)==0 for j in range(n))
    return f
A,B,C=(J(n)for n in (4,5,6))
N4=I1(w*A*A)
omega=symbols("omega")
assert N4==I1(w*T**4*A)>0
R=C-omega*A/N4
assert all(I1(w*T**j*R)==0 for j in range(4))
assert I1(w*T**4*R)+omega==0
assert Poly(R,T).nth(6)==1 and Poly(B,T).nth(6)==0
print("Exact monic Jacobi norm N4 =",N4,"and shifted J6 coefficient -Omega/N4")

# Independent literal cardinal degree-twelve deficit, without assuming it is zero.
ts=[QQ(j,10)for j in range(11)]
P=prod(T-t for t in ts)
assert I1(P)==0
m=[I1(prod(T-u for j,u in enumerate(ts)if j!=i))/prod(t-u for j,u in enumerate(ts)if j!=i)
   for i,t in enumerate(ts)]
assert all(sum(a*t**j for a,t in zip(m,ts))==QQ(1,j+1)for j in range(12))
Omega=I1(T*P)
assert Omega and I1(T**12)-sum(a*t**12 for a,t in zip(m,ts))==Omega
b=symbols("b0:7")
Q=sum(a*T**j for j,a in enumerate(b))
D=(T-1)*T**5*Q
assert expand(I1(D)-sum(a*D.subs(T,t)for a,t in zip(m,ts)))==Omega*b[-1]
print("Actual nonzero degree-twelve quadrature error is exactly Omega times the leading coefficient")
