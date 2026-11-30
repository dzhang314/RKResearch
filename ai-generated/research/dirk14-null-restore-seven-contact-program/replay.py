"""Exact signed projection and nonflat weight-split identities."""
from sympy import Matrix, Poly, Rational as Q, cancel, symbols

X=symbols("X")
W=X*(X-1)*(X-Q(1,3))*(X-Q(2,3))
I=lambda p:Poly(p,X).integrate().eval(1)
Gram=Matrix([[I(W*X**(i+j)) for j in range(3)] for i in range(3)])
assert Gram.det()==Q(1,21604060800)
P=[]
for j in range(3,8):
    q=Gram.inv()*Matrix([I(W*X**(i+j)) for i in range(3)])
    p=X**j-sum(u*X**i for i,u in enumerate(q))
    assert all(I(W*p*X**i)==0 for i in range(3))
    assert Poly(p,X).degree()==j and Poly(p,X).LC()==1
    P.append(p)
print("five independent signed-moment tests; exact live base Gram determinant")

rho, br, p, d, z0, za, j0, tf=symbols("rho br p d z0 za j0 tf")
# Here z0 and za are values of a scalar polynomial at 0 and 1.
f0=-rho*br/(1-rho)
f1=br/(1-rho)
assert cancel(f0+f1-br)==0
assert cancel(f0/6+f1*rho/6)==0
assert cancel(f1*(1-rho)*p-br*p)==0
B0=j0+p*(tf-6*za)
out=(1-rho)*B0+rho*z0/2+(rho/2+6*(1-rho)*p)*za
assert cancel(out-(j0+rho*((z0+za)/2-j0)+(1-rho)*p*tf))==0
print("changing the nonflat pair split preserves the scalar cofactor and every retained marked ratio")
