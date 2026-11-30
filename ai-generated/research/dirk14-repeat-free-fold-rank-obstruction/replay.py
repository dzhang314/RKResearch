"""Exact local algebra receipts for the fixed-fold rank obstruction."""
from sympy import Matrix, Poly, expand, resultant, symbols

x,a,b,c,d=symbols("x a b c d")
P=x**4+a*x**3+b*x**2+c*x+d
Q=P.diff(x)
F=[Poly(x**k*P,x)for k in range(3)]+[Poly(x**k*Q,x)for k in range(4)]
H=Matrix([[p.nth(i)for p in F]for i in range(7)])
assert expand(H.det(method="domain-ge")-resultant(P,Q,x))==0
print("Exact quartic test-space determinant: Res(P,P').")

alpha,beta,U,T,B03,c4,d4,lam=symbols("alpha beta U T B03 c4 d4 lam")
u0=U-alpha*T
b0=B03+alpha*c4
r=expand((U*U-beta*T)*b0-(beta*c4+U*B03)*u0
         -(alpha*U-beta)*(T*B03+U*c4))
assert r==0
print("Exact fourth-root identity after multiplying the fifth gate by lambda.")

h,p,q,M,C,B=symbols("h p q M C B")
F0=q*p-alpha*M
G0=p*C+M*B
w=alpha*C+q*B
Eq=h*q-F0
Vq=h*C-G0
assert expand(B*Eq-w*(h-p)+alpha*Vq)==0
assert expand(C*Eq-q*Vq-M*w)==0
print("Both centered fifth-contact identities passed.")
