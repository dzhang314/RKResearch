"""Exact rational polynomial checks independent of the outward tableau arithmetic."""
from sympy import Matrix, Rational as Q, cancel, expand, integrate, symbols

X,A,B,S,m0,delta,E,H = symbols("X A B S m0 delta E H")
J=X**5-5*X**4/2+25*X**3/11-10*X**2/11+5*X/33-Q(1,132)
w=X*(1-X)
integ=lambda f:integrate(expand(f),(X,0,1))
xi=integ(w*J*J)
assert xi==Q(1,9513504)
assert J.subs(X,Q(1,2))==0
assert all(integ(w*J*X**j)==0 for j in range(5))
for i in (0,1):
    L=X**(i+1)*J
    for j in range(3):
        assert integ((1-X)*X**j*L)==0
    for j in range(6):
        assert integ(X**j*L)-integ(L)==sum(
            -integ((1-X)*X**k*L) for k in range(j))
    assert integ((1-X)*X**4*L)==(xi if i==1 else 0)
# Product of off-old factors (X-a)(X-b)(X-1); X-1 moment basis.
F=expand((X+A)*(X+B))
assert F==expand(X**2+(A+B)*X+A*B)
# Balance determinant with the original live weights included.
balance=A*(3*B-2*A)*(delta+B*m0)-B**2*(delta+A*m0)
assert expand(balance-(B-A)*((2*A-B)*delta+2*A*B*m0))==0
Ar=B*delta/(2*(delta+B*m0))
assert cancel(balance.subs(A,Ar))==0
assert cancel(E+(A+B)*delta+A*B*m0-(E+3*B*delta/2)).subs(A,Ar).cancel()==0
assert (E+3*B*delta/2).subs(B,2*(H-E)/(3*delta)).expand()==H
# Exact normalized moments of the original strict raw matrix.
T=Matrix([[A,B,S,0]])
M=Matrix([
    [0,0,0,0],
    [A**2*(A-B)/B**2,0,0,0],
    [A**2*(3*B-2*A)/(2*S*B),B**2/(2*S),0,0],
    [0,0,0,0],
])
for i in range(3):
    M[3,i]=T[i]-sum(M[j,i] for j in range(3))
D=[]
for j in range(3):
    d=Matrix([[t**j if j else 1 for t in T]])*M-Matrix([[t**(j+1)/(j+1)for t in T]])
    D.append(d.applyfunc(cancel))
assert D[0]==Matrix([[0,0,0,0]])
assert D[1]==Matrix([[0,0,-S**2/2,0]])
assert all(cancel(D[2][i]-(S*S-2*S*B/3)*M[2,i])==0 for i in (0,1))
assert D[2][2:]==[-S**3/3,0]
# For the reflected cardinals j=0,1,2: c^j is exactly interpolated
# on the three original off-old nodes, without use of the contact.
x,a,b=symbols("x a b")
C=((x-b)*(x-1)/((a-b)*(a-1)),
   (x-a)*(x-1)/((b-a)*(b-1)),
   (x-a)*(x-b)/((1-a)*(1-b)))
for j in range(3):
    assert cancel(sum(y**j*p for y,p in zip((a,b,1),C,strict=True))-x**j)==0
print("exact rational: Jacobi orthogonality and norm 1/9513504; offset/balance factor and opposite-feed adjoints")
print("exact rational: three reflected cardinals and low pure-moment corrections")
