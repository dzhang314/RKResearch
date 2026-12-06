"""Exact local shear and adjoint context algebra."""
import itertools
import sys
import sympy as s

mode = sys.argv[1] if len(sys.argv) == 2 else "standard"
assert mode in ("standard", "direct")
q1,q2,q3,u1,u2,u3,alpha,beta,gamma,delta = s.symbols(
    "q1 q2 q3 u1 u2 u3 alpha beta gamma delta")
q = s.Matrix([q1,q2,q3])
u = s.Matrix([u1,u2,u3])
one = s.ones(3,1)
Q = q1+q2+q3
S = s.Matrix([[1,0,0],[-u2/(u1-u2),u1/(u1-u2),0],[q1/Q,q2/Q,q3/Q]])
qnew = s.Matrix([0,0,Q])
def eq(a,b):
    if isinstance(a,s.MatrixBase) or isinstance(b,s.MatrixBase):
        D=s.Matrix(a)-s.Matrix(b)
        assert all(s.cancel(v)==0 for v in D)
    else:
        assert s.cancel(a-b)==0
eq(S*one,one)
eq(S.det(),u1*q3/((u1-u2)*Q))
if mode == "standard":
    eq(S.T.inv()*q,qnew)
else:
    eq(S.T*qnew,q)
eq(S*u,s.Matrix([u1,0,(q.T*u)[0]/Q]))
x = alpha*one+beta*u
y = gamma*one+delta*u
product = (S*x).multiply_elementwise(S*y)-S*x.multiply_elementwise(y)
eq((qnew.T*product)[0],
   beta*delta*((q.T*u)[0]**2/Q-(q.T*u.multiply_elementwise(u))[0]))
P=s.Matrix([[1,0],[q1/(q1+q2),q2/(q1+q2)]])
eq(P*s.ones(2,1),s.ones(2,1))
eq(P.det(),q2/(q1+q2))
eq(P.T*s.Matrix([0,q1+q2]),s.Matrix([q1,q2]))
Y = s.Symbol("Y")
def J(p):
    if mode=="standard":
        return s.integrate(p,Y).subs(Y,0)*(-1)+s.integrate(p,Y)
    return sum(c*Y**(i[0]+1)/s.Integer(i[0]+1) for i,c in s.Poly(p,Y).terms())
for n in range(4):
    for w in itertools.product("AY",repeat=n):
        p=s.Integer(1); d=s.Integer(0)
        for j,c in enumerate(w):
            assert d==0
            if c=="Y":
                p*=Y
            else:
                d=s.Poly(p,Y).nth(2)
                p=s.expand(J(p))
                if d:
                    assert j==n-1 and n==3
        assert s.degree(p,Y)==n
        if d:
            assert w[-1]=="A"
print("Verified causal triple and pair matrices, exact weighted product discrepancy, and all adjoint words through cost three.")
