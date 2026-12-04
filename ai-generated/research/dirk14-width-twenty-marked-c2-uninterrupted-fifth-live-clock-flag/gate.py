"""The exact positive moment pencil in the fixed fifth-clock resonance."""
import sys
from math import factorial
import sympy as s
mode=sys.argv[1]
assert mode in ("fast","direct")
t,q,h=s.symbols("t q h")
u=[24*(h-15)/((q-7)*(q-6)*(q-5)*(q-4)),
   12*(3*h-40)/((q-7)*(q-6)*(q-5)),
   12*(h-10)/((q-7)*(q-6)),h/(q-7),s.Integer(1)]
m=[s.Integer(1)]
for j in range(1,7):
    m.append(s.cancel(m[-1]*(j+1)/(j+1-q)))
if mode=="fast":
    assert all(s.cancel(sum(u[j]*m[j+k] for j in range(5)))==0 for k in range(3))
else:
    for sigma in range(-7,-2):
        beta=-sigma
        moms=[s.Rational(factorial(j+1)*factorial(beta-1)*factorial(beta+1),
             factorial(beta+j+1)*factorial(beta-1)) for j in range(7)]
        assert all(moms[j]==m[j].subs(q,sigma) for j in range(7))
        gram=s.Matrix(3,3,lambda i,j:moms[i+j])
        assert gram.det()>0
        ans=gram.inv()*s.Matrix([-moms[i+4]-u[3].subs(q,sigma)*moms[i+3] for i in range(3)])
        assert all(s.expand(ans[i]-u[i].subs(q,sigma))==0 for i in range(3))
D=1-27*t+225*t**2-825*t**3+1485*t**4-1287*t**5+429*t**6
cs=s.Poly(D,t)
assert all(cs.nth(j)==s.rf(-6,j)*s.rf(9,j)/(s.rf(2,j)*factorial(j)) for j in range(7))
print("The uninterrupted fifth endpoint gives a single positive Jacobi quartic pencil parameter.")
