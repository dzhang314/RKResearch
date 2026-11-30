"""Exact auxiliary determinants for the complete early-endpoint twin classification."""
from pathlib import Path
import runpy
import sympy as S
parent = Path(__file__).resolve().parent.parent
runpy.run_path(str(parent/'erk12-beta-onset-six-grade-nine-lock'/'check.py'))
X,v=S.symbols('X v')
q=S.Rational
T=lambda j,z:(1-z)*sum((i+1)*z**i for i in range(j+1))/((j+1)*(j+2))

z=[S.Poly(S.cancel((T(j,X)-T(0,X))/(1-X)**2),X)for j in range(1,4)]
assert [a.degree()for a in z]==[0,1,2]
def ortho(deg,w):
    moment=lambda j:q(S.factorial(w)*S.factorial(j+1),S.factorial(j+w+2))
    M=S.Matrix(deg,deg,lambda i,j:moment(i+j))
    assert M.det()
    b=M.inv()*S.Matrix([-moment(deg+i)for i in range(deg)])
    P=S.Poly(X**deg+sum(a*X**j for j,a in enumerate(b)),X)
    assert all(sum(P.nth(i)*moment(i+j)for i in range(deg+1))==0 for j in range(deg))
    return P
e,x=q(1,2),q(1,4)
J4,J5=ortho(4,1),ortho(5,1)
assert J4.eval(e) and not J5.eval(e) and J5.eval(x)
K4,K5=ortho(4,2),ortho(5,2)
D=K4.eval(e)*K5.eval(x)-K5.eval(e)*K4.eval(x)
assert D
g0,g1,g2=[T(j,v)for j in range(3)]
r0=(g0-g1)/2;r1=(g0+g1-2*g2)/6
assert S.factor(r1*g0-r0*g1)==(v-1)**4/72
assert S.expand(r1*(g1-v*g0)-r0*(g2-v*g1))==0
print('Exact ordinary Jacobi contacts:',J4.eval(e),J5.eval(x))
print('Exact doubly shifted Jacobi two-clock determinant:',D)
print('Second V8 donor spike determinant: (v−1)^4/72, forced next clock v.')
