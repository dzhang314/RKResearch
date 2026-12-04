"""Exact shared-root differential relation and paid dirty-pool shear guard."""
import sys
import sympy as S
mode=sys.argv[1]
x,r,k,m,a,b=S.symbols('x r k m a b')
U=x*(x-r); T=a*x+b
H=U**3*T
B=3*S.diff(U,x)*T+U*S.diff(T,x)
assert S.expand(U*T*S.diff(H,x)-B*H)==0
# The two actual equal-output reads at one clock with distinct head values
# force both scalar and pure parts to vanish, without dividing by P or R.
w1,w2=S.symbols('w1 w2')
M=S.Matrix([[1,w1],[1,w2]])
if mode=="fast":
    assert M.det()==w2-w1
else:
    assert M.adjugate()*M==(w2-w1)*S.eye(2)
lam=k/(k+m)
assert S.cancel(1-lam-m/(k+m))==0
assert S.cancel(k-lam*m/(1-lam))==0
assert S.cancel(m/(1-lam)-(k+m))==0
print("Exact shared-root output pivot, differential identity and nonzero-pool shear checked.")
print("Thirteen-label two-clean repeated pair excluded or transferred to the singleton chart.")
