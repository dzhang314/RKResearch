"""Exact old B5 capability and no Radau height-halving collision."""
from pathlib import Path
from functools import reduce
import sys
import sympy as s
p=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(p/'erk12-beta-single-b6-rank-one-residue-ten'))
from rankone import rows, weights, H,T5,tree,Q,C,size
X=s.Symbol("X")

def nominals(A):
    G=tree(A,T5,H);M=s.Matrix(list(G.values())).T
    P=s.Matrix(5,len(T5),lambda i,j:int(size(T5[j])==i+1))
    ns=(P*s.Matrix.hstack(*M.nullspace())).columnspace()
    prim=[s.Poly(sum(v*X**(j+1)/(j+1)for j,v in enumerate(a)),X,domain=s.QQ)for a in ns]
    return M.rank(),M.col_join(P).rank(),len(prim),reduce(s.gcd,prim).monic().as_expr()
A=[[C(Q(v))for v in row.split()]for row in rows]
s0=nominals(A);s1=nominals(A+[[C(Q(v))for v in weights.split()]])
assert s0[:3]==(7,9,2) and s1[:3]==(8,9,1)
assert s.expand(s0[3]-X**2*(X-1))==0
assert s.expand(s1[3]-X**2*(X-1)**2*(X-s.Rational(1,2)))==0
R=462*X**5-1260*X**4+1260*X**3-560*X**2+105*X-6
assert s.gcd(R,R.subs(X,X/2))==1
print("Original V5 old/raw augmented ranks 7/9 and 8/9; exact nominal primitive gcds:")
print(s.factor(s0[3]),s.factor(s1[3]))
print("Exact Radau scale and half-scale polynomials are coprime.")
