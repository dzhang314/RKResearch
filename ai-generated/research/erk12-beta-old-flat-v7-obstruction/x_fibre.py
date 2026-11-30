"""Literal old x choices where the actual grade-five leakage is proportional to E1."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-no-literal-e-quadratic-starter'))
from quad_early import *
import sympy as S
X=S.symbols('X');R=18*X*X-17*X+3
A0=[[Q(t)for t in row.split()]for row in rows];BB=[Q(t)for t in weights.split()];cc=list(map(sum,A0));G5=shape(A0,T5)
def E(t):
    if size(t)<5:return 0
    return dot(BB,[c*(5*dot(a,G5[t][:i])-c**5)for i,(a,c)in enumerate(zip(A0,cc,strict=True))])
M=S.Matrix([v+[E(t)]for t,v in G5.items()]);RHS=S.Matrix([X**size(t)/size(t)for t in G5]);piv=M.T.rref()[1]
assert M.rank()==8 and len(piv)==8
L=M.T.nullspace(); polys=[S.factor((v.T*RHS)[0])for v in L]
assert S.cancel(S.gcd_list(polys)/ (X**2*(X-1)*R)).is_Rational
assert S.gcd_list(polys)!=0
U=M[list(piv),:].inv()*RHS[list(piv),:]
RX=[S.rem(S.expand(v),R,X)for v in U]
assert all(not S.rem(S.expand(v),R,X)for v in M*S.Matrix(RX)-RHS)
assert S.gcd(R,RX[-1])==1

def data():
    return [[Q(str(S.Poly(u,X).nth(i)))for i in range(2)]for u in RX]

if __name__=='__main__':
    print('Exact old x taps and readout coefficient, as degree-one residues:',RX)
    print('Actual normalized old scalar moments:',[dot(BB,[c**j for c in cc])for j in range(7)])
    print('Loss condition gcd:', S.factor(S.gcd_list(polys)))
    print('Actual d_H=Λ(X H) at x:', S.invert(-5*RX[-1],R,X))
