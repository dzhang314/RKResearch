"""Check the fixed differential law and the original rational unit gate."""
from functools import reduce

from sympy import QQ
from sympy.polys.rings import ring

S, X = ring("X", QQ)
R, Z, r = ring("X,r", QQ)
D = 132*X**5 - 330*X**4 + 300*X**3 - 120*X**2 + 20*X - 1
F = X*D
f = S.from_dict({(i+1,):v/QQ(i+1) for (i,),v in F.items()})
assert D.evaluate(0,1)==1 and D.diff(0).evaluate(0,1)==20
assert not (42*f-X*(X-1)*F.diff(0)) % D
assert X*(1-X)*D.diff(0).diff(0)+2*(1-2*X)*D.diff(0)+40*D==0

D0 = D/132
inv, _, g = (X*F.diff(0)).gcdex(D0)
assert g==S.one and (inv*X*F.diff(0))%D0==S.one
def lift(p):
    return R.from_dict({(i,0):a for (i,),a in p.items()})
def ev(p,a):
    return sum(v*a**j for (j,),v in p.items())

T, rem = divmod(ev(D,r)*lift(D.diff(0))-ev(D.diff(0),r)*lift(D),Z-r)
assert not rem and T.degree(Z)<=4
T *= Z*Z
JT = R.from_dict({(i+1,j):v/QQ(i+1) for (i,j),v in T.items()})
U = (JT*lift(inv))%lift(D0)
P = R.drop(Z)
coeff = [P.from_dict({(k,):v for (j,k),v in U.items() if j==i}) for i in (2,3,4)]
assert tuple(v.degree() for v in coeff)==(3,2,1)
assert reduce(lambda a,b:a.gcd(b),coeff)==P.gens[0]-1
print("Exact original coefficient degrees 3,2,1, gcd r-1; fixed derivative identities passed.")
