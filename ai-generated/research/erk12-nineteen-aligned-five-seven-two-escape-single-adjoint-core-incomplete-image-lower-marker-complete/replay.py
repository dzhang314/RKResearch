from itertools import permutations
from math import isqrt
import sympy as S

X = S.symbols("X")
D = 132*X**5 - 330*X**4 + 300*X**3 - 120*X**2 + 20*X - 1
assert S.expand(D + D.subs(X,1-X)) == 0
p0 = 491
assert all(p0 % j for j in range(2,isqrt(p0)+1))
D = S.Poly(D,X,modulus=p0)
roots = tuple(x for x in range(p0) if D.eval(x) % p0 == 0)
assert roots == (45,232,246,260,447)
assert all(D.diff().eval(x) % p0 for x in roots)
half = pow(2,-1,p0)
n = 0
for p,q in permutations(roots,2):
    t,x = p*half % p0,(1+q)*half % p0
    assert len({t,p,q,x}) == 4 and t not in roots and x not in roots
    M = S.Poly((X-p)*(X-q),X,modulus=p0)
    a = int(D.eval(t))*pow(int(M.eval(t)) % p0,-1,p0) % p0
    b = int(D.eval(x))*pow(int(M.eval(x)) % p0,-1,p0) % p0
    R = S.Poly(0,X,modulus=p0)
    for loc,val in ((t,a),(p,-4*a),(q,-4*b),(x,b)):
        basis = S.Poly(1,X,modulus=p0)
        for other in (t,p,q,x):
            if other != loc:
                basis *= S.Poly(X-other,X,modulus=p0)*pow((loc-other)%p0,-1,p0)
        R += val*basis
    gate = D-R*M
    assert gate.degree() == 5 and all(gate.eval(i) % p0 == 0 for i in (t,p,q,x))
    n += 1
assert n == 20
print("the fixed root reflection and all twenty four-score cubic gates replay exactly")
