from itertools import combinations
import sympy as S

T = S.Symbol("T")
x = (S.Rational(-3, 2), S.Rational(0), S.Rational(4, 7), S.Rational(5, 2))
basis = [T**j for j in range(8)]
mat = S.Matrix([row for a in x for row in
                ([p.subs(T, a) for p in basis], [S.diff(p,T).subs(T,a) for p in basis])])
assert mat.det() == S.prod((b-a)**4 for a,b in combinations(x,2)) != 0
assert len(basis) == 8 and 2*len(x) > len(basis)-1
print("Four distinct literal value-derivative sites have the exact degree-seven Hermite determinant.")

s,m,q = 13,6,7
k = q//2+1
assert s-m-q+k == 4
for rank in (5,6,7):
    matched = q-(s-m-rank)
    assert matched-k > 0
print("For every old defect rank at least five, seven-coordinate matching leaves a nonzero four-site kernel.")
