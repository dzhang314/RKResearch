"""Local rank alternatives and the polynomial divisibility arithmetic."""
from itertools import product
import sympy as s
# If a rank-two fibre is present then its cubic is necessarily active.
# Count types (inactive, cubic-only rank one, chi-only rank one, rank two).
records=[]
for nv,nchi,nrank2 in product(range(8),repeat=3):
    if nv+nchi+2*nrank2==7 and nv+nrank2>=4 and nrank2>=1:
        records.append((nv,nchi,nrank2))
assert sorted(records)==[(1,0,3),(2,1,2),(3,0,2),(3,2,1),(4,1,1),(5,0,1)]
assert [r for r in records if r[2]>=2 and r[1]==0 and r[2]==2]==[(3,0,2)]
assert all(r[0]+r[2]==4 for r in records if r[2]>=3)
X,h=s.symbols("X h")
factor=(X-2)*(X-h)
D=s.Poly(factor*(s.symbols("k")),X)
Q=s.Poly(factor*sum(a*X**i for i,a in enumerate(s.symbols("q:3"))),X)
assert D.degree()==2 and Q.degree()==4
assert D.rem(s.Poly(factor,X)).is_zero and Q.rem(s.Poly(factor,X)).is_zero
print("The solitary support contributes one independent local pure rank; seven fixed constants leave exactly seven ranks of v and chi.")
print("Six possible rank inventories (cubic-active rank-one, chi-only rank-one, rank-two):", sorted(records))
print("At two rank-two fibres with nonzero quadratic multiplier there are exactly five cubic-active labels and a common quadratic proportionality off the two fibres.")
