from itertools import combinations,permutations
import sympy as S
from flint import nmod_mat
q=S.symbols("q:4")
p=101
def m(i):
 return -sum(pow((i+r+2)*(i+r+3),-1,p)*a for r,a in enumerate(q))
A=S.Matrix([[m(i+j) for j in (1,2,3)]for i in range(4)]+
           [[m(i+j+1)*pow(j+1,-1,p) for j in (1,2,3)]for i in range(3)])
F=[]
for r in combinations(range(7),3):
 d=S.Poly(A[list(r),:].det(),*q,modulus=p)
 if not d.is_zero:F.append(d)
assert len(F)==35
mon=[(i,j,k,3-i-j-k) for i in range(4) for j in range(4-i)
     for k in range(4-i-j)]
rows=[[int(f.coeff_monomial(x))%p for x in mon] for f in F]
assert len(rows)==35 and len(mon)==20
assert nmod_mat(rows,p).rank()==20
print("35 cubic determinant coefficients span all 20 homogeneous cubics over F_101.",flush=True)
