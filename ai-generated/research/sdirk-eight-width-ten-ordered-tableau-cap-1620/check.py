from pathlib import Path
from hashlib import sha256
from itertools import permutations
from math import prod
from flint import fmpz_mpoly_ctx as ZZ
D=Path(__file__).resolve().parent
pins=(D/'DEPENDENCIES.sha256').read_text().splitlines();assert len(pins)==7
for row in pins:
 h,k=row.split('  ',1);assert sha256((D/k).read_bytes()).hexdigest()==h
K=ZZ.get(('a','b','c','u','v','w'));a,b,c,u,v,w=K.gens()
def det(A):return sum((-1)**sum(i>j for k,i in enumerate(p)for j in p[k+1:])*prod(A[i][k]for i,k in enumerate(p))for p in permutations(range(3)))
assert det([[1,q,q*q]for q in(a,b,c)])==(b-a)*(c-a)*(c-b)
assert det([[1,a,u],[1,a,v],[1,b,w]])==(a-b)*(v-u)
assert max(x*y for x,y in ((1,2),(2,1),(3,1)))*540==1620
print('seven pinned antecedents; both exact three-site separating determinants, three clock ranks and the 1620 bound')
