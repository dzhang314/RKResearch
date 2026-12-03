
import sympy as S
from flint import arb,ctx
from itertools import combinations
ctx.dps=80
Q=S.Rational
T=S.Symbol("T")
J6=S.Poly(S.jacobi(6,1,1,2*T-1),T).monic()
def B(z):
 q=Q(z)
 return arb(int(q.p))/int(q.q)
X=[]
for lo,hi in [
(".06412992574",".06412992575"),(".20414990928",".20414990929"),
(".39535039104",".39535039106"),(".60464960894",".60464960896"),
(".79585009071",".79585009073"),(".93587007425",".93587007426")]:
 assert J6.count_roots(Q(lo),Q(hi))==1
 X.append(B((Q(lo)+Q(hi))/2)+arb(0,B((Q(hi)-Q(lo))/2).upper()))
n=0
for ids in combinations(range(6),4):
 Y=[X[i]for i in ids]
 P=[arb(1)]
 for x in Y:
  P=[b-x*a for a,b in zip(P+[arb(0)],[arb(0)]+P)]
 for y in Y:
  v=sum(a*y**(j+1)/(j+1)for j,a in enumerate(P))
  assert abs(v).lower()>B(".0000238")
  n+=1
assert n==60
print("All 60 proper primitive tests of four-root Jacobi subhulls are strictly live.")
