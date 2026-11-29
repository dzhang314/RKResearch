"""The 75 possible 2-node terminal panels of the real 6-node left Radau rule."""
from fractions import Fraction as Q
from itertools import combinations
cs=[-6,105,-560,1260,-1260,462]
def g(x):return sum(c*x**j for j,c in enumerate(cs))
assert all(sum(Q(c,j+k+2)for j,c in enumerate(cs))==0 for k in range(5))
cs0=[98535,304535,562025,801986,960190]
s=[(Q(0),Q(0))]+[(Q(p,10**6),Q(p+1,10**6))for p in cs0]
assert all(g(a)*g(b)<0 for a,b in s[1:]) and all(v[1]<w[0]for v,w in zip(s,s[1:]))
add=lambda u,v:(u[0]+v[0],u[1]+v[1])
neg=lambda u:(-u[1],-u[0])
def mul(u,v):
 vals=[a*b for a in u for b in v];return min(vals),max(vals)
def sc(n,u):return mul((n,n),u)
one=(1,1);tests=0;gap=1
for z in s[1:]:
 for u,v in combinations(s,2):
  d=add(add(sc(6,mul(u,v)),neg(sc(3,mul(add(one,z),add(u,v))))),sc(2,add(add(one,z),mul(z,z))))
  assert d[0]>0 or d[1]<0
  gap=min(gap,min(map(abs,d)));tests+=1
assert tests==75 and gap>Q(1,500)
print('Left Radau quintic is x-orthogonal through degree four; five disjoint rational sign isolators.')
print('All',tests,'terminal 2-node variance moments miss zero; absolute separation everywhere > 1/500.')
