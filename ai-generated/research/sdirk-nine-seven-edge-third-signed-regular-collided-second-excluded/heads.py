"""Highest fourth-coefficient form: marked row times its predecessor at E infinity."""
from algebra import *
from itertools import combinations
def proof(C,Q):
 def h(f,d):return Bi({k:v for k,v in f.d.items()if sum(k)==d})
 def top(row,d):return [[[h(a,d)for a in ab]for ab in z]for z in row]
 def times(a,b):
  return [[sum((a[j][t]*b[k-j][s-t]for j in range(2)for t in range(2)if k-j in(0,1)and s-t in(0,1)),Bi(0))for s in range(3)]for k in range(3)]
 for name,A in [('cubics',C),('quartic',Q)]:
  p=top(A[-2],1);q=top(A[-1],2);r=[]
  for i,j in combinations(range(len(p)),2):
   b=times(p[i],q[j]);c=times(p[j],q[i]);r.append(all((v-w).is_zero()for t,h in zip(b,c)for v,w in zip(t,h)))
  print('top-E adjacent marked two-row full wedges',name,r,flush=True);assert all(r)
if __name__=='__main__':proof(*exact())
