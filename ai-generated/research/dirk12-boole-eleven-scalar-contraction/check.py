"""Exact initial reverse-row test for the paid 11-site Boole contraction."""
from fractions import Fraction as Q
from itertools import permutations
from math import prod, factorial, gcd, lcm
import json,sys
j=json.load(open(sys.argv[1]))
X=[Q(0),*map(Q,j['x'])];W=[Q(j['w0']),*map(Q,j['w'])]
card={z:1/prod(z-v for v in X if v!=z) for z in X}
def unpaid(d):
 while (h:=gcd(d,factorial(12)))>1: d//=h
 return d
paid_zero=[]
for i, xi in enumerate(X):
 if xi in (Q(0),Q(1),Q(1,3),Q(1,2),Q(2,3)): continue
 li=-W[i]/card[xi]
 den=lcm(*( (wj+li*card[xj]).denominator for wj,xj in zip(W,X,strict=True)))
 if unpaid(den)==1: paid_zero.append(xi)
 else: assert unpaid(den)==17
assert set(paid_zero)=={Q(1,18),Q(17,18)}
lam=-W[X.index(Q(1,18))]/card[Q(1,18)]
assert lam==Q(-5831,4988459520)
print('paid possible node deletion:',sorted(paid_zero),'common shift',lam)
w={z:b+lam*card[z] for z,b in zip(X,W,strict=True)}
X=[z for z in X if w[z]]
assert len(X)==11 and all(sum(w[z]*z**i for z in X)==Q(1,i+1) for i in range(12))
den=lcm(*(w[z].denominator for z in X)); assert factorial(12)**10 % den==0
V=[z for z in X if z not in (0,1)]
g={z:1/(z*prod(z-v for v in V if v!=z)) for z in V}
g[Q(1)]=Q(0)
assert all(sum(g[z]*z**i for z in V)==0 for i in range(1,9))
print('eleven exact scalar nodes, denominator',den,'weights',[(str(z),str(w[z])) for z in X])

def solve(A,b):
 R=[list(r)+[v] for r,v in zip(A,b)]
 q=len(A[0]); i=0
 for k in range(q):
    p=next((p for p in range(i,len(R)) if R[p][k]),None)
    if p is None:continue
    R[i],R[p]=R[p],R[i]; R[i]=[x/R[i][k] for x in R[i]]
    for p in range(i+1,len(R)):
        R[p]=[x-R[p][k]*y for x,y in zip(R[p],R[i])]
    i+=1
 return all(any(r[:-1]) or not r[-1] for r in R)

def passed(q,cut):
 first=q[1]; a=w[first]*(1-first)**3/6/g[first]; z=q[-1]; y=1-z
 rows=[[w[t]*(1-t)**k for t in q] for k in range(4)]
 rhs=[w[z]*y,w[z]*y**2/2,w[z]*y**3/3+a*g[z],w[z]*y**4/4+3*y*a*g[z]/2]
 if cut==5:
    rows.append([a*g[t] for t in q]); rhs.append(y*a*g[z]/2)
 return solve(rows,rhs)
for cut in (4,5):
 good=[(p,q) for p,q in permutations(V,2) if passed((Q(1),p,q),cut)]
 print('required literal reverse row supports, cut',cut,'feasible',good)
 if cut==5: assert good==[(Q(2,3),Q(1,3))]
good3=[(p,q,r) for p,q,r in permutations(V,3) if passed((Q(1),p,q),5) and passed((Q(1),p,q,r),5)]
print('required literal reverse first three body supports:',good3)
assert good3==[]
