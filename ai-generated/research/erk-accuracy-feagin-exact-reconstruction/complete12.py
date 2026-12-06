"""Choose six explicit rational free parameters in the exact Feagin12 chart.
Only these free values approximate source values. All other coefficients are
solved algebraically; a separate all-tree audit is mandatory.
"""
from feagin12 import *
from fractions import Fraction
def complete():
 f,c,b,pairs=clockweight12();z=json.load(open('linear-solution12.json'));keys=[tuple(x)for x in z['keys']];free=z['free']
 rows=[(i,{j:tuple(map(Q,a))for j,a in R},tuple(map(Q,y)))for i,R,y in z['pivots']]
 N=len(free);assert N==6
 # Use the exact six freely selectable entries listed in primary §8.
 locations=[(11,9),(11,10),(17,9),(19,13),(24,14),(24,17)]
 indices=[keys.index(x)for x in locations]
 # Recover the affine map from the six internal pivots to these six
 # primary free entries; invert it exactly over the algebraic field.
 w0=solve(f,rows,{j:f.zero for j in free})
 u=[]
 for j in free:
  w=solve(f,rows,{k:f.c(k==j)for k in free});u.append({k:f.sub(v,w0[k])for k,v in w.items()})
 src=json.load(open('source-decimals12.json'));z0=[Q(src['A'][i][j])for i,j in locations]
 targets=[Q(str(Fraction(str(v)).limit_denominator(10**8)))for v in z0]
 Eq=[(('specified-primary-free',*loc),{j:u[j][k]for j in range(N)if any(u[j][k])},f.sub(f.c(v),w0[k]))for loc,k,v in zip(locations,indices,targets)]
 P,F0=eliminate(f,Eq,N);assert not F0,'paper listed free parameter coordinates dependent on chart'
 q=solve(f,P,{});a=solve(f,rows,{k:q[i]for i,k in enumerate(free)})
 assert all(a[j]==f.c(v)for j,v in zip(indices,targets))
 A=[[f.zero]*i for i in range(25)]
 for k,(i,j)in enumerate(keys):A[i][j]=a[k]
 T=tuple(map(tuple,A)),b;assert clocks(f.r,T)==c
 A0=[Q(a)for r in src['A']for a in r];err=discrepancy(f,[a for r in T[0]for a in r],A0)
 print('nearby exact free values',list(zip(locations,list(map(str,targets)))),'max discrepancy',err,flush=True)
 R={'coordinates':locations,'chosenExactRational':list(map(str,targets)),'sourceDecimalValues':list(map(str,z0)),
  'maxFreeDifference':float(max(abs(x-y)for x,y in zip(targets,z0))),'maxCoefficientDifferenceUpper':err,
  'rank':len(rows),'variables':len(keys),'scope':'Six explicitly rational free parameters, intentionally not a claim to recover the original optimized twelve-order decimal table. Full independent rooted-tree verification.'}
 dump('feagin12-free-parameters.json',R)
 dump('feagin12-exact-tables.json',{'Feagin12-nearby':dict(order=12,family='Feagin',**mixed_store(f.r,T))})
 # Cheap exact early audit before the full long run.
 from algebra import exact_weights
 D,W=exact_weights(f.r,T,9)
 assert all(f.scale(w,fac(t))==f.c(D**n)for n,row in enumerate(W,1)for w,t in zip(row,trees(n)))
 print('exact order≤9 preliminary passed',flush=True)
if __name__=='__main__':complete()
