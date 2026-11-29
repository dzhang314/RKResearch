from fractions import Fraction as Q
from math import lcm,prod
from pathlib import Path
import json,sys
o=json.load(open(sys.argv[1]));g=json.load(open(Path(__file__).resolve().with_name('boole-old.json')))
M=lambda s:[list(map(Q,r)) for r in s]
s=Q(o['scale']);A=[[s*q for q in row] for row in M(g['A'])];D=[[q/s**i for q in r] for i,r in enumerate(M(g['decoder']))];c=[s*Q(v)for v in g['c']]
x=list(map(Q,o['x']));w=list(map(Q,o['w']));w0=Q(o['w0']);K=M(o['K']);n=len(x)
X=x[::-1];Kf=[[K[n-1-j][n-1-i] if j<=i else Q(0) for j in range(n)] for i in range(n)]
B=[r+[Q(0)]*n for r in A]
for i,z in enumerate(X):
 err=[z**(m+1)/(m+1)-sum(a*y**m for a,y in zip(Kf[i],X)) for m in range(6)]
 B.append([sum(a*r[j]for a,r in zip(err,D)) for j in range(9)]+Kf[i])
weights=[w0]+[Q(0)]*8+w[::-1];clocks=c+X;copy=[5,7,8]
for j,k in enumerate(copy):
 v=[Q(0)]*(9+n)
 for i in range(j+1):v[9+i]+=Kf[j][i];v[copy[i]]-=Kf[j][i]
 assert B[9+j]==[a+b for a,b in zip(B[k],v)] and X[j]==c[k]
for i,k in enumerate(copy):
 for r in B:r[k]+=r[9+i]
 weights[k]+=weights[9+i]
keep=[j for j in range(9+n) if j not in (9,10,11)];AA=[[B[i][j] for j in keep] for i in keep];b=[weights[i] for i in keep];cc=[clocks[i] for i in keep];DL=lcm(*(v.denominator for r in AA for v in r),*(v.denominator for v in b))
assert [sum(r) for r in AA]==cc and not any(AA[i][j] for i in range(17) for j in range(i+1,17))
print('factorial-only width',len(AA),'denominator',DL,'diagonal',AA[0][0],AA[1][1]);Path(sys.argv[2]).write_text(json.dumps(dict(stages=17,order_checked=12,A=[list(map(str,r)) for r in AA],b=list(map(str,b)),c=list(map(str,cc)),common_denominator=DL),separators=(',',':'))+'\n')
