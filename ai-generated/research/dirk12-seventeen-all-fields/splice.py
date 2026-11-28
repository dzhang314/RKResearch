"""Fold a checked finite-field Boole reverse block into 17 actual stages."""
from fractions import Fraction as Q
from sys import argv
from pathlib import Path
import json
p=int(argv[1]);old=json.load(open(argv[2]));rev=json.load(open(argv[3]))
def value(x):
 x=Q(x);return x.numerator*pow(x.denominator,-1,p)%p
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))%p
s=pow(3,-1,p);a=[[s*value(x)%p for x in row]for row in old['A']];c=[s*value(x)%p for x in old['c']]
D=[[3**j*value(x)%p for x in row]for j,row in enumerate(old['decoder'])]
x=list(rev['x']);w=rev['w'];g=rev['G'];K=rev['K'];w0=rev['w0'];n=len(x);assert n==11
assert x[0]==1 and len(set(x))==n and not 0 in x
assert not any(v for i,row in enumerate(K)for j,v in enumerate(row)if j>i)
for j in range(12): assert (sum(b*pow(z,j,p)for z,b in zip(x,w))+ (w0 if j==0 else 0))%p==pow(j+1,-1,p)
for j in range(1,9): assert dot(g,[pow(z,j,p)for z in x])==0
W=[[b*pow(1-z,j,p)%p for z,b in zip(x,w)]for j in range(6)]
y=[1-z for z in x]
for i in range(n):
 k=K[i]
 assert dot(k,W[0])==W[1][i]
 assert dot(k,W[1])== W[2][i]*pow(2,-1,p)%p
 assert dot(k,W[2])==(W[3][i]*pow(3,-1,p)+g[i])%p
 assert dot(k,W[3])==(W[4][i]*pow(4,-1,p)+3*y[i]*g[i]*pow(2,-1,p))%p
 assert dot(k,g)==y[i]*g[i]*pow(2,-1,p)%p
copy=(5,7,8)
assert x[-3:]==[c[k]for k in copy][::-1]
for q in range(3):
 f=[pow(z,q+1,p)*((z-c[5])*(z-c[7])*(z-c[8]))%p for z in x]
 assert dot(f,[dot(k,W[4])for k in K])==dot(f,W[5])*pow(5,-1,p)%p
 assert not dot(f,[dot(k,[z*b%p for z,b in zip(x,g)])for k in K])
xf=x[::-1]
L=[[K[n-1-j][n-1-i] if j<=i else 0 for j in range(n)]for i in range(n)]
power=[[pow(z,j,p)for z in xf]for j in range(6)]
R=[r+[0]*n for r in a]
for i,z in enumerate(xf):
 m=[(pow(z,j+1,p)*pow(j+1,-1,p)-dot(L[i],power[j]))%p for j in range(6)]
 R.append([dot(m,[row[j]for row in D])for j in range(9)]+L[i])
B=[w0]+[0]*8+w[::-1];C=c+xf
assert [sum(r)%p for r in R]==C
for i,j in enumerate(copy):
 m=[0]*(9+n)
 for k in range(i+1):m[9+k]=L[i][k];m[copy[k]]=-L[i][k]
 assert R[9+i]==[(x+y)%p for x,y in zip(R[j],m,strict=True)]
for i,j in enumerate(copy):
 for row in R:row[j]=(row[j]+row[9+i])%p
 B[j]=(B[j]+B[9+i])%p
keep=[i for i in range(9+n)if i not in (9,10,11)];assert len(keep)==17
A=[[R[i][j]for j in keep]for i in keep];b=[B[i]for i in keep];c=[C[i]for i in keep]
assert [sum(row)%p for row in A]==c
assert not any(a for i,row in enumerate(A)for j,a in enumerate(row)if j>i)
assert A[0][0]==0 and 24*A[1][1]%p==1
Path(argv[4]).write_text(json.dumps(dict(characteristic=p,order=12,stages=17,A=A,b=b,c=c),separators=(',',':'))+'\n')
print('folded literal width17 over',p,'unscored physical rows',tuple(i for i,z in enumerate(b)if not z))
