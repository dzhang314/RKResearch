"""Exact chronology and the rank-one invariance on a genuine rational frame."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import prod
import os
from pathlib import Path
import sympy as S

here=Path(__file__).resolve().parent
dep=here.parent/"erk12-f11-four-bad-aligned-order10"
if not dep.exists():
    dep=Path(os.environ["RK_RESEARCH_DIR"])/dep.name
m=(dep/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()==(here/"prior.sha256").read_text().strip()
for line in m.decode().splitlines():
    h,n=line.split()
    assert sha256((dep/n).read_bytes()).hexdigest()==h

T=list(map(F,("4/5","12/13","3/7","5/11","2/3","7/13","3/5","0")))
O=list(map(F,("-1/31","3/34","2/23","-3/49","8/11","7/37","-9/50","0")))
assert O[-2]==-T[-2]**2/2
dot=lambda a,b:sum(u*v for u,v in zip(a,b,strict=True))
def interp(p,x):
    return sum(v*prod((x-y)/(u-y)for j,(y,_) in enumerate(p)if j!=i)
               for i,(u,v) in enumerate(p))
def chron(tap):
    q={2:[],3:[]}; l={0:[],1:[],2:[]}
    ql={2:3,3:4}; ll={0:3,1:4,2:4}; out=[]
    A=[[F(0)]*8 for _ in range(8)]
    for i in range(6,-1,-1):
        r=T[i+1:7]; w=O[i+1:7]
        M=[r]; R=[T[i]**2/2+O[i]]
        for k in q:
            if len(q[k])==ql[k]:
                M.append([a**k for a in r])
                R.append(T[i]**(k+1)/(k+1)+O[i]*interp(q[k],T[i]))
        for k in l:
            if len(l[k])==ll[k]:
                M.append([a*b**k for a,b in zip(w,r,strict=True)])
                R.append(O[i]*interp(l[k],T[i]))
        n=len(r)
        if n>len(M):v=[(R[0]-r[-1]*tap)/r[0],tap]
        elif n:
            H=S.Matrix(M[:n])
            assert H.det()
            v=list(map(F,H.inv()*S.Matrix(R[:n])))
        else:v=[]
        for j,a in zip(range(i+1,7),v,strict=True):A[j][i]=a
        A[-1][i]=T[i]-sum(v)
        for j in range(n,len(R)):
            if i!=6:out.append(dot(M[j],v)-R[j])
        for k in q:
            if len(q[k])<ql[k]:q[k].append((T[i],(dot(v,[a**k for a in r])-T[i]**(k+1)/(k+1))/O[i]))
        for k in l:
            if len(l[k])<ll[k]:l[k].append((T[i],dot(v,[a*b**k for a,b in zip(w,r,strict=True)])/O[i]))
    return A,out

A,r=chron(F(0))
B,s=chron(F(5,7))
assert len(r)==len(s)==3 and r==s and all(r)
a=[F(0)]*5+[-T[6]/T[5],F(1),T[6]/T[5]-1]
b=[w*(t-T[5])*(t-T[6])for t,w in zip(T,O,strict=True)]
assert sum(a)==dot(a,T)==0 and b[5:]==[0,0,0]
assert all(B[i][j]-A[i][j]==F(5,7)*a[i]*b[j]/b[4]for i,j in product(range(8),repeat=2))
assert all(not a[i]*b[j]for i,j in product(range(8),repeat=2)if i<=j)
print("two exact chronological solves with different physical taps differ by the specified strict rank-one update")
print("all three nonzero original late residuals are identical; no early tap sensitivity")
