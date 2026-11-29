#!/usr/bin/env python3
from pathlib import Path
import runpy
from itertools import permutations
from math import prod
p=9371;r=9226;D=Path(__file__).resolve().parent
q=runpy.run_path(str(D/'rank-eight.py')); roots,rank,b,red,val=(q[k]for k in ('roots','rank','b','red','val'))
def solve(M,v):
 m=len(M);A=[list(a)+[c]for a,c in zip(M,v)]
 for i in range(m):
  a=next(k for k in range(i,m)if A[k][i]%p);A[i],A[a]=A[a],A[i]
  z=pow(A[i][i],-1,p);A[i]=[v*z%p for v in A[i]]
  for k in range(m):
   if k!=i:
    z=A[k][i];A[k]=[(v-z*q)%p for v,q in zip(A[k],A[i])]
 return [a[-1] for a in A]
def main():
 sc=runpy.run_path(str(D/'release-scale.py'));f=sc['detpoly'](15);reg=sc['detpoly'](12,'six');other=sc['detpoly'](12,'another');S=sc['S']
 assert f.is_irreducible and f.count_roots(0,S.oo)==7 and f.count_roots(Q(9,95),Q(11,116))==1
 assert S.gcd(f,reg).degree()==S.gcd(f,other).degree()==0
 assert int(f.eval(r))%p==0 and int(reg.eval(r))%p!=0 and int(other.eval(r))%p!=0
 ee=red(b.e);hpts=roots+[ee,1];bb=solve([[pow(j,k,p)for j in roots]for k in range(6)],[red(b.mu[k]-(b.b0 if k==0 else 0))for k in range(6)])+[red(b.be),red(b.bt)]
 assert all(bb)
 def B(x):return x*(x-r)*(x-3*r*pow(2,-1,p))*(x-2*r)%p
 vv=[val(b.vp,x)for x in roots]+[red(b.ve),red(b.vt)]
 fs=[[pow(x,k,p)*B(x)%p for x in hpts]for k in range(4)]+[vv,[u*x%p for u,x in zip(vv,hpts)]]
 ge=red((1-b.e)**3/6);Gr=solve([list(h[:6])for h in fs],[(-h[6]*bb[6]*ge)%p for h in fs]);g=[u*pow(w,-1,p)%p for u,w in zip(Gr,bb)]+[ge,0]
 assert sum(u*x**4*B(x)for u,x in zip(Gr+[bb[6]*ge%p],hpts))%p==0
 assert sum(u*x*x*v for u,x,v in zip(Gr+[bb[6]*ge%p],hpts,vv))%p!=0
 for o in permutations(range(6)):
  idx=[*o,6,7];x=[hpts[i]for i in idx];y=[(1-v)%p for v in x];gg=[g[i]for i in idx];v=[vv[i]for i in idx]
  M=[]
  for j in range(5):
   for l in range(j+3,8):
    sn=[j,j+1,j+2,l];delta=sum(gg[k]*pow(prod(y[k]-y[i]for i in sn if i!=k)%p,-1,p)for k in sn)%p
    f0=[B(x[j])*pow(x[j],k,p)%p for k in range(3)]+[v[j]]
    M.append([*f0,*(delta*e%p for e in f0)])
  assert rank(list(zip(*M)))==8
 print('irreducible degree-15 polynomial has seven positive real roots and a simple designated interval.')
 print('Degree-12 regular minor and the second true contraction polynomial are coprime to it.')
 print('At its root 9226 modulo 9371 the eight repair equations have rank 8 for all 720 clock orders.')
 print('Hence at each isolated real scale the true c^8 test is paid; the still necessary c^2 A(c^5) test fails.')
from fractions import Fraction as Q
if __name__=='__main__':main()
