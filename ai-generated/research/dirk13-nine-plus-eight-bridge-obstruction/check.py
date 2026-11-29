#!/usr/bin/env python3
from sympy import *
from pathlib import Path
import json
from itertools import product,combinations_with_replacement
from functools import cache
from math import prod
x,t=symbols('x t');p=[diff(legendre(n,2*x-1),x) for n in (6,7)]
def alt(a,b):return factor(p[0].subs(x,a)*p[1].subs(x,b)-p[0].subs(x,b)*p[1].subs(x,a))
a,b=alt(t,3*t/2),alt(t,2*t);assert degree(gcd(a,b),t)==1 and gcd(a,b).subs(t,0)==0
print('older fixed-copy pencil subcase: primitive gcd of its 2 x 2 determinants equals t.')
M=Matrix(6,6,lambda i,j:Rational(1,(i+j+2)*(i+j+3)))
piv=[M[:k,:k].det()/(M[:k-1,:k-1].det()if k>1 else 1) for k in range(1,7)]
assert all(q>0 for q in piv)
print('positive degree-5 Gram pivots for X(1−X):',piv)
def rank_band(AA,DD,c,K,unit,k,out):
 @cache
 def parts(n,m=1):return [()]if n==0 else [(i,*v)for i in range(m,n+1)for v in parts(n-i,i)]
 def dot(r,w):return sum((a*b for a,b in zip(r,w)),K.zero)
 nz=[c[j]for j in (5,7,8)];B=[unit]
 for r in (K.zero,*nz):B=[a-r*b for a,b in zip([K.zero]+B,B+[K.zero])]
 lev=[[]];tap=[];g=[];st=[]
 for n in range(1,8):
  lev.append([])
  for pa in parts(n-1):
   for pr in product(*[combinations_with_replacement(lev[j],pa.count(j))for j in sorted(set(pa))]):
    cs=tuple(a for r in pr for a in r);v=[prod((tap[j][i] for j in cs),start=unit) for i in range(9)];d=n*prod(g[j] for j in cs)
    if n==7:
     f=[-dot(row,v)for row in DD]+[k(Rational(n,d))];q=[K.zero]*3
     for j in (2,1,0):
      q[j]=f[4+j]
      for i in range(5):f[i+j]-=q[j]*B[i]
     assert not any(f);beta=k(Rational(6,g[cs[0]]))if len(cs)==1 else K.zero;st.append([*q,beta])
    lev[n].append(len(g));tap.append([dot(row,v)for row in AA]);g.append(d)
 def rank(T):
  A=[r[:]for r in T];i=0
  for j in range(4):
   h=next((j0 for j0 in range(i,len(A))if A[j0][j]),None)
   if h is None:continue
   A[i],A[h]=A[h],A[i];q=A[i][j];A[i]=[v/q for v in A[i]]
   for h in range(i+1,len(A)):
    a=A[h][j];A[h]=[u-a*v for u,v in zip(A[h],A[i])]
   i+=1
  return i
 assert rank(st)==4 and rank([r for r in st if not r[-1]])==3
 print(out,': actual size-seven rows',len(st),'formal mode rank 4; rank 3 even with zero bridge coefficient.')
def main():
 D=Path(__file__).resolve().parent.parent
 old=json.loads((D/'dirk13-seventeen-one-exception-bridge/boole-old.json').read_text());K=QQ
 conv=lambda q:K.convert(Rational(q))
 rank_band([[conv(q)for q in r]for r in old['A']],[[conv(q)for q in r]for r in old['decoder']],[conv(q)for q in old['c']],K,K.one,conv,'original Boole bank')
 old=json.loads((D/'dirk13-jacobi-compatible-nine-old-bank/changed-bank.json').read_text());K=QQ.algebraic_field(CRootOf(33*x**4-132*x**3+168*x*x-72*x+8,0));cv=lambda q:K.convert(Rational(q));cvp=lambda P:sum((cv(v)*K.unit**i for i,v in enumerate(P)),K.zero)
 rank_band([[cvp(q)for q in r]for r in old['A']],[[cvp(q)for q in r]for r in old['D']],[cvp(q)for q in old['c']],K,K.one,cv,'Jacobi-compatible bank')
if __name__=='__main__':main()
