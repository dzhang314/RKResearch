from two import *
import sys,itertools,os,json
from pathlib import Path
from functools import cache
path=Path(__file__).resolve().parent.parent/'dirk13-eight-plus-nine-hermite'
sys.path.insert(0,str(path));import branch as old
def liftq(t):return B(str(t[0]))
def actual(s,t):
 ff,ee,N,G,W,U,xnew,wnew=evalf(D(s),D(t),keep=True)
 A=[[liftq(q)*s for q in row]+[B(0)]*9 for row in old.A0];D0=[[liftq(q)/s**k for q in row]for k,row in enumerate(old.DD)]
 x=[z.q for z in xnew];w=[z.q for z in wnew];N=[[z.q for z in row]for row in N]
 E=[[z**k for k in range(6)]for z in x];J=[[z**(k+1)/(k+1)for k in range(6)]for z in x]
 for i,row in enumerate(N):
  v=[q-sum(n*h[j]for n,h in zip(row,E))for j,q in enumerate(J[i])]
  A.append([sum(v[k]*D0[k][j]for k in range(6))for j in range(8)]+row)
 cc=[liftq(q)*s for q in old.co]+x;b=[w[-1]]+[B(0)]*7+w
 assert all(0 in sum(row)-q for row,q in zip(A,cc))
 assert all(row[j]==0 for i,row in enumerate(A)for j in range(i+1,17))
 assert A[0][0]==0 and 0 not in A[1][1] and 0 in A[1][1]-s/8
 return A,b,cc
@cache
def parts(n,m=1):return [()]if not n else [(j,*v)for j in range(m,n+1)for v in parts(n-j,j)]
def replay(A,b,cc,exhaust=True):
 L=[[]];taps=[];den=[];first=None;words=[]
 for n in range(1,14):
  L.append([]);fail=0;small=None
  for p in parts(n-1):
   for tuples in itertools.product(*[itertools.combinations_with_replacement(L[k],p.count(k))for k in sorted(set(p))]):
    t=tuple(j for u in tuples for j in u);a=[B(1)]*17
    for j in t:a=[v*z for v,z in zip(a,taps[j])]
    d=n*prod(den[j]for j in t);er=sum(w*z for w,z in zip(b,a))*d-1
    if 0 not in er:
     fail+=1
     if first is None:
      first=n,t,er.str(14);print('first definitely nonzero true tree',first,'child trees',[words[j]for j in t],flush=True)
     if not exhaust:return n,first
    if n<=12:assert 0 in er,(n,t,er)
    words.append('('+''.join(words[j]for j in t)+')'if n<13 else '')
    L[n].append(len(den));den.append(d);taps.append([sum(u*v for u,v in zip(row,a))for row in A]if n<13 else None)
  print('grade',n,'total',len(L[n]),'proved nonzero by sign',fail,flush=True)
 assert first and first[0]==13
 return 13,first
if __name__=='__main__':
 l=[('0.3972518756858377','.5627747478357098'),('.6180126413605682','.48345294461252725')]
 for s,t in l:
  s,t=cert(s,t,'1e-61');A,b,c=actual(s,t);replay(A,b,c,exhaust=True)
