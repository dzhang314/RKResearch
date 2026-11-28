#!/usr/bin/env python3
from scalars import *
from itertools import permutations

def cofactor_line(W,n):
 C=tuple(x for x in W if x)
 R=[I(x*Hprime(C,x))for x in C]
 A=[[((W[x]*pow(x,k,p)) if x!=1 else 0)%p for x in C]+[1]for k in range(5)]
 A += [[r*pow(x,k,p)%p for x,r in zip(C,R)]+[0]for k in range(n-5)]
 d,E=mat(A)
 assert d==n and all(E[i][i]for i in range(n))
 L=tuple(-b[-1]%p for b in E)
 assert all(L)
 # Last column is the total weighted endpoint dual, normalized to one;
 # the endpoint component in L is on the *other* physical endpoint copies.
 z=[]
 for w in range(1,13):
  first=(1-(W[1]-w)*L[0])*I(w)%p
  Z=(w*first*first+(W[1]-w)*L[0]*L[0])%p
  s=(Z+sum(W[x]*a*a*I(x)for x,a in zip(C[1:],L[1:])))%p
  if not s:
   L0=(1+sum(W[x]*a*I(x)for x,a in zip(C[1:],L[1:])))%p
   S0=(Z+sum(W[x]*(a*I(x))**2 for x,a in zip(C[1:],L[1:])))%p
   k=sum(r*l*I(x)for x,r,l in zip(C,R,L))%p
   z.append((w,first,L0,S0,k))
 assert len(z)==1 and z[0][:2]==(10,0)
 return C,R,L,z[0]

def diff_square(W):
 C=tuple(x for x in W if x)
 return sum((x-1)*I(W[x]*Hprime(C,x)**2)for x in C[1:])%p

def tails(W,C,G):
 R={(1-x)%p:W[x]*I(g)%p for x,g in zip(C,G)if x!=1 and W[x]}
 T=[]
 for z,x,t in permutations(R,3):
  s=[0]+[-R[z]*pow(z,j+1,p)*I(j+1)%p for j in range(1,4)]
  f=lambda a,j:(R[a]*pow(a,j+1,p)*I(j+1)+s[j])%p
  if f(x,2)!=z*f(x,1)%p:continue
  d=(z*f(x,2)-f(x,3))*I(x-z)%p
  ts=f(t,3)+(t-z)*d
  if (ts-(z+x)*f(t,2)+z*x*f(t,1))%p:continue
  T.append((z,x,t,d))
 return T
def go():
 W=quads(6);assert len(W)==1
 W=W[0];print('six-label pure square difference',diff_square(W));assert diff_square(W)==1
 C,R,L,Q=cofactor_line(W,6)
 print('six-label leak line',L)
 D={(1-x)%p:W[x]*I(g)%p for x,g in zip(C,R)if x!=1}
 A=lambda y:(y**3*I(3)-y*y*I(2))%p
 B=lambda y:(y**4*I(4)-y**3*I(3))%p
 J=[(z,x)for z,x in permutations(D,2)
     if not (D[x]*(B(x)-z*A(x))-D[z]*(B(z)-z*A(z)))%p]
 print('six-label hidden-sum differenced terminal',D,J);assert not J
 R7=quads(7)
 data=[]; diff=[];Ts=[]
 for j,W in enumerate(R7,1):
  C,R,L,Q=cofactor_line(W,7)
  print('seven-label',j,'visible line',L,'first endpoint exception',Q)
  if all(W[x]for x in C):diff.append(diff_square(W))
  data.append((j,W[0],C,[W[x]for x in C],R,L))
  Ts += [(j,*t) for t in tails(W,C,R)]
 assert diff==[2,6,1]
 assert Ts==[(3,12,3,6,6)]
 print('seven-label one-line square differences',diff)
 print('seven-label charged hidden-sum terminal shapes',Ts)
 with open('mesh7.txt','w')as f:
  print(len(data),file=f)
  for j,W0,C,W,R,L in data:
   print(j,W0,file=f)
   for row in (C,W,R,L):print(*row,file=f)
if __name__=='__main__':go()
