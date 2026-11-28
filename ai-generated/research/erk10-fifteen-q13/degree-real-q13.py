#!/usr/bin/env python3
from fractions import Fraction as F
from pathlib import Path
import json,sys,sympy as S
from math import isqrt,lcm
Y=S.symbols("Y")
def poly(P):return S.Poly(sum(F(v)*Y**i for i,v in enumerate(P)),Y,domain=S.QQ)
def mod(q,p):
 q=F(q);return q.numerator*pow(q.denominator,-1,p)%p
def unit(q,p):
 q=F(q);return q.denominator%p and q.numerator%p
def at(P,x):
 r=F(0)
 for a in P[::-1]:r=r*x+F(a)
 return r
def mul(A,B):
 p,q=min(x*y for x in A for y in B),max(x*y for x in A for y in B)
 return p,q
def add(A,B):return A[0]+B[0],A[1]+B[1]
def neg(A):return -A[1],-A[0]
def scale(a,A):return mul((a,a),A)
def ia(P,x):
 Z=(F(0),F(0))
 for a in P[::-1]:Z=add(mul(Z,x),(F(a),F(a)))
 return Z
def sq(x):
 q=F(x);return q>=0 and isqrt(q.numerator)**2==q.numerator and isqrt(q.denominator)**2==q.denominator
def degeneration(T):
  P=poly(T['R'])
  Q0,Q1,Q2=map(poly,T['g'])
  A0,A1,A2=[poly(a[0])for a in T['a']]
  assert P.degree()==3 and P.LC()==Q2.as_expr()==A2.as_expr()==1
  d=PolyInts(P)
  for p in S.primerange(3,100):
    if d.LC()%p and not any(d.eval(i)%p==0 for i in range(p)):
      print("cubic irreducible: prime",p,"ascending residues",[int(d.nth(j))%p for j in range(4)])
      break
  else:raise AssertionError("no small irreducibility receipt")
  U=(Q1**2-4*Q0)%P;V=(A1**2-4*A0)%P
  N1=P.resultant(U);N2=P.resultant(V)
  for N in (N1,N2,N1*N2):
   assert not sq(N)
   p=next(p for p in S.primerange(3,300)if unit(N,p) and pow(mod(N,p),(p-1)//2,p)==p-1)
   print("nonsquare norm witness",p,mod(N,p),flush=True)
  return P
def PolyInts(P): return P.clear_denoms()[1].primitive()[1]
def real_receipts(B,P):
 T=B['relations']
 q=[str(u)for u in reversed(P.all_coeffs())]
 ab0,ab1=[T['a'][j][0]for j in (0,1)]
 I=list(map(lambda xy:tuple(map(F,xy)),[('-4.59109148573','-4.59109148572'),('0.06025018645','0.06025018646'),('0.87292555220','0.87292555221')]))
 assert all(at(q,l)*at(q,r)<0 for l,r in I)
 assert all(b<c for (a,b),(c,d)in zip(I,I[1:]))
 one=(F(1),F(1))
 for j,tt in enumerate(I):
  ds=add((F(1,2),F(1,2)),scale(F(7,4),tt))
  ap,ass=ia(ab0,tt),neg(ia(ab1,tt))
  DiscD=add(mul(ds,ds),scale(-F(4),tt))
  DiscH=add(mul(ass,ass),scale(-F(4),ap))
  assert DiscD[0]>0 and DiscH[0]>0
  if j==1:
   assert all(0<t[0] for t in (tt,ds,ap,ass)) and max(ds[1],ass[1])<2
   assert add(add(one,neg(ds)),tt)[0]>0 and add(add(one,neg(ass)),ap)[0]>0
  else:assert tt[1]<0 or ds[0]>2
 Cl=B['clocks']
 assert Cl[8]==[[['1/2','-7/4','0'],['1','0','0']],[['0','0','0'],['0','0','0']]]
 assert Cl[9]==[[['1','0','0'],['-1','0','0']],[['0','0','0'],['0','0','0']]]
 assert Cl[13]==[[['1','0','0'],['0','0','0']],[['-1','0','0'],['0','0','0']]]
 z=Cl[12]
 assert z[0][0]==[str(F(a)+(j==0))for j,a in enumerate(ab1)] and z[1][0]==['1','0','0'] and z[0][1]==z[1][1]==['0','0','0']
 for k,W in enumerate(Cl):
  if k in (8,9,12,13):continue
  value,*rest=[F(v)for z in W for q in z for v in q]
  assert not any(rest) and 0<=value<=1
 print("actual clocks recover d,e,a, hence tau; independent quadratic squareclasses imply generated field degree 12")
 print("three real cubic roots, both quadratic discriminants positive at all; exactly four in-step ordered real embeddings")
if __name__=="__main__":
 B=json.loads(Path(sys.argv[1]).read_text())
 real_receipts(B,degeneration(B['relations']))
