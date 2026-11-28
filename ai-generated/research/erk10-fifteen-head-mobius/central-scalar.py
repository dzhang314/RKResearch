#!/usr/bin/env python3
"""Exhaustive projective local test at a specified (c,f) with no turn on R,tau poles."""
import sys
sys.path.insert(0,sys.argv[2])
from inverse_chart import *
from sympy import Poly, factorint, QQ, symbols, primerange
from sympy.polys.fields import field
from math import gcd,lcm
from functools import reduce
rv,tv=symbols("R tau")
def pol(b):return Poly(b.as_expr(),rv,tv)
def make_square(polynomial):
 P=pol(polynomial)
 d,m=P.clear_denoms()
 q=math_prod(p**((e+1)//2)for p,e in factorint(int(d)).items())
 S=P*q*q
 assert all(v.is_Integer for v in S.coeffs())
 g=reduce(gcd,(int(c) for c in S.coeffs()),0)
 u=math_prod(p**(e//2)for p,e in factorint(g).items())
 assert u
 return S.mul_ground(F(1,u*u)),F(q,u)
def math_prod(xs):
 p=1
 for x in xs:p*=x
 return p
def data(c,f):
 K,R,t=field('R tau',QQ)
 P=[t,-c+(delta(c)-1)/c*t,F(1)]
 C,Del,Ns,Np,KV,H,T,W=linear_head(c,P,f,R)
 P0=pol(C/R).clear_denoms()[1].primitive()[1]
 P1,q1=make_square(H/(R*R));P2,q2=make_square(T)
 P3,q3=make_square((c-(delta(c)-1)*t/c)**2-4*t)
 return [P0,P1,P2,P3],[q1,q2,q3]
def array(P):
 m,n=P.degree_list()
 return [[int(P.nth(i,j))for j in range(n+1)]for i in range(m+1)]
def evalh(L,u,v,md):
 a,b=u;c,d=v
 fn=lambda x,j:pow(x,j,md)
 M,N=len(L)-1,len(L[0])-1
 return sum(q*fn(a,i)*fn(b,M-i)*fn(c,j)*fn(d,N-j)
 for i,row in enumerate(L)for j,q in enumerate(row))%md
def lift(q,md,p):
 if q[1]==1:return[(q[0]+md*j,1)for j in range(p)]
 return [(1,q[1]+md*j)for j in range(p)]
def cells(P,p,k,B=None):
 m=p**k;sq={x*x%m for x in range(m)}
 if k==1:
  points=[(a,1)for a in range(p)]+[(1,0)]
  pairs=((a,b)for a in points for b in points)
 else:
  pairs=((a,b)for u,v in B for a in lift(u,m//p,p)for b in lift(v,m//p,p))
 return [(u,v)for u,v in pairs if not evalh(P[0],u,v,m)and all(evalh(Q,u,v,m) in sq for Q in P[1:])]

def main():
 c,f=F(1,2),F(22,39)
 PP,sc=data(c,f)
 P=list(map(array,PP))
 print("fixed c=1/2 f=22/39 with exact head/tail/inner square scales",sc,flush=True)
 B=[]
 for k in range(1,4):
  B=cells(P,13,k,B)
  print("level",k,"cells",B,flush=True)
  if k==2:
   assert B==[((129,1),(118,1))]
 assert len(B)==7
 u,v=B[0]
 values=[evalh(p,u,v,13**3)for p in P]
 j=int(PP[0].diff(tv).eval({rv:u[0],tv:v[0]}))%13
 assert u==(467,1) and v==(1301,1)
 assert values==[0,1521,1258,4] and j==11
 assert 119*pow(466,-1,13**3)%13**3==467
 print("smooth scalar cell with R=119/466: C_tau mod13 =",j,
       "; C,H,T,I mod2197 =",values,flush=True)
 print("head square valuation 2 with unit 9; inner and late are units of square residues 4 and 10",
       flush=True)
if __name__=="__main__":main()
