"""Polynomial exact occupied-clock wedges and padded interpolation over the three original shift fields."""
from pathlib import Path
import sys
from flint import *
from functools import reduce
from time import monotonic
R=Path(__file__).resolve().parent
sys.path.insert(0,str(R.parent/'sdirk-eight-depth-nine-unequal-ratios-finite-diagonals'))
import quartic as qs
s=qs.m;G=qs.original()
from math import lcm,factorial,gcd
from itertools import combinations
import json,os
# Ascending integer irreducible shift polynomials.
FACES=[[-2,1,4],[-4,-6,16,14,-9,1],[2,1,-8,2]];Z=fmpz_poly;Q=fmpq_poly;Y=Q([0,1])
def normalize(z):
 c=reduce(gcd,(int(n)for v in z for s in v for n in s),0);return [[a//c for a in row]for row in z]
def basis(w,f):
 m=f.degree();d=w.to_dict();g,u,v=w.degrees();X=[Q([1])]
 for _ in range(u):X.append((X[-1]*Y)%f)
 den=lcm(*(int(a.denom())for a in X));T=[list((x*den).numer())for x in X];r=[[[0]*(g+1)for k in range(v+1)]for j in range(m)]
 for (i,j,k),a in d.items():
  for l,n in enumerate(T[j]):r[l][k][i]+=n*a
 return normalize([[Z(q)for q in L]for L in r])
def columns(j):
 C=fmpz_mpoly_ctx.get(('g','u','v'));g,u,v=C.gens();co,M=s.core(g,u,v);sw=lambda z:C.from_dict({(i,k,j):t for (i,j,k),t in z.to_dict().items()});tw=lambda r:[r[i]for i in [0,2,1,3]];assert [sw(z)for z in M[0]]==tw(M[0])and [sw(z)for z in M[1]]==tw(M[1])and [sw(z)for z in M[2]]==tw([a-b for a,b in zip(M[1],M[2])]);a=g*(1+j*u);rows=[(z[0]+z[1]*a,z[2]+z[3]*a)for z in M]
 h=g**4*v**3*(v-1)**2*(v-2);hs=[]
 for i in range(2):
  for l in range(i+1,3):
   r,rem=divmod(rows[i][0]*rows[l][1]-rows[i][1]*rows[l][0],h);assert rem.is_zero();hs.append(r)
 return [basis(w,Q(FACES[j]))for w in [*hs,G]]
def weights(f,n):
 h=[];P=Q([1])
 for i in range(n+1):P*=Y-i
 for i in range(n+1):h.append(((P//(Y-i))%f)/((-1)**(n-i)*factorial(i)*factorial(n-i)))
 den=lcm(*(int(t.denom())for t in h));return [[int((q*den)[j])for j in range(f.degree())]for q in h]
def pad(A,B,m,n):
 a,b=A.degree(),B.degree()
 if a<0 or b<0 or(a<m and b<n):return 0
 return int(A.resultant(B))*(int(A[a])**(n-b)if a==m else (-1)**(n*(m-a))*int(B[b])**(m-a))
def interp(z,x0):
 ls=z[:];a=Z([]);b=Z([1]);fac=1
 while ls:
  q,r=divmod(ls[0],fac);assert r==0;a+=q*b;ls=[v-u for u,v in zip(ls,ls[1:])];b*=Z([-x0,1]);x0+=1;fac*=max(1,b.degree())
 return a
def exact(j,hs):
 f=Q(FACES[j]);m=f.degree();w=weights(f,12*(m-1));dg=lambda a:max(x.degree()for z in a for x in z);gc=[dg(z)for z in hs];assert all(len(z[0])==7 for z in hs[:3]);nom=6*(gc[0]+gc[1]);lst=[];start=-nom//2
 for gstar in range(start,start+nom+1):
  inputs=[[Z([a(gstar)for a in z])for z in D]for D in hs[:2]];re=[0]*m
  for i,r in enumerate(w):
   aa,bb=[sum((q*i**k for k,q in enumerate(D)),Z([]))for D in inputs];rr=pad(aa,bb,6,6)
   for k,ww in enumerate(r):re[k]+=ww*rr
  lst.append(re)
 res=[interp([z[k]for z in lst],start)for k in range(m)];c=reduce(gcd,(int(v.content())for v in res));res=[q//c for q in res];mdeg=max(w.degree()for w in res);gval=min(next(i for i,a in enumerate(w)if a)for w in res if not w.is_zero());return gc,nom,mdeg,gval,res
def fmp(a,p,u,ctx):return ctx.from_dict({(i,j):sum(int(z[j][i])*pow(u,k,p)for k,z in enumerate(a))%p for i in range(1+max(q.degree()for z in a for q in z))for j in range(len(a[0]))})
