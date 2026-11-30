"""Exact affine/projective fixed-clock contact jets, keeping the three u basis coefficients separate."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-coprime-mixed-quartic-arithmetic-regular-weight-independent-eighth'))
from actual import *
from flint import nmod_mpoly_ctx
from math import comb

from planes import plane_family
from flint import fmpq
from functools import lru_cache
import sympy as symp,itertools,pickle,gzip,os
def number(f):
 n=norm(f);ls=n.factor()[1];assert len(ls)==1 and ls[0][1]==1;P=qnum(ls[0][0]).numer();assert P.degree()==2*f.degrees()[2];E=NF(P);s=Qq([0,1])%E.n;w=[qnum(coef(f,4,i))%E.n for i in (0,1)];v=-E.mul(w[0],E.iv(w[1]))%E.n;assert E.mul(v,v)==2;return E,s,v
@lru_cache(None)
def fields():
 Q,S,T,W,D,c,g,fl,fc,hn,hs,jg,A,B=actual();return [number(z) for z in (coef(g,3,4),scontent(coef(fl,1,3)),hs)]+[(NF(Qq([-2,0,1])),None,Qq([0,1]))]
@lru_cache(None)
def properplanes():
 return plane_family()
def rr0(a,m):
 from math import isqrt
 n=isqrt(m//2);g,h=m,a;s,t=0,1
 while h>n:k=g//h;g,h=h,g-k*h;s,t=t,s-k*t
 if not t or abs(t)>n or gcd(h,t)!=1 or (a*t-h)%m:return None
 return fmpq(h,t)

def gcdlift(E,z,tags=''):
 ps=[E.tr(a) for a in z if E.tr(a)];assert ps;d0=len(ps[0])-1;dext=E.n.degree();mb=1;recv=None;nsteps=0
 for step in range(100):
  p=int(symp.nextprime(2147483647-step*10000));cp=lambda a:M(a,p);ctx=fmpz_mod_poly_ctx(p);conv=lambda z:cp([int(q.p)*pow(int(q.q),-1,p)%p for q in z.coeffs()])
  try:n=conv(E.n);ccs=[[conv(q) for q in a] for a in ps]
  except ValueError:continue
  if n.degree()!=dext or n.gcd(n.derivative())!=1:continue
  tab=[]
  for f,k in n.factor()[1]:
   K=fq_default_ctx(modulus=ctx(list(map(int,f.coeffs()))));Z=fq_default_poly_ctx(K);to=lambda a:K(list(map(int,(a%f).coeffs())));ls=[Z(list(map(to,a))) for a in ccs]
   if ls[0].degree()!=d0:break
   g=ls[0]
   for a in ls[1:]:g=g.gcd(a)
   tab.append((f,g))
  else:
   if any(h.degree()!=g.degree() for f,h in tab):continue
   d=g.degree()
   if recv is not None and len(recv)<d:continue
   if recv is None or len(recv)>d:recv=[[0]*dext for i in range(d)];mb=1;nsteps=0
   inv=pow(mb,-1,p)
   for i in range(d):
    u=cp([])
    for f,g in tab:
     m=n//f;h,s,_=m.xgcd(f);u+=m*(s*cp(list(map(int,g[i].to_list())))%f)
    u%=n
    for j in range(dext):recv[i][j]+=mb*(((int(u[j])-recv[i][j])*inv)%p)
   mb*=p;nsteps+=1
   if nsteps%2==0:continue
   cand=[]
   for row in recv:
    q=[rr0(a,mb) for a in row]
    if None in q:break
    cand.append(Qq(q))
   else:
    H=cand+[Qq([1])]
    if all(not E.rem(a,H) for a in ps):print('exact field gcd, all source inputs divided + full-leading upper',tags,d,nsteps,flush=True);return H
 raise ArithmeticError(('unreconstructed',tags,dext,d0))
@lru_cache(None)
def jit(k,idx,di,dt,tail=False):
 p=properplanes()[idx];return frompoly(k,p,di,dt,tail)
def frompoly(k,p,di,dt,tail=False):
 E,s,v=fields()[k];ms,mt=p.degrees()[2:4];de=p.degrees()[0];z=Qq([]);one=Qq([1]);powers={};d=[[z]*(mt+1) for _ in range(de+1)]
 for (ui,Y,si,ti,vi),q in p.to_dict().items():
  assert not Y
  if s is None:
   if si!=ms-di:continue
  elif si<di:continue
  if tail:
   if ti!=mt-dt:continue
   j=0;ct=1
  elif ti>=dt:j=ti-dt;ct=comb(ti,dt)
  else:continue
  key=si,vi
  if key not in powers:
   w=(Qq([1]) if s is None else comb(si,di)*(s**(si-di)%E.n));powers[key]=E.mul(w,v if vi else one)
  d[ui][j]+=powers[key]*(ct*q)
 return [E.tr(ar) for ar in d]
def go(k,limits,M):
 E,s,v=fields()[k];src=[a for j,m in enumerate(limits) for n in range(m) for i in range(n+1) for a in jit(k,j,i,n-i) if a];base=gcdlift(E,src,'fixed original-'+str(k));assert len(base)==M+1
 gd=E.gcd(base,[i*x for i,x in enumerate(base)][1:]);assert len(gd)==1
 for w in src:assert not E.rem(w,base)
 print('fixed fourth or infinity common distinct heights and proved joint orders',k,E.n.degree(),M,limits,flush=True)
 return base
if __name__=='__main__':
 for k,lim,m in [(1,(2,2,2),4),(2,(2,2,1),12),(3,(3,3,2),4)]:go(k,lim,m)
