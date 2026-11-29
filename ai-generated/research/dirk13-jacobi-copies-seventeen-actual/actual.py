#!/usr/bin/env python3
"""Exact literal on Q[z]/q and the six simultaneous values Q[z,X]/(q,H)."""
from flint import fmpq as Q,fmpq_poly as Poly
from pathlib import Path
from functools import cache
from itertools import combinations_with_replacement,product
from math import prod
import json,sys
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'dirk13-seventeen-one-exception-bridge'))
import physical10 as old # same nine scalar nodes and root quadrature; a different old bank below.
H=old.H;x=old.x;e=old.e;be=old.be;bt=old.bt;U=old.U;vp=old.vp;ve=old.ve;vt=old.vt;b0=old.b0
q=Poly([8,-72,168,-132,33]);z=Poly([0,1]);O=Poly();I=Poly([1]);Z=(O,O,O,O)
def inv(w):
 g,v,_=w.xgcd(q);assert g==1;return v%q
def kk(a,b):return (a*b)%q
def kt(a):return tuple(Poly([a[j]])for j in range(4))
def xt(a):return (a,O,O,O)
def ns(a,b):return tuple(v+w for v,w in zip(a,b))
def neg(a):return tuple(-w for w in a)
def mul(a,b):
 C=[O]*7
 for j,v in enumerate(a):
  for i,w in enumerate(b):
   if v and w:C[i+j]+=v*w
 for k in (6,5,4):
  t=C[k]/33
  for j in range(4):C[k-4+j]-=q[j]*t
 return tuple(c%H for c in C[:4])
def tau(a):return Poly([U(v)for v in a])
def ev(a,p):return Poly([v(p)for v in a])
def dx(a,b):return sum((v*w for v,w in zip(a,b)),O)%q
def dxt(a,b):
 s=Z
 for v,w in zip(a,b):s=ns(s,mul(v,kt(w)))
 return s
L=json.loads((root/'dirk13-jacobi-compatible-nine-old-bank/changed-bank.json').read_text())
P=lambda a:Poly(list(map(Q,a)))
A=[[P(v)/2 for v in r] for r in L['A']];DD=[[P(v)*2**i for v in r]for i,r in enumerate(L['D'])];c=[P(v)/2 for v in L['c']]
r=z/2;a=kk(r,1-r);b=Q(3,11)-a;lam=inv(6*(b-Q(1,4)))/4;y=1-x
# g(y)=lambda*y*(y²−y+b), with g(1/2)=(1/2)^3/6.
gg=ns(mul(kt(lam),xt(y**3-y**2)),mul(kt(kk(lam,b)),xt(y)))
def divx(a,f):
 h,g,_=f.xgcd(H);assert h==1;return tuple((v*g)%H for v in a)
ay=1-e;t=divx(ns(gg,xt(-y**3/6)),ay*(ay-y));d=ns(xt(y/2),neg(divx(mul(xt(Poly([ay])),t),y)));u=ns(xt(y),neg(ns(t,d)))
def trueFx(i):
 return ns(ns(xt(x**(i+1)/(i+1)),neg(mul(d,xt(x**i)))),xt(vp if i==5 else O))
fe=[-tau(mul(t,xt(x**i)))/be+e**(i+1)/(i+1)-ay*e**i/2+(ve if i==5 else 0)for i in range(6)]
ft=[-(tau(mul(u,xt(x**i)))+be*ay*e**i/2)/bt+Q(1,i+1)+(vt if i==5 else 0) for i in range(6)]
rr=[dxt([trueFx(i)for i in range(6)],[row[j]for row in DD])for j in range(9)]
re=[dx(fe,[row[j]for row in DD])for j in range(9)];rt=[dx(ft,[row[j]for row in DD])for j in range(9)]
def act(V):
 v,h,f,last=V;return ([dx(row,v)for row in A],ns(dxt(rr,v),mul(d,h)),dx(re,v)+ay*f/2+tau(mul(t,h))/be,dx(rt,v)+(tau(mul(u,h))+be*ay*f/2)/bt)
unit=([I]*9,xt(I),I,I)
def mult(V,W):return ([kk(a,b)for a,b in zip(V[0],W[0])],mul(V[1],W[1]),kk(V[2],W[2]),kk(V[3],W[3]))
def read(V):return b0*V[0][0]+tau(V[1])+be*V[2]+bt*V[3]
assert act(unit)==(c,xt(x),Poly([e]),I)
def main():
 B=mul(xt(x*(x-e)),ns(xt(x*x-x),kt(a)))
 # two genuinely newly paid cubic reads, plus the whole displayed bands
 de=be*ay**3/6
 for j in range(5):
  h=mul(B,xt(x**j));assert tau(mul(gg,h))==0
 for j in range(4):assert tau(mul(gg,xt((x**j)*vp)))+de*e**j*ve==0
 print('two true cubic moment bands: G perpendicular B times P4 and v times P3.')
 # The grade-11 obstruction cannot be zero: in Q(z) it is 17/604800−a/5600.
 o=Q(17,604800)-a/5600
 assert o
 print('fixed grade-11 adjoint incompatibility in ascending powers of z:',list(map(str,o.coeffs())))
 levels=[[]];taps=[];gs=[];first=None
 for n in range(1,int(sys.argv[1]) + 1 if len(sys.argv)>1 else 14):
  levels.append([]);bad=0
  for p0 in old.parts(n-1):
   G=[combinations_with_replacement(levels[j],p0.count(j))for j in sorted(set(p0))]
   for z0 in product(*G):
    ch=tuple(j for group in z0 for j in group);v=unit;ga=n*prod(gs[j]for j in ch)
    for j in ch:v=mult(v,taps[j])
    error=ga*read(v)-1
    if error:
     bad+=1
     if first is None:first=(n,ch,list(map(str,error.coeffs())))
    levels[n].append(len(gs));gs.append(ga);taps.append(act(v) if n<13 else None)
  print('grade',n,'trees',len(levels[n]),'pass',len(levels[n])-bad,'fail',bad,flush=True)
 print('first normalized physical failure: grade, children IDs, field coefficient vector:',first,flush=True)
if __name__=='__main__':main()
