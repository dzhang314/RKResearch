from flint import arb as R,arb_mat as M,ctx
import sympy as S
from math import prod
import json,sys,itertools
from pathlib import Path
from functools import cache
ctx.dps=140
H=Path(__file__).resolve().parent;pack=H.parent;data=json.loads((H/'geometry.json').read_text())
def pc(roots):
 c=[R(1)]
 for t in roots:c=[(c[j-1]if j else 0)-(t*c[j]if j<len(c)else 0)for j in range(len(c)+1)]
 return c
def val(c,x):
 v=R(0)
 for u in reversed(c):v=u+v*x
 return v
def ip(xs,ys,t):return sum(v*prod((t-b)/(a-b)for j,b in enumerate(xs)if i!=j)for i,(a,v)in enumerate(zip(xs,ys)))
def solve(A,b):return list(M(A).solve(M([[v]for v in b])))

def make():
 L=R(data['L']);a=R(data['a']);b=-5*a/3;s=-a;oldX=[R(0),a,b,s];X=S.Symbol('X');T=S.Poly.from_list([S.Rational(t)for t in reversed(data['T'])],X);rt=[]
 for (lo,hi),m in T.intervals(eps=S.Rational(1,10**120)):
  assert m==1;lo,hi=R(str(lo)),R(str(hi));rt.append((lo+hi)/2+R(0,((hi-lo)/2).upper()))
 assert len(rt)==3;y=[R(t)for t in data['early_y']]+[L*r for r in rt];x=[1-z/L for z in y];u=[z/L for z in y]+[1-t for t in oldX];HH=[sum(v/(k+1) for k,v in enumerate(pc(u[:i]+u[i+1:])))for i in range(13)];w=[h/prod(v-b for k,b in enumerate(u)if k!=i)for i,(v,h)in enumerate(zip(u,HH))];assert all(0 not in v for v in w)
 Q=list(map(R,data['Q']));lead=R(data['T'][-1]);g=[v*val(Q,v)/(lead*h) for v,h in zip(u[:9],HH)];assert all(0 in v-R(q)for v,q in zip(g,data['early_g']));ww=w[:9];gg=[v*h for v,h in zip(ww,g)];B3=[v*(v-a)*(v-b)for v in x];B4=[b0*(v-s)for b0,v in zip(B3,x)];sig=[2*b0*(3*v*v-2*(a+b)*v+a*b)for b0,v in zip(B3,x)];f=[b0*b0 for b0 in B3];tau=a**6*71/264;fs=(s*(s-a)*(s-b))**2;c=-fs/tau;ps=[tau*b0/(s*(s-a)*(s-b))for b0 in B3];
 for k in range(5):assert 0 in sum(z*hh*yy**k for z,hh,yy in zip(gg,B4,y))
 ks=[0,1,2,3,0,4,1,5,2];kind=[0,0,0,0,1,0,1,0,1];deg=[0,0,0,1,1,2,2,3,3];F=[[v**k*(vv if fl else 1)for v,vv in zip(y,g)]for k,fl in zip(ks,kind)];Ahat=[];pp={k:[]for k in range(3,9)}
 for j in range(9):
  if j==0:Ahat.append([R(0)]*9);continue
  z=y[j];gj=g[j];t=[z,z*z/2,z**3/3+gj]
  for k in range(3,9):
   m=deg[k]+1
   if len(pp[k])<m:break
   t.append((0 if kind[k]else z**(ks[k]+1)/(ks[k]+1))+gj*ip(y[1:m+1],pp[k],z))
  if j<8:
   ii=[0,1,2,3,5,7][:j+1] if j<=5 else [0,1,2,3,4,5,6]
   m=len(ii);row=solve([F[k][:m]for k in ii],[t[k]for k in ii])+[R(0)]*(9-m)
  else:
   tar=t[:7];m=9
   for k in [7,8]:
    desired=sum(w0*s0*(yy**6/6 if k==7 else 0)for w0,s0,yy in zip(ww,sig,y));sofar=sum(ww[i]*sig[i]*sum(xp*rr for xp,rr in zip(F[k],r0))for i,r0 in enumerate(Ahat));tar.append((desired-sofar)/(ww[j]*sig[j]))
   row=solve(F,tar);ii=list(range(9))
  for k in range(3,9):
   if len(pp[k])<deg[k]+1:pp[k].append((sum(v*h for v,h in zip(row,F[k]))-(0 if kind[k]else z**(ks[k]+1)/(ks[k]+1)))/gj)
  for k in range(min(7,len(t))):assert 0 in sum(v*h for v,h in zip(row,F[k]))-t[k]
  Ahat.append(row)
 N=[[ww[j]*Ahat[j][i]/(ww[i]*L)for j in range(9)]for i in range(9)]
 V=[(sum(q*v for q,v in zip(row,sig))-f0)/c for row,f0 in zip(N,f)];ph=[v-p for v,p in zip(V,ps)]
 for k in range(6):assert 0 in sum(ww[i]*V[i]*x[i]**k for i in range(9))+w[12]*tau*s**k
 for k in range(3):assert 0 in sum(ww[i]*g[i]*ph[i]*x[i]**k for i in range(9))
 old=json.loads((pack/'dirk13-two-free-copy-eight-bank/generic-eight.json').read_text());rat=R('-5/3');
 def cv(v):
  p,q=v;return val(list(map(R,p)),rat)/val(list(map(R,q)),rat)
 Ao=[[a*cv(v) for v in row]for row in old['A']];D=[[cv(v)/a**j for v in row]for j,row in enumerate(old['D'])];co=[a*cv(v)for v in old['c']];N=[list(reversed(row))for row in reversed(N)];x.reverse();V.reverse();ww=list(reversed(ww));E=[[z**k for k in range(6)]for z in x];J=[[z**(k+1)/(k+1)for k in range(6)]for z in x];A=[row+[R(0)]*9 for row in Ao]
 for i,row in enumerate(N):
  cs=[j-sum(n*ej[k]for n,ej in zip(row,E))+(V[i] if k==5 else 0)for k,j in enumerate(J[i])];A.append([sum(h*dk[j]for h,dk in zip(cs,D))for j in range(8)]+row)
 W=[w[9],R(0),R(0),R(0),R(0),w[10],w[12],w[11]]+ww;cc=co+x;assert all(0 in sum(r)-s for r,s in zip(A,cc)) and all(A[i][j]==0 for i in range(17)for j in range(i+1,17)); print('13 nonzero physical weights, including tilted old fourth weight',w[12].str(12),'τ',tau.str(12),'V range',[v.str(5)for v in V],flush=True)
 return A,W,cc
@cache
def parts(n,m=1):return [()]if not n else [(j,*v)for j in range(m,n+1)for v in parts(n-j,j)]
def replay(A,b,cc,exhaust=True):
 L=[[]];taps=[];den=[];first=None;words=[]
 for n in range(1,14):
  L.append([]);fail=0;small=None
  for p in parts(n-1):
   for tuples in itertools.product(*[itertools.combinations_with_replacement(L[k],p.count(k))for k in sorted(set(p))]):
    t=tuple(j for u in tuples for j in u);a=[R(1)]*17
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
if __name__=='__main__':replay(*make())
