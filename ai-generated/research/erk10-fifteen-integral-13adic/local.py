#!/usr/bin/env python3
"""Embed a literal cubic/doubly-quadratic tableau in Z_p, including basis denominator cancellation."""
import sys,json,math,itertools
from pathlib import Path
from fractions import Fraction as Q
def norm(q,p):
 q=Q(q);
 if not q:return 10**9
 v=0;n,d=q.numerator,q.denominator
 while n%p==0:n//=p;v+=1
 while d%p==0:d//=p;v-=1
 return v
def flatten(c):
 if isinstance(c,list):
  for z in c:yield from flatten(z)
 else:yield c
def read(z):return [read(q) for q in z] if isinstance(z,list) else Q(z)
def evaluate(c,t):
 v=0
 for a in reversed(c):v=v*t+a
 return v
def eval3(c,t,d,a):
 return evaluate([evaluate([evaluate(g,t) for g in q],d) for q in c],a)
def primitive(c):
 scale=math.lcm(*[x.denominator for x in c]);v=[int(x*scale) for x in c];g=math.gcd(*v);return [x//g for x in v]
def zi(q,m):
 q=Q(q)
 return q.numerator*pow(q.denominator,-1,m)%m
def digits(c,v,p,e):
 # c has p-integral coefficients after substitution, v a simple root class.
 N=p**e;co=[zi(z,N) for z in c];dv=[j*z for j,z in enumerate(co) if j]
 assert evaluate(co,v)%p==0 and evaluate(dv,v)%p
 n=1
 while n<e:
  n=min(2*n,e);m=p**n
  v=(v-evaluate(co,v)*pow(evaluate(dv,v),-1,m))%m
 assert evaluate(co,v)%N==0
 return v
def decode(filename,p,res,e,outpath):
 raw=json.loads(Path(filename).read_text());D={k:read(raw[k])for k in ('A','b','clocks','normalized_order11_bush_defect')}
 trel=read(raw['relations']['R']);grel=read(raw['relations']['g']);arel=read(raw['relations']['a'])
 assert grel[-1]==[1,0,0] and arel[-1]==[[1,0,0],[0,0,0]] and all(not any(z1[1])for z1 in arel)
 arel=[q[0]for q in arel]
 tpoly=primitive(trel);vmin=min(norm(z,p)for k in D for z in flatten(D[k]));loss=max(0,-vmin)
 relmin=min(norm(z,p) for z in flatten([grel,arel]));s=max(0,-relmin)
 N=e+loss;t0=digits(tpoly,res[0],p,N+s)
 dg=[evaluate(q,t0) for q in grel];ag=[evaluate(q,t0) for q in arel]
 assert all(norm(q,p)>=0 for q in dg+ag)
 d0=digits(dg,res[1],p,N);a0=digits(ag,res[2],p,N)
 ev=lambda z:eval3(z,t0,d0,a0)
 actualA=[[ev(z) for z in row]for row in D['A']];actualB=[ev(z)for z in D['b']];actualC=[ev(z)for z in D['clocks']];defect=ev(D['normalized_order11_bush_defect'])
 vals=[norm(z,p) for z in flatten([actualA,actualB,actualC])]
 print('prime',p,'tau,d,a',res,'basis precision-loss<=',loss,'relation precision-loss<=',s,'root precisions',N+s,N,N,'derivatives from base',(evaluate([j*z for j,z in enumerate(tpoly) if j],res[0])%p,zi(dg[1]+2*res[1],p),zi(ag[1]+2*res[2],p)),'least tableau valuation',min(vals),'bush v',norm(defect,p),flush=True)
 if min(vals)<0:return False
 m=p**e
 A=[[zi(z,m)for z in row]for row in actualA];b=[zi(z,m) for z in actualB];c=[zi(z,m) for z in actualC]
 nd=zi(defect,m)
 assert norm(defect,p)==0 and all(sum(v)%m==x for v,x in zip(A,c))
 out={'modulus':m,'A':A,'b':b,'c':c,'bush_defect':nd}
 Path(outpath).write_text(json.dumps(out,indent=1)+'\n')
 print('integral literal at precision',e,'normalized 11-bush residue',nd%p,flush=True)
 return True
if __name__=='__main__':
 f,p,t,d,a,e,out=sys.argv[1:];decode(f,int(p),(int(t),int(d),int(a)),int(e),out)
