"""Refine logged bounded-gap triple boxes by monotone corner brackets.

Arguments: gap (2, 3 or 4), full-cover log, optional extra bisection depth.
Use only logs from the terminal-left rank runner at a verified revision.
The logged binary64 endpoints are enlarged outward before replay.
"""
import sys, pathlib, runpy, ast
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
p=pathlib.Path(__file__).resolve().with_name('check-dirk14-pure-forward-terminal-left-rank.py')
g={'__file__':str(p)};exec(p.read_text().split('mode=sys.argv[1]')[0],g)
ng=runpy.run_path(str(p.with_name('check-dirk14-negative-triple-pair.py')))
core=ng['core'];D6,D5,pol,poles,bracket=[core[k] for k in ('D6','D5','pol','poles','pole_brackets')]
def R(z):return pol(D5,z)/pol(D6,z)
def div(a,z):
 q=[a[0]]
 for c in a[1:]:q.append(c+z*q[-1])
 assert q.pop()==0;return q
@lru_cache(None)
def corner(l,r):
 delta=(r-l)/(R(l)-R(r));tau=l+delta*R(l)
 T=[F(0)]*8
 for i,c in enumerate(D6): T[i]+=c;T[i+1]-=tau*c
 for i,c in enumerate(D5): T[i+2]+=delta*c
 br=bracket(div(div(T,l),r));assert len(br)==5
 return np.array([v.l for v in br]),np.array([v.h for v in br])
def bounds(box,j):
 en=ng['bounds'](box,j)
 if en is None:return None
 a,b,c,d=box;old,lo,hi=en
 if not (F(float(poles[j].h))<a<=b<c<=d<F(float(poles[j+1].l)) and b<F(float(lo[j+1])) and F(float(hi[j+1]))<c):return en
 ac,ad,bc,bd=[corner(l,r) for l,r in ((a,c),(a,d),(b,c),(b,d))]
 L=np.r_[ad[0][:j],float(a),bd[0][j],float(c),bc[0][j+1:]]
 H=np.r_[bc[1][:j],float(b),ac[1][j],float(d),ad[1][j+1:]]
 # Outward enclose conversion of exact rational endpoints and sum for tau.
 L[j]=core['coeff'](a).l;L[j+2]=core['coeff'](c).l
 H[j]=core['coeff'](b).h;H[j+2]=core['coeff'](d).h
 lo=np.maximum(L,lo);hi=np.minimum(H,hi)
 assert np.all(lo<=hi)
 tlo=sum(map(lambda z:F(float(z)),lo));thi=sum(map(lambda z:F(float(z)),hi))
 return (max(old[0],tlo),min(old[1],thi),F(0),F(0)),lo,hi
def anchor_screen(box,j,ids,en):
 # On a strict bounded-gap rectangle recover a certified coupling interval.
 a,b,c,d=box
 if not F(float(poles[j].h))<a<=b<c<=d<F(float(poles[j+1].l)):
  return ids
 lower=(c-b)/(R(a)-R(d));upper=(d-a)/(R(b)-R(c))
 return literal_anchor_screen(ids,en,-upper,-lower)

def literal_anchor_screen(ids,en,klo,khi):
 I,coeff=g['I'],g['coeff']
 K=I(coeff(klo).l,coeff(khi).h)
 tau,lo,hi=en
 T=I(coeff(tau[0]).l,coeff(tau[1]).h)
 d1=coeff(F(1)-F(15,13)+F(45,143)-F(5,429))
 def one(ref):
  l,h=(-hi[::-1],-lo[::-1]) if ref else (lo,hi)
  q=g['alloc'][ids]
  a,x,y,t,u,s1,s2=[I(l[q[:,i]],h[q[:,i]]) for i in range(7)]
  A,B,C,D=a+1,2,s1+1,s2+1
  e1=A+B+C+D;e2=A*B+A*C+A*D+B*C+B*D+C*D
  e3=A*B*C+A*B*D+A*C*D+B*C*D;e4=A*B*C*D
  Y=x+1;Fx=Y*Y*((((10*Y-12*e1)*Y+15*e2)*Y-20*e3)*Y+30*e4)
  def at(Y,s):
   u,v,w=g['es3'](*s)
   return Y*Y*Y*((-2*Y+3*u)*Y*Y-5*v*Y+10*w)
  Fa,F1=at(A,[B,C,D]),at(B,[A,C,D]);tt=-T if ref else T
  E=Fa*(a-tt)*d1-F1*K*g['D5f'](a)
  J=Fx*(x-tt)*d1-F1*K*g['D5f'](x)
  h=a-1;b=1-s1;c=1-s2
  Idiv=h*h*(-20*b*c-5*h*(2*b+2*c+b*c)-3*h*h*(2+b+c)-2*h*h*h)
  # (D6(1+h)-D6(1))/h, exact shifted coefficients.
  Ddiv=(((((h+6)*h+coeff(F(180,13)))*h+coeff(F(200,13)))*h+coeff(F(1200,143)))*h+coeff(F(288,143)))
  Kdiv=Idiv*d1-F1*Ddiv
  return ids[~(E.nz()|J.nz()|Kdiv.nz())]
 return np.union1d(one(False),one(True))
if __name__=='__main__':
 j=int(sys.argv[1]);assert j in (2,3,4)
 f=pathlib.Path(sys.argv[2]);depth=int(sys.argv[3]) if len(sys.argv)>3 else 10;pairs=[]
 for line in f.read_text().splitlines():
  if not line.startswith('LEFT '):continue
  x,y=line[5:].split(') [',1);box=ast.literal_eval(x+')');roles=ast.literal_eval('['+y)
  q=tuple(F(float(np.nextafter(z,-np.inf if k%2==0 else np.inf))) for k,z in enumerate(box))
  pairs.append((q,np.array([np.flatnonzero(np.all(g['alloc']==r,axis=1))[0] for r in roles]),0))
 total=unresolved=0;initial=len(pairs)
 while pairs:
  box,ids,d=pairs.pop();total+=1
  en=bounds(box,j)
  if en is None:continue
  ids=anchor_screen(box,j,ids,en)
  if not len(ids):continue
  rr=g['screen'](en[0],ids,en[1],en[2])
  if not len(rr):continue
  if d==depth:unresolved+=1;print('LEFT',tuple(map(float,box)),g['alloc'][rr].tolist(),flush=True);continue
  q=d%2*2;m=(box[q]+box[q+1])/2;A=list(box);B=list(box);A[q+1]=m;B[q]=m
  pairs.extend((tuple(v),rr,d+1) for v in (A,B))
 print('gap',j,'initial',initial,'boxes',total,'unresolved',unresolved,flush=True)
 sys.exit(bool(unresolved))
