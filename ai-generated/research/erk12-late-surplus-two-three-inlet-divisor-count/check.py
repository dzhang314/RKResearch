#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from math import lcm
import flint
base=Path(__file__).resolve().parent.parent
def loadmod(name,slug):
 ss=spec_from_file_location(name,base/slug/'check.py');m=module_from_spec(ss);ss.loader.exec_module(m);return m
c=loadmod('covers','erk12-late-surplus-two-three-projective-inlet-reduction')
s=loadmod('sparse','erk12-late-surplus-two-three-sparse-inlet-census')
ctx=flint.fmpq_mpoly_ctx.get(('z','r','t','x'),'lex');gs=ctx.gens()
G=ctx.from_dict(s.inputs()[-1]);ls=[ctx.from_dict(f.to_dict()) for f in [c.d['M'],c.T,c.X]];de=list(map(int,G.degrees()))
def sh(poly,base):
 return poly.compose(*(v+flint.fmpq(b.numerator,b.denominator) for v,b in zip(gs,base)))
def slopes(q,j,sign):
 vals={}
 for k in q:
  a=int(k[j]);b=sign*int(k[0]);vals[a]=min(vals.get(a,b),b)
 low=[]
 for i in sorted(vals):
  while len(low)>=2:
   a,b=low[-2:]
   if (vals[b]-vals[a])*(i-b)>=(vals[i]-vals[b])*(b-a):low.pop()
   else:break
  low.append(i)
 return {F(vals[a]-vals[b],b-a):b-a for a,b in zip(low,low[1:])}
def classes(m,i,centres):
 out={}
 for b in centres:
  st=[0]*4;st[i]=b;w=slopes(sh(m,st).to_dict(),i,1)
  for v,n in sorted(w.items()):
   if v>0 or (not b and v<0):out[F(b),v]=n
 if sum(out.values())<85:out[F(0),F(0)]=85-sum(out.values())
 assert sum(out.values())==85;return out
def cost(poly,w,d):
 den=lcm(*(a.denominator for a in w));a=[int(den*v) for v in w];lo=min(sum(i*j for i,j in zip(k,a)) for k in poly)
 return F(lo-sum(min(0,v)*n for n,v in zip(d,a)),den)
def finite(z0,centres,dual,wanted):
 L=[sh(q,(z0,0,0,0)) for q in ls];Z=sh(G,(z0,0,0,0));rows=[classes(q,j,h) for j,(q,h) in enumerate(zip(L,centres),1)];atlas={};nineq=0
 ds={};tot=F()
 for j,ms in enumerate(rows):
  assert len(ms)==len(dual[j])
  ds[j]={k:F(a) for k,a in zip(ms,dual[j])};tot+=sum(v*ds[j][k] for k,v in ms.items())
 for tr in product(*(list(a) for a in rows)):
  shft=tuple(u for u,_ in tr);w=(F(1),*(v for _,v in tr));b,rw=tr[0]
  isbad=z0 in (0,2) or (z0==3 and (b,rw)==(4,1)) or (z0==F(5,3) and (b,rw)==(0,1))
  if shft not in atlas:atlas[shft]=[tuple(map(int,k)) for k in sh(Z,(0,*shft)).to_dict()]
  local=cost(atlas[shft],w,de) if isbad else F(0)
  assert sum(ds[j][k] for j,k in enumerate(tr))<=local;nineq+=1
 assert tot==wanted;print('z =',str(z0),':',nineq,'exact support inequalities; forced degree at least',int(tot))
 return int(tot)
def main():
 assert de==[18,10,6,4];assert [q.degrees()[0] for q in ls]==[135,81,175] and all(q.degrees()[j]==85 for j,q in enumerate(ls,1))
 ds=(85,135,81,175);D=sum(i*j for i,j in zip(de,ds));assert D==4066
 # Infinity: verify the four-unit lower bound for v(r)=-1 regardless of the other clocks.
 lev=[slopes(q.to_dict(),j,-1) for j,q in enumerate(ls,1)];supp=[tuple(map(int,k)) for k in G.to_dict()]
 assert lev[0]=={F(0):50,F(-1):35}
 for wr,wt,wx in product(*lev):
  assert cost(supp,(F(-1),wr,wt,wx),de)>= (4 if wr==-1 else 0)
 forced=140;print('z = infinity: 35 units of ramification carry at least four zeros each; forced degree at least 140')
 forced+=finite(0,[[0,2,F(5,2)],[0],[0]],[[2,-4,0],['8/5',0,'-2/5','-4/5','-12/5'],['32/5','22/5']],476)
 forced+=finite(2,[[0,2],[0],[0]],[[2,4,0],[0,0,0],[0,0]],168)
 forced+=finite(3,[[0,4],[0],[0]],[[4,0],[0],[0]],140)
 forced+=finite(F(5,3),[[0],[0],[0]],[[2,0],[0],[0]],40)
 zz,rr=F(3),F(4);P=3*zz**2-15*zz+20;Q=-18*zz**3+66*zz**2-60*zz+(9*zz**3-21*zz**2-8*zz+20)*rr-2*(3*zz**2-9*zz+4)*rr**2
 assert Q==0 and P*(3+zz+rr)-5*(zz**2-7*zz+12)-5*(zz-2)**2*rr==0
 assert forced==964 and D-forced==3102;print('total section degree 4066; 964 forced nonphysical zeros; at most 3102 physical inlet quadruples in characteristic zero')
if __name__=='__main__':main()
