"""Two literal fourth/suffix matches; factor only true nonzero source guards."""
from pathlib import Path
import sys,itertools
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"sdirk-eight-undetected-last-five-no-initial-ordinary-clock-match"))
from parents import *
def trans(P):
 return Y.from_dict({(i,u,g,j,0,0):q for (i,u,g,k,s,j),q in P.to_dict().items()})
def mod2m(a,p,v):
 C=nmod_mpoly_ctx.get(('g','z','s'),p);d={}
 for (i,u,g,z,s,y),n in a.to_dict().items():
  assert u==y==0;k=(g,z,s);d[k]=(d.get(k,0)+int(n.p)*pow(int(n.q),-1,p)*v**i)%p
 return C.from_dict(d)
def split(a,guards):
 powers=[]
 for name,b in guards:
  if not b:raise ValueError(name)
  j=0
  while any(b.degrees()[k]>0 for k in (2,3)):
   try:a=divide(a,b);j+=1
   except AssertionError:break
  if j:powers.append((name,j))
 return a,powers
@lru_cache(None)
def mark(fr,pos):
 ef,o,F0,F1,P=six(fr);A,B,m,ha,hb,H,d,RA,RT=o;Z=rr
 if pos=='sixth':
  a=Az(P,4,Z);guard=[('H',Az(H,4,Z)),('A',Z-A),('B',Z-B),('d',Az(d,4,Z)),('g',gg),('last',gg*(Z+1)-1)]
 elif pos=='last':
  def at(q):return rd(sum(cz(q,4,j)*(1-gg)**j*gg**(q.degrees()[4]-j) for j in range(q.degrees()[4]+1)))
  a=at(P);guard=[('H',at(H)),('A',1-gg-A*gg),('B',1-gg-B*gg),('d',at(d)),('g',gg),('sixth',gg*(Z+1)-1)]
 else:raise ValueError(pos)
 a,paid=split(a,guard);assert paid==([('H',2)] if pos=='sixth' else []);print('actual s=ordinary',fr,pos,'paid',paid,'original (g,z)',(a.degrees()[2],a.degrees()[3]),flush=True);return a
def uni(h,p):
 d=h.to_dict();return nmod_poly([int(d.get((i,0,0),0)) for i in range(h.degrees()[0]+1)],p)
