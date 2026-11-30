"""Original fixed fourth/fifth cross seam under true silent-eighth gap and amplitude equations."""
from cross_nodal import *
from cross_field import NF as NF0,common
@lru_cache(None)
def solve(ix):
 n0=clock0()[ix][0];E=NF0(Qq(n0));rd,n,S,T,W,f,guards=nod(ix,6);phi=y**3-4*y*y-y+2;F=rd(ev(W,0,g));H=rd(2*ev(S,0,g-y)*ev(T,0,g)-(1+2*y-y*y)*ev(S,0,g)*ev(T,0,g-y))
 core=lambda z:rd(phi.resultant(rd(z%phi),0))
 G,J=core(f),core(H)
 def tt(q):
  d=q.to_dict();assert all(not(i or v or w) for i,j,k,v,w in d)
  return E.tr([Qq([d.get((0,j,k,0,0),0) for j in range(n0.degree())]) for k in range(q.degrees()[2]+1)])
 fa,ga,ha=map(tt,(F,G,J));r=common(E,fa,ga,'true fourth/missing penultimate');r=common(E,r,ha,'true ratio');hist=[]
 for tag,q in sorted(guards,key=lambda kv:0 if kv[0] in ('T2','ST-resultant') else 1):
  z=tt(q);assert z
  while len(r)>1:
   h=common(E,r,z,tag)
   if len(h)<=1:break
   r,rr=E.div(r,h);assert not rr;hist.append((tag,len(h)-1))
 print('weight-independent original fifth-cross zero true terminal fields, source degrees and exact remainder',ix,n0.degree(),[(len(z)-1) for z in (fa,ga,ha)],hist,len(r)-1,flush=True)
 return (F,G,J),r,hist
if __name__=='__main__':
 for ix in (0,1):solve(ix)
