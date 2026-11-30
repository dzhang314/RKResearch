"""Independent raw modular fifth determinants and the two bivariate projection directions."""
from pathlib import Path
import sys

from actual import *
from flint import nmod_mpoly_ctx
def direct(p=998244353,vv=116195171,u=774263163):
 assert vv*vv%p==2 and (u**3-4*u*u-u+2)%p==0
 Q,S,T,W,D,c,g,*_=actual()
 Z=nmod_mpoly_ctx.get(('Y','s','t'),p);y1,s1,t1=Z.gens();from math import comb
 def mf(z,h=None):
  out={}
  for (x,y,s,t,v),w in z.to_dict().items():
   a=int(w.p)*pow(int(w.q),-1,p)*pow(vv,v,p)%p;assert h is not None or x==0
   for k in range(x+1):
    key=y,s,t+k;b=pow(0 if h is None else h,x-k,p)*comb(x,k);out[key]=(out.get(key,0)+a*b)%p
  return Z.from_dict(out)
 q,fw,fs,ft=map(mf,(Q,D,c,g));Wc=mf(W,-u);H=2*mf(S,-u)*mf(T,0)-(1+2*u-u*u)*mf(S,0)*mf(T,-u)
 planes=[]
 guards=[('c',fs),('g',ft)]
 for n,h in [('terminal',fw),('penultimate',Wc),('amplitude',H)]:
  o=q.resultant(h,0);paid=[]
  for label,b in guards:
   while 1:
    w,r=divmod(o,b)
    if not r.is_zero():break
    o=w;paid.append(label)
  assert paid==(['c']*3+['g']*2 if n!='amplitude' else ['c']*2);planes.append(o);print('modular whole Q and regular open-chart residual norm',n,h.degrees(),o.degrees(),paid,flush=True)
 F,D,H=planes;z=[];ws=[]
 for n,a,t in [('quartic',F,D),('amplitudes',F,H),('shift-amplitudes',D,H)]:
  x=a.resultant(t,1);assert x.degrees()[0]==x.degrees()[1]==0;xx=M([int(x.to_dict().get((0,0,k),0)) for k in range(x.degrees()[2]+1)],p);print('raw modular terminal',n,xx.degree(),flush=True);z.append(xx)
 G=z[0].gcd(z[1]).gcd(z[2]);print('joint original-parameter residue terminal census before saturation',G.degree(),[(f.degree(),n) for f,n in G.factor_squarefree()[1]],flush=True)
 for a,t in ((F,D),(F,H),(D,H)):
  q=a.resultant(t,2);assert not q.is_zero() and q.degrees()[2]==0;df=a.degrees();dh=t.degrees();print('opposite actual projection full signed bound,specialized degree',df[1]*dh[2]+df[2]*dh[1],q.degrees()[1],flush=True);ws.append(M([int(q.to_dict().get((0,k,0),0)) for k in range(q.degrees()[1]+1)],p))
 X=ws[0].gcd(ws[1]).gcd(ws[2]);print('opposite triple residual including multiplicities',X.degree(),[(f.degree(),n) for f,n in X.factor_squarefree()[1]],flush=True);return z,ws,planes
if __name__=='__main__':direct()
