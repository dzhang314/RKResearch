"""Reproduce both original cleared fourths from clock/quartic cofactors and actual local fourth."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent;R=D.parent;base=R/'sdirk-eight-width-ten-global-tableau-count';sys.path.insert(0,str(base))
from source import *
D=Path(__file__).resolve().parent;R=D.parent
def make(literal=False):
 if not literal:
  js,_=q.m.core(g,u,v);guard=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2)
  sh,r=divmod(js[0]*js[3]-js[1]*js[2],168955354770571264*guard**3);assert r.is_zero()
  _,co,_=q.cical(g,u,v);A,B=local(g,u);S,G=SS.symmetric(sh),SS.symmetric(q.original())
 else:
  import literal as lt
  read=lt.lf.ld.tree;cache={}
  def word(t,w):
   if w not in cache:cache[w]=read.__wrapped__(t,w)
   return cache[w]
  try:lt.lf.ld.tree=word;js=lt.lf.ld.qco(g,u,v)
  finally:lt.lf.ld.tree=read
  pf,df=lt.fit(g,u,False);pr,dr=lt.fit(g,v,True);co=[0,lt.det(pr,df,dr),lt.det(pr,pf,dr),0];A,B=lt.actual_local()
  S=SS.symmetric(C.from_dict(lt.lf.ld.literal()));G=SS.symmetric(C.from_dict(lt.alt.literal()))
 f,pa=divides(form(js,co,A,B));assert pa==[('u',6),('u-1',4),('u-2',2),('ubeta',1),('uk',1),('uj',1)]
 z,r=divmod(f-swap(f),u-v);assert r.is_zero();minus,ca=divides(z);plus,cb=divides(f+swap(f));assert not ca and not cb
 W=[S,G,sym(minus),sym(plus)]
 assert [t.degrees()for t in W]==[(42,18,18),(16,15,14),(79,43,40),(79,44,41)]
 assert [max(j+k for i,j,k in t.to_dict())for t in W]==[18,15,43,44]
 print('primitive original inputs',*[so.digest(t)for t in W],flush=True)
 return W
