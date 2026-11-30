"""Actual sixth/seventh ordinary-silence, hence four ordinary head pegs; compare both possible ordinary rear laws independently."""
from alt_shape import *
import gzip,pickle
@lru_cache(None)
def source():
 S,T,M,W,F,guards=regular();n,d,N,DL,a,b,t2=guards;u=y;Su=lambda x:ev(S,0,x);Tu=lambda x:ev(T,0,x);J=div(rv(ev(W,0,g-u)-F),u);g0=[('n',n),('U',g+1),('NH',N),('pivot',DL),('a',a),('b',b),('lcT',t2),('S(t)',Su(g)),('T(t)',Tu(g)),('resST',S.resultant(T,0)),('Wlc',op(W,0,4)),('heads_distinct',rv(d*d-4*s*n*n)),('terminal_head',ev(node(n),0,g))]
 return S,T,W,F,J,g0
def strip(q):
 _,_,_,_,_,gs=source();co=[]
 for j,g0 in gs:
  h=q.gcd(g0)
  while sum(h.degrees())>0:q=div(q,h);co.append((j,h.degrees()[1:3]));h=q.gcd(g0)
 return scalar(q),co
def outer(z):
 assert all(not(i or j or v or w) for i,j,k,v,w in z.to_dict());return Qq([z.to_dict().get((0,0,k,0,0),0) for k in range(z.degrees()[2]+1)]).numer()
from flint import fmpq_poly as Qq
