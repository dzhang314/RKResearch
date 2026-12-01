"""Literal rooted factorial words, independent full coefficient grid, and genuine mass identity on all six places."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fq_default_ctx as FF,fmpz_mod_poly_ctx as MP,fq_default_poly_ctx as FP
from math import prod
from functools import lru_cache
import json
R=Path(__file__).resolve().parent;lit=SourceFileLoader('twoClockLit',str(R.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/direct.py')).load_module()
def sample(g,v,x,raw=False):
 Q=lit.cuts(g,lit.front(g,v),5);C=[(0,1),(0,1),(2-g*(2+3*x),2),(1-g*(1+x),1)]
 for i,j in ((0,2),(1,3)):
  lo=lit.marked(Q,C,[i],[j]);C[i]=(1,0);C[i]=(-lo,lit.marked(Q,C,[i],[j]))
 a,b,c,d=[u//g if isinstance(g,int)else u/g for row in C[:2]for u in row]
 rr=lit.tail(g,v);c2=g*(1+x);L=sum(t*lit.rd(g,'NNNNN'+s)for s,t in rr);S=sum(w*t*lit.rd(g,u+'NN'+s)for s,t in rr for u,w in [('NNC',1),('NNI',-c2)]);W=[('NNC',L),('NNI',-c2*L),('NNN',-S)];r=sum(w*t*lit.rd(g,u+'N'+s)for u,w in W for s,t in rr)
 assert b==3*d and r==g*d;return a,b,c,d
def gamma(g,v):
 return sum(int(c)*g**i*v**j for i,j,c in lit.fs['factors']['L'])*sum(int(c)*g**i*v**j for i,j,c in lit.fs['factors']['D9'])
for g in range(1,23):
 for v in range(-6,7):
  a,b,_,_=sample(g,v,0);t,u,_,_=sample(g,v,1)
  assert (u-b)*a-b*(t-a)==258048*g**3*v**3*(v-1)**2*(v-2)*gamma(g,v)
print('22 by 13 integer grid, two independent x probes, original signed long fourth determinant and live short read')
pack=json.loads((R.parent/'sdirk-eight-depth-eight-all-finite-diagonals/control.json').read_text())['D42'];receipts=json.loads((R/'controls.json').read_text());p=1009
for rec,(_,f,unit) in zip(pack,receipts):
 assert f==rec['v'];K=FF(p,1)if len(f)==2 else FF(modulus=MP(p)(f),var='v');V=K(-f[0]*pow(f[1],-1,p)%p)if len(f)==2 else K.gen();G=K(3);P,C,T,Z=lit.pegs(K,V,G,False);x=-Z[0]/Z[1];an,ad,bn,bd=sample(G,V,x);rh=G*bd;assert list(map(int,rh.to_list()))==unit
 rd=lambda a:K(a[0]if a and len(f)==2 else(0 if len(f)==2 else a));cs,b,t=[[rd(a)for a in row]for row in rec['physical']];X=P.gen();E=prod((X-y for y in cs[:6]),start=P.one());D=prod((X-y for y in cs),start=P.one());y0=cs[5];a=an/ad;assert 1-a==y0
 # Literal H and W readings; no equality of separate raw weights is used.
 H=lit.tail(G,V);pref=[(w,j(x))for w,j in T];K3=prod((X-y for y in cs[6:]),start=P.one());q3=prod((X-z for z in [G,G*(1+V),G*(1+2*V)]),start=P.one());rq=sum(w*s*lit.rd(G,'C'*j+'N'+code)for j,s in enumerate(q3)for code,w in pref);M0=sum(t*z*lit.rd(G,'C'*j+s)for j,z in enumerate(E//(X-y0))for s,t in H)/40320
 assert rh*b[5]*D.derivative()(y0)+rq*M0==0
print('actual unshifted source-clean weight and sixth short-node contour read matched at all six complete g=3 places')
