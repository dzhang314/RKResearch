"""Physical long prefix masses, in original polynomial/rational coefficients; no inferred square here."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from math import prod,factorial
from hashlib import sha256
from functools import lru_cache
import json
from flint import fmpq_mpoly_ctx as QQ
D=Path(__file__).resolve().parent;C=D.parent
old=SourceFileLoader('prefixLongWord',str(C/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/place.py')).load_module()
maps=SourceFileLoader('prefixLongMaps',str(C/'sdirk-eight-depth-eight-two-live-clock-maps/certify.py')).load_module()
def mul(p,q):
 u=[0]*(len(p)+len(q)-1)
 for i,a in enumerate(p):
  for j,b in enumerate(q):u[i+j]+=a*b
 return u
def many(p):
 u=[1]
 for q in p:u=mul(u,q)
 return u
def add(p,q):return [a+b for a,b in zip(list(p)+[0]*max(0,len(q)-len(p)),list(q)+[0]*max(0,len(p)-len(q)))]
def sc(p,s):return [y*s for y in p]
def val(p,x):return sum((x**j*y for j,y in enumerate(p)),0)
def mu(m,f):assert len(f)<=len(m);return sum((x*y for x,y in zip(m,f)),0)
def digest(f):
 h=sha256()
 for ij,y in sorted(f.to_dict().items()):h.update((','.join(map(str,[*ij,y]))+'\n').encode())
 return h.hexdigest()
@lru_cache(None)
def data():
 K=QQ.get(('g','v','x'));g,v,x=K.gens();O=K.constant(1);Z=K.constant(0);up=lambda z:K.from_dict(z.to_dict())
 an,q,bn,bd,rh,rq=map(up,maps.data()[:6]);b=3*bn;assert q==3*bd and rh==g*q/3 and (rq%g**2).is_zero()
 H=old.op.head(g,v);n2=old.op.spin([O],'NN',g);n3=old.op.spin(n2,'N',g);u=[a-g*(1+x)*d for a,d in zip(old.op.spin(n2,'C',g),n2+[Z])];L=old.mix(n3,'NN',H,g);S=old.mix(u,'NN',H,g);W=[L*a-S*d for a,d in zip(u,n3)]
 eta=1+2*v-v*v;ka=4*v-eta*(2-v);ys=[g,g*(1+v),g*(1+2*v)];late=[1-g*(1+3*x/2),1-g*(1+x)]
 K3=many([[-t,O]for t in ys]);u0=[-g,O];u1=[-g*(1+v),O];f=add(sc(add([g*g],add(sc(u0,2*g),sc(mul(u0,u0),-1))),ka),sc(mul(u0,u1),2*(3*v-2)))
 assert [val(f,y)for y in ys]==[g*g*ka,g*g*ka*eta,g*g*(ka*(1+4*v-4*v*v)+4*v*v*(3*v-2))]
 frames=[]
 for j,w,n in [(5,W,5),(6,n3,5),(7,n2,6)]:
  moments=[old.mix([Z]*h+[O*factorial(h)],'',w,g)for h in range(n)];ph=many([[-b,q],*[[-t,O]for t in late[:j-5]]]);e0=mul(K3,ph);eh=mul(e0,[-an,q])
  A0=[sum((eh[i]*moments[i-1-l]for i in range(l+1,j+1)if i-1-l<n),Z)for l in range(j)]
  m0=3*(rq//g)*mu(moments,mul(f,ph))-q*mu(moments,e0[:-1])
  if j>5:A0[0]+=m0
  frames.append((moments,eh,A0,m0))
 return (g,v,x,an,q,b,rh,rq),ys,late,K3,f,frames
def cert():
 c,ys,late,k,f,frames=data();fs=[t[3]for t in frames[1:]];r=[[list(map(int,z.degrees())),len(z.to_dict()),digest(z)]for z in fs];assert [a[:2]for a in r]==[[[28,14,3],1552],[[28,14,4],1925]];print('original homogeneous missing moments at long prefixes six and seven:',json.dumps(r,separators=(',',':')));return r
if __name__=='__main__':cert()
