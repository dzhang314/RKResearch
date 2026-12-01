"""A complete original cubic/quadratic incidence: never discard the D42/D48 intersection."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_mpoly_ctx as M
from math import prod
import json,sys
D=Path(__file__).resolve().parent;old=SourceFileLoader('longLiveD42Cut',str(D.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/place.py')).load_module()
sy=old.sy;T=M.get(('g','v','d'));g,v,d=T.gens();I=T.constant(1);O=T.constant(0)
def lift(z):return T.from_dict({(i,j,0):n for(i,j),n in z.to_dict().items()})
def base(p):return sy.K.from_dict({(i,j):n for(i,j,k),n in p.to_dict().items()if k==0})
def inputs():
 fs=sy.factors()[0];cv=lambda l,r:{i:lift(t)for i,t in sy.cv(l,r).items()};a=cv([0],[2]);cn=3*d+g-1;A=(-2*a[0]-cn*a[4],2*a[1]+cn*a[5]);c=(cn,2*I);st=[A,None,c,(d,I)]
 E=sum(w*prod(st[j][0 if m&(1<<j)else 1]for j in (0,2,3))for m,w in cv([0],[2,3]).items())
 H=old.op.head(g,v);step=lambda z,s:old.op.spin(z,s,g);pair=lambda a,b:old.mix(a,'',b,g);n2=step([I],'NN');n3=step(n2,'N');n4=step(n3,'N');NH=step(H,'N');live=pair(NH,n4);U=[b-(1-d)*t for b,t in zip(step(n2,'C'),n2+[O])];s=pair(step(NH,'N'),U);W=[live*b-s*t for b,t in zip(U,n3)];P=[A[1]*b-A[0]*t for b,t in zip(step(H,'C'),H+[O])];Q=live*pair(P,W)-pair(P,n4)*pair(NH,W)
 hh=g**2*v**3*(v-1)**2*(v-2)*lift(fs['L']);out=[]
 for raw,k in ((E,-43008),(Q,86016)):
  z,r=divmod(raw,k*hh);assert r.is_zero()and raw==k*hh*z;out.append(z)
 return fs,out
def enc(z):return [list(map(int,k))+[int(v)]for k,v in sorted(z.to_dict().items())]
def run():
 fs,(e,q)=inputs();assert e.degrees()==(12,3,3)and q.degrees()==(18,6,2);rr=e.resultant(q,2);assert rr.degrees()==(68,24,0);r=base(rr);assert r==896*sy.g**8*fs['D9']**2*fs['D42']
 center=json.loads((D.parent/'sdirk-eight-depth-eight-central-strict-pair-cubic/controls.json').read_text());assert {(i,j):k for i,j,k in center['coefficients']}[(3,0)]!= -int(fs['D42'].to_dict()[(3,0)])
 h={'e':enc(e),'q':enc(q),'norm':enc(r),'D9':enc(fs['D9']),'D42':enc(fs['D42'])};p=D/'controls.json'
 if '--emit'in sys.argv:p.write_text(json.dumps(h,separators=(',',':'))+'\n')
 else:assert h==json.loads(p.read_text())
 print('two original necessary readings after the shared physical guard:',e.degrees(),q.degrees(),';',len(e.to_dict()),len(q.to_dict()),'coefficients')
 print('full original d-resultant degree (68,24), identically 896 gamma^8 D9^2 D42; D42 denotes the long factor, not the central polynomial of the same bidegree')
if __name__=='__main__':run()
