"""Independently reconstruct the full original elimination, and the literal augmented physical 5x5 matrices."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from math import prod
from flint import fmpz_poly as Z,nmod_poly as P,fq_default_ctx as FF,fq_default_poly_ctx as FP
import json
D=Path(__file__).resolve().parent
def load(n,f):return SourceFileLoader(n,str(f)).load_module()
tt=load('centralTwinEqualLiteralTensor',D.parent/'sdirk-eight-depth-eight-central-twin-clocks-distinct/direct.py')
ph=load('centralTwinEqualLiteralPhysical',D.parent/'sdirk-eight-depth-eight-double-four-finite-diagonals/direct.py')
el=load('centralTwinEqualPaddedInteger',D.parent/'sdirk-eight-depth-nine-rank-loss-three-vertical-curves/source.py')
def run():
 data=json.loads((D/'controls.json').read_text());raw,_=tt.source();m=raw[0];w=raw[3];dg=m.degrees()[0]*18+w.degrees()[0]*6;assert dg==228
 def value(q,x):
  u=[0]*(q.degrees()[1]+q.degrees()[2]+1)
  for(i,j,k),t in q.to_dict().items():u[j+k]+=int(t)*x**i
  return Z(u)
 r=tt.poly([el.syl(value(m,x),value(w,x),6,18)for x in range(dg+1)]);r=abs(r.leading_coefficient())*r//r.leading_coefficient();r=r//r.content();fs=data['fields'];assert r==Z([0,1])**48*prod(Z(fs[q])**e for q,e in [('24',2),('120',4),('336',6),('72',1)])
 print('229 literal gamma sections of the padded (6,18) determinant reproduce the complete original polynomial and multiplicities')
 for tag,plist,face in [('24',[(1009,1006),(1061,782)],2),('120',[(1009,974),(1019,487)],1),('336',[(1019,992),(1021,765)],0),('72',[(1009,202),(1019,609)],None)]:
  for p,g in plist:
   x=P([0,1],p);z=[P(list(map(int,value(q,g))),p)for q in [m,w]]
   if face is not None:
    z0=[divmod(q,x-face)for q in z];assert all(r.is_zero()for q,r in z0);z=[q for q,r in z0]
   com=z[0].gcd(z[1]);assert z[0].degree()==(5 if face is not None else 6)
   if face is not None:assert com.is_one();continue
   assert com.degree()==1;u0=-int(com[0])*pow(int(com[1]),-1,p)%p;k=FF(p,1);q=FP(k);g0=k(g);s=k(u0);W=lambda w:ph.B.hist(g0,s,s,w);den=W('INN');assert not den.is_zero();a=W('CNN')/den;d=W('NNC')/den
   def at(m):
    return [[W('N'+m+'N'),W('C'+m+'N')-a*W('I'+m+'N')],[W('N'+m+'C')-d*W('N'+m+'I'),W('C'+m+'C')-a*W('I'+m+'C')-d*W('C'+m+'I')+a*d*W('I'+m+'I')]]
   B,K=at(''),at('C');x=q.gen();pen=[[q([K[i][j],-B[i][j]])for j in range(2)]for i in range(2)];h=pen[0][0]*pen[1][1]-pen[0][1]*pen[1][0];assert h.degree()==2;h=h.monic();meta=next(z for z in data['sites'] if z['p']==p);assert u0==meta['u']and h==q(meta['central'])and h.is_irreducible()
   f=lambda z:q(z)%h;other=f(-h[1]-x);choices=[[f(K[i][j]-other*B[i][j])for j in range(2)]for i in range(2)];v=next(r for r in choices if not r[0].is_zero());assert all(f(r[0]*v[1]-r[1]*v[0]).is_zero()for r in choices);det=ph.local(q,h,g0,s,a,v);assert not det.is_zero()
  print('literal two-place audit, original field',tag,'including both actual central roots' if face is None else 'forbidden original shift separated')
if __name__=='__main__':run()
