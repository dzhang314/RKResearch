"""Original signed-zero raw homogeneities, all coefficients of both vertical fibres, and integrality."""
from wide import *
from flint import nmod_poly as P
from hashlib import sha256
import json
def run():
 target=R/'sdirk-nine-seven-edge-third-zero-signed-parameter-excluded'
 js=json.loads((target/'projection.json').read_text());F,Q,h=rows();H=h['m'];G=curve.fac([u,2-u,c])
 a=H(4,G);b=H(4,[Bi(0)]+G);assert a.d.keys()=={(0,0)};assert not a.is_zero()
 for tag,rr in js.items():
  p=int(tag);qp=rr['q'];up=min(int(v)for v,e in P([-1,-2,1],p).roots());assert not P([int(co.p)*pow(int(co.q),-1,p)for co in field.N],p)((qp+up)%p)
 pls=[(int(k),v['q'],min(int(x)for x,e in P([-1,-2,1],int(k)).roots()))for k,v in js.items()];svn=reducer(pls)
 vals=[f[0]for f in svn(a)];assert all(int(k)!=0 for k in vals)
 print('c collision: coefficient of other shift mu4((X-u)(X-v)(X-c)) is a field unit; two reductions',list(map(int,vals)))
 C=[[[(r[2*6+j*2+t]),-r[1*6+j*2+t]]for t in range(2)for j in range(3)]for r in F]
 print('original two-variable normalized six signed-zero rows (terms, sha256)',*hashpolys(f for r in C for e in r for f in e))
 keep=(0,1,2,4,5);degs=[[max(d.deg(1)for e in C[j][3*t:3*t+3]for d in e)for t in (0,1)]for j in keep]
 assert degs==[[2,1]]*5;assert all(max(d.deg(1)for d in e)<=2-t for j in keep for t in (0,1)for e in C[j][3*t:3*t+3]);print('selected individual row y-degree caps at tau^0 / tau^1',degs,'cofactor caps 7,8; wedge 15; padded eta resultant 300')
 Cs=[[[svn(v)for v in e]for e in r]for r in C]
 for i,(p,qp,up)in enumerate(pls):
  B=[[[list(map(int,v[i]))for v in e]for e in r]for r in Cs];compare=js[str(p)]['mat']
  assert B==compare;gg=P([1],p)
  for f,m in js[str(p)]['parts']:gg*=P(f,p)**m
  n1=sum(len(f)-1 for f,m in js[str(p)]['parts']if m==1);n4=sum(len(f)-1 for f,m in js[str(p)]['parts']if m==4)
  assert (gg.degree(),n1,n4)==(270,90,45)
  print('complete 72 matrix entries at residue (ordered donor,generic x -> 2q)',p,qp,up,'old equality with all individual polynomial coefficients, gcd',gg.degree(),'simple/quadruple base degrees',n1,n4)
if __name__=='__main__':run()
