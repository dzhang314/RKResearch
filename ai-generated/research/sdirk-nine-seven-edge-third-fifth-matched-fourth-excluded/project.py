"""All fifteen original quartics and all 105 simultaneously required resultant projections."""
from original_fourth import *
from field import C,z as R,q,u,one,zero,dg,coef
from original import PL,redtext,rootplaces
from hashlib import sha256
from flint import nmod_poly as P,nmod_mpoly_ctx as MC,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC,fq_default_poly_ctx as QC
import json
def run(emit):
 pa,F,rs,ms=polys(C,R,C(q),C(u),lambda x:one/x,dg,C.euclidean_divrem);places=rootplaces();sha=sha256();print('original coprime cubic z calibration; physical row contents',rs,'actual minors',ms,flush=True)
 di=[[dg(v)for v in f]for f in F];assert di==[[27 if 3 in ix else 24]*5 for ix in combinations(range(6),4)];print('all five s coefficients have the same original r degrees', [x[0]for x in di],flush=True)
 def red(v):
  o=[[],[]]
  for a in coef(v):
   s=repr(a);sha.update((s+'\n').encode());c=redtext(s,places)
   for oo,y in zip(o,c):oo.append(y)
  return o
 rf=[[red(a)for a in f]for f in F];rp=[red(v)for v in pa];print('all original coefficient and calibration digest',sha.hexdigest(),flush=True);out={}
 for idx,(p,qv)in enumerate(PL):
  rows=[[w[idx]for w in a]for a in rf];c=MC.get(('r','s'),p);mult=[c.from_dict({(i,j):int(a)for j,v in enumerate(f)for i,a in enumerate(v)if a})for f in rows];assert all(a.degrees()[1]==4 for a in mult);gg=None;degs=[]
  for i,j in combinations(range(15),2):
   s=mult[i].resultant(mult[j],'s');v=s.to_dict();k=P([int(v.get((a,0),0))for a in range(s.degrees()[0]+1)],p);assert k.degree()<=4*(di[i][0]+di[j][0]);degs.append(k.degree());gg=k if gg is None else gg.gcd(k)
  assert degs[0]==204 and gg.degree()==120 and gg.gcd(gg.derivative()).is_one();parts=[]
  for f,e in gg.factor()[1]:
   K=FC(modulus=PC(p)(list(map(int,f))),fq_type='FQ_NMOD');pol=QC(K);fe=lambda v:K(list(map(int,P(v,p)%f)));fs=[pol([fe(v)for v in w])for w in rows];g=fs[0]
   for v in fs[1:]:g=g.gcd(v)
   assert e==1 and max(a.degree()for a in fs)==4 and g.degree()==1
   s=-g[0]/g[1];r=fe([0,1]);ns,ds=[fe(y[idx])for y in rp];assert ds!=0 and all(fi(s)==0 for fi in fs)
   parts.append(dict(f=list(map(int,f)),s=list(map(int,s.polynomial())),z=list(map(int,(ns/ds).polynomial()))))
  parts.sort(key=lambda v:(len(v['f']),v['f']));print('unit original/padded r-leading degree 204; all 105 same-point projections, complete cubic z and linear s',p,[len(v['f'])-1 for v in parts],flush=True);out[str(p)]=dict(q=qv,raw=rows,cal=[j[idx]for j in rp],degs=degs,parts=parts)
 data=json.dumps(out,sort_keys=True,separators=(',',':'))+'\n';f=Path(__file__).resolve().with_name('projection.json');print('all resultant data digest',sha256(data.encode()).hexdigest())
 if emit:f.write_text(data)
 else:assert f.read_text()==data
if __name__=='__main__':run('--emit'in sys.argv)
