"""Division-free homogeneous Segre projection in K[z,eta]; six original signed rows, five suffice at first."""
from model import *
from field import C,z,q,u,zero,one,coef,dg
from itertools import combinations
from functools import lru_cache
from hashlib import sha256
from flint import nmod_poly as P,nmod_mpoly_ctx as MC
import json,importlib.util
p=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-free-fourth-match-cover/original.py';sp=importlib.util.spec_from_file_location('ordered_donor_places',p);op=importlib.util.module_from_spec(sp);sp.loader.exec_module(op);PL,redtext,rootplaces=op.PL,op.redtext,op.rootplaces
def plus(v,w,sg=1):return [x+sg*y for x,y in zip(v,w)]
def run(emit):
 rows,gu,old=sys0(C(q),C(u),z,C,lambda v:one/v);guards=dict(gu);ll=[7*C(q)-old[i]for i in(0,1,2,4)];assert all(not x.is_zero()and not(x*x-2*x-one).is_zero()for x in ll);fac=[guards['zc']]*3+[one,guards['sc'],one];mat=[]
 for a,k in zip(rows,fac):
  v=[]
  for e in a:
   y=[C.euclidean_divrem(x,k)for x in e];assert all(r.is_zero()for s,r in y);v.append([s for s,r in y])
  mat.append(v)
 keep=(0,1,2,4,5);ids=tuple(range(6))
 @lru_cache(None)
 def minor(rr,cc):
  if not rr:return [one]
  v=[zero]*(len(rr)+1)
  for i,j in enumerate(cc):v=plus(v,mul(mat[rr[0]][j],minor(rr[1:],cc[:i]+cc[i+1:])),(-1)**i)
  return v
 ray=[[(-1)**j*x for x in minor(keep,ids[:j]+ids[j+1:])]for j in ids]
 S=[plus(mul(ray[j],ray[3+k]),mul(ray[k],ray[3+j]),-1)for j,k in combinations(range(3),2)];assert [max(map(dg,v))for v in ray]==[7]*3+[8]*3 and all(len(f)==11 and max(map(dg,f))==15 and dg(f[-1])>=0 for f in S)
 print('old true divisions z-c on u,v,t and sc on c only; all six signed rows retained. Original finite eta degree 5 ray with z degree 7/8 and degree-(15,10) Segre wedges',flush=True)
 places=rootplaces();sha=sha256()
 def red(v):
  o=[[],[]]
  for a in coef(v):
   s=repr(a);sha.update((s+'\n').encode());r=redtext(s,places)
   for d,n in zip(o,r):d.append(n)
  return o
 matred=[[[red(f)for f in s]for s in row]for row in mat];sred=[[red(x)for x in y]for y in S];print('original matrix/wedges digest',sha.hexdigest(),flush=True);out={}
 for k,(p,qv)in enumerate(PL):
  mat=[[[f[k]for f in s]for s in row]for row in matred];sv=[[f[k]for f in row]for row in sred];ca=MC.get(('z','eta'),p)
  fs=[ca.from_dict({(j,e):a for e,v in enumerate(s)for j,a in enumerate(v)if a})for s in sv];assert all(f.degrees()==(15,10)for f in fs);gg=None;degs=[]
  for f,g in combinations(fs,2):
   res=f.resultant(g,'eta');d=res.to_dict();rr=P([int(d.get((j,0),0))for j in range(res.degrees()[0]+1)],p);degs.append(rr.degree());gg=rr if gg is None else gg.gcd(rr)
  assert degs==[300]*3 and gg.degree()==270
  parts=sorted([(list(map(int,f)),e)for f,e in gg.factor()[1]],key=lambda s:(len(s[0]),s[0]));assert sum(len(f)-1 for f,e in parts if e==1)==90 and sum(len(f)-1 for f,e in parts if e==4)==45
  print('three degree-preserving eta projections',p,degs,'same z support: 90 simple + 45 quadruple; no multiplicity discarded',flush=True);out[str(p)]=dict(q=qv,mat=mat,wedges=sv,parts=parts)
 st=json.dumps(out,sort_keys=True,separators=(',',':'))+'\n';f=Path(__file__).resolve().with_name('projection.json');print('exact original tensor/projection data',sha256(st.encode()).hexdigest())
 if emit:f.write_text(st)
 else:assert f.read_text()==st
if __name__=='__main__':run('--emit'in sys.argv)
