from tangent import *
from geometry import physical
from flint import fmpz_mod_poly_ctx as PC,fq_default_ctx as FC
from functools import reduce
def sections(p,q,u,emit=False):
 R=get(p);gg=reduce(lambda a,b:a.gcd(b),R);dir0=[P(v,p)for v in json.loads(gzip.decompress((here/('tangents-'+str(p)+'.json.gz')).read_bytes()))];total={'finite':0,'infinite':0};rec=[]
 for f,e in gg.factor()[1]:
  if e!=1:continue
  assert (R[2].derivative()%f)!=0;K=FC(modulus=PC(p)(list(map(int,f))),fq_type='FQ_NMOD');at=lambda v:K(list(map(int,v%f)));z=at(P([0,1],p));t0,h,t1,nn,mm,b,la,lb=map(at,dir0);assert h!=0 and t0+7*t1==h
  es=[nn/h,mm/h];ls=[la/h,lb/h,K(1),b/h];assert ls[-1]!=0;tag,res=physical(K,p,q,u,z,t0,t1,*es);assert tag in total and res!=K(0);total[tag]+=f.degree();code=lambda v:list(map(int,v.polynomial()))
  rec.append(dict(f=list(map(int,f)),kind=tag,t0=code(t0/h),t1=code(t1/h),pi=code(es[0]),cs=code(es[1]),lam=[code(v)for v in ls],unit=code(res)))
 assert total=={'finite':404,'infinite':60};rec.sort(key=lambda t:(len(t['f']),t['f']));print('same-point full simple residue degree, regular finite and fourth Laurent infinity units',p,total,[(len(t['f'])-1,t['kind'])for t in rec],flush=True)
 ss=json.dumps(rec,separators=(',',':'),sort_keys=True).encode();f=here/('fibre-'+str(p)+'.json.gz')
 if emit:f.write_bytes(gzip.compress(ss,mtime=0))
 else:assert gzip.decompress(f.read_bytes())==ss
if __name__=='__main__':
 for r in PL:sections(*r,'--emit'in sys.argv)
