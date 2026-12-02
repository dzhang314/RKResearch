"""Exhaust the projective direction above each base factor, and retain actual homogeneous quartic and Gram guards."""
from tests import *
import joint as J
from hashlib import sha256
import json
def main():
 rc=json.loads((here/'projection.json').read_text());out={}
 for ps,c0 in sorted(rc.items(),key=lambda t:int(t[0])):
  p=int(ps);q=c0['q'];u=min(int(k)for k,e in PP([-1,-2,1],p).roots());parts=[];cnt=[0,0,0]
  for f,rep in c0['parts']:
   K,z,mat,S,pol=J.get(ps,c0,f);o,e=K(0),K(1);h=reduce(lambda x,y:x.gcd(y),S);assert not h.is_zero()
   roots=h.factor()[1];assert all(v.degree()==1 for v,m in roots);els=[(-v[0]/v[1],m)for v,m in roots]
   if all(v[10]==o for v in S):els.append((None,0))
   assert len(els)==1;et,mult=els[0];B=J.null([[b if et is None else a+b*et for a,b in r]for r in mat],K);pr=lambda a:list(map(int,a.polynomial()));d=len(f)-1
   n=len(B);assert n in (1,2);t=dict(f=f,rep=rep,et=None if et is None else pr(et),mult=mult)
   if n==2:
    assert rep==4;ix,k,unit=J.lineunit(B,K,pol);t.update(kind='empty-line',ix=ix,mix=k,unit=pr(unit));cnt[0]+=d
   else:
    v=B[0];assert rep==1 and v[0]!=o and all(w==o for w in J.seg(v));pi,c,tau=[v[i]/v[0]for i in (1,2,3)];assert v[4]==v[1]*tau and v[5]==v[2]*tau
    Q=quartet(K(q),K(u),z,[pi,c,e],[e,tau],K);assert len(Q)==5
    if et is None:
     assert all(z==o for z in Q);unit=gram(K(q),K(u),z,tau,pi,c,K,p);assert unit!=o;kind='tail-gram';cnt[1]+=d
    else:
     assert all(v!=o for v in Q);unit=Q[0];kind='pooled-quartic';cnt[2]+=d
    t.update(kind=kind,s=pr(-c),v=pr(pi),tau=pr(tau),unit=pr(unit))
   parts.append(t)
  assert cnt==[45,3,87];print(p,'all homogeneous eta fibres: no decomposable kernel line / nonzero two-fifth Gram at infinity / nonzero five pooled quartics at finite eta',cnt);out[ps]=dict(q=q,parts=parts)
 st=json.dumps(out,sort_keys=True,separators=(',',':'))+'\n';fp=here/'joint.json';print('all quotient units and homogeneous point codes',sha256(st.encode()).hexdigest())
 if '--emit' in sys.argv:fp.write_text(st)
 else:assert fp.read_text()==st
if __name__=='__main__':main()
