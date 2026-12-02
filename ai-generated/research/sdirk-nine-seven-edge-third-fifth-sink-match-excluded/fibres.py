"""Reconstruct every product, signed scale and fourth pair over every full sum residue field."""
from system import *
from quartic import quartpair
from flint import fq_default_ctx as FC,fq_default_poly_ctx as QC,fmpz_mod_poly_ctx as PC
import json
from hashlib import sha256
JP=R/'sdirk-nine-seven-edge-third-zero-signed-parameter-excluded';sys.path.insert(0,str(JP));from joint import null
def main():
 D=json.loads((here/'projection.json').read_text());out={}
 for tag,box in sorted(D.items(),key=lambda z:int(z[0])):
  pv=int(tag);q0,u0=box['q'],box['u'];tests=[];n=0
  for f in box['parts']:
   mod=PP(f,pv);K=FC(modulus=PC(pv)(f),fq_type='FQ_NMOD');P=QC(K);s=K(list(map(int,PP([0,1],pv)%mod)));o,e=K(0),K(1);q,u=K(q0),K(u0);po=[e]
   for _ in range(10):po.append(po[-1]*s)
   def fore(terms):
    v=[o]*(1+max((j for i,j,a in terms),default=-1))
    for i,j,a in terms:v[j]+=int(a)*po[i]
    return P(v)
   M=[[fore(a)for a in row]for row in box['mat']];gg=reduce(lambda a,b:a.gcd(b),(a for J,a in slices(M,lambda v:P([K(v)]))))
   assert gg.degree()==1;p=-gg[0]/gg[1];A=[[a(p)for a in row]for row in M];t=P.gen()
   polys=[[P([r[j],r[j+3]])for j in range(3)]for r in A];minor=[det([polys[i]for i in ix])for ix in combinations(range(6),3)];eq=reduce(lambda a,b:a.gcd(b),minor);assert eq.degree()==1 and any(f[3]!=o for f in minor);eta=-eq[0]/eq[1]
   V=null([[r[j]+eta*r[j+3]for j in range(3)]for r in A],K);assert len(V)==1 and V[0][0]!=o;X=V[0];E=[X[1]/X[0],X[2]/X[0],e]
   Q,x=cc.dual(s,p,K,lambda a:e/a);g=curve.head(Q(q),Q(u),x,Q(s)-x,Q,Q.inv);assert g['D'].b==o and g['Y'].b==o;tau=7*q*(g['Y'].a-7*q*g['D'].a)
   qr=quartpair(q,u,s,p,E,tau,K);assert all(v!=o for v in qr)
   pr=lambda v:list(map(int,v.polynomial()));tests.append(dict(f=f,prod=pr(p),eta=pr(eta),E=[pr(v)for v in E],tau=pr(tau),unit=pr(qr[0])));n+=len(f)-1
  assert n==90;print(pv,'complete squarefree sum degrees',n,'one affine product, one finite signed direction, one monic fourth ray each, all five true old-row quartics units')
  out[tag]=dict(q=q0,u=u0,parts=tests)
 st=json.dumps(out,sort_keys=True,separators=(',',':'))+'\n';j=here/'joint.json';print('joint coordinates and base-field obstruction sha256',sha256(st.encode()).hexdigest())
 if '--emit' in sys.argv:j.write_text(st)
 else:assert j.read_text()==st
if __name__=='__main__':main()
