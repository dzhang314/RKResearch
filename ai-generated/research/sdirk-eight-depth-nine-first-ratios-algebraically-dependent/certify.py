from flint import fmpz_mpoly_ctx as ZC,nmod_poly as F,fq_default_ctx as Field,fmpz_mod_poly_ctx as PC
from functools import reduce
from pathlib import Path
import os,hashlib,json
import algebra as a,physical as ph
T=ZC.get(('g','u','v'));g,u,v=T.gens();B=ZC.get(('g','u'));R=Path(__file__).resolve().parent
def original():
 q,P=a.core(g,u,v);h=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);c=[z//h for z in q];assert all(z*w==j for z,w,j in zip(c,[h]*4,q))
 raw=c[0]*c[3]-c[1]*c[2];S=raw//h;assert S*h==raw and S.degrees()==(42,18,18)
 C=[B.from_dict({(i,j):a for (i,j,k),a in S.to_dict().items()if k==w})for w in range(19)]
 content=reduce(lambda j,k:j.gcd(k),C);assert content==168955354770571264
 print('full original bilinear cofactor divisor and exact Segre identity; strict tensor degree (42,18,18), 19 coefficients have only integer common content',content)
 return c,S//168955354770571264
def spec(P,p,g,u):
 d={}
 for (i,j,k),s in P.to_dict().items():d[k]=(d.get(k,0)+int(s)*pow(g,i,p)*pow(u,j,p))%p
 return F([d.get(k,0)for k in range(int(P.degrees()[2])+1)],p)
def site(p,g,u,Q,S):
 sv=spec(S,p,g,u);zz=[spec(t,p,g,u)for t in Q];assert sv.degree()==18 and sv.gcd(sv.derivative()).is_one() and sv.gcd(zz[0]).is_one()
 out=[]
 for h,e in sorted(sv.factor()[1],key=lambda m:m[0].degree()):
  assert e==1
  if h.degree()==1:k=Field(p,1);v=k(-int(h[0])*pow(int(h[1]),-1,p)%p)
  else:k=Field(modulus=PC(p)(list(map(int,h))),var='v');v=k.gen()
  at=lambda t:sum((int(c)*v**i for i,c in enumerate(t)),k(0));L=[at(t)for t in zz];assert not L[0].is_zero();x=L[1]/L[0];y=L[2]/L[0];gs=k(g);us=k(u);assert all(j.is_zero() for j in a.raw(gs,us,v,x,y))
  r=ph.c4test(k,gs,us,v,x,y);assert any(r['square']);r.update(factor=list(map(int,h)),a=list(map(int,x.to_list())),d=list(map(int,y.to_list())));out.append(r)
 print('complete 1009 place g,u',g,u,'full opposite irreducible degrees',[len(z['factor'])-1 for z in out],'all guarded third-clock cofactors, ordered middle and true five-row squares separate')
 return dict(p=p,g=g,u=u,raw=list(map(int,sv)),parts=out)
def main():
 Q,S=original();c=[site(1009,3,i,Q,S)for i in (6,3)];assert [[len(z['factor'])-1 for z in r['parts']]for r in c]==[[18],[1,3,14]]
 hash0=hashlib.sha256(repr(sorted((k,int(j))for k,j in S.to_dict().items())).encode()).hexdigest();D=dict(sha=hash0,data=c)
 s=json.dumps(D,sort_keys=True,separators=(',',':'))+'\n';j=R/'controls.json'
 if os.environ.get('RK8_EMIT')=='1':j.write_text(s)
 else:assert j.read_text()==s
if __name__=='__main__':main()
