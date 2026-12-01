"""Independent leading/trailing degree checks and the exhaustive finite base projection at the second place."""
from pathlib import Path
from flint import fmpz_mod_mpoly_ctx as M,nmod_poly as F,fq_default_ctx as FC,fq_default_poly_ctx as PR,fmpz_mod_poly_ctx as MP
from functools import reduce
import sys,json,os
D=Path(__file__).resolve().parent;prev=D.parent/'sdirk-eight-depth-nine-source-previous-186-all-ranks-impossible';sys.path.insert(0,str(prev));from incidence import src_checks,s
prior=D.parent/'sdirk-eight-depth-nine-source-zero-diagonal-and-ratio-integrality'
def scalar_field(f,p):
 if f.degree()==1:
  K=FC(p,1);x=K(-int(f[0])*pow(int(f[1]),-1,p)%p)
 else:K=FC(modulus=MP(p)(list(map(int,f))),var='j');x=K.gen()
 return K,x
def points(phase):
 p,u=phase['p'],phase['u'];H=F(phase['radical'],p);assert H.gcd(H.derivative()).is_one()and H[0]
 for f,e in H.factor()[1]:
  assert e==1;K,x=scalar_field(f,p);P=PR(K);g=P(x);V=P.gen();S,M,_,_=src_checks(p,g,u,V);assert S.degree()==18
  common=reduce(lambda a,b:a.gcd(b),[S]+M);q,m=s.core(g,u,V);h=g**4*u**3*(u-1)**2*(u-2)*V**3*(V-1)**2*(V-2);q=[t//h for t in q]
  for ff,e0 in common.factor()[1]:
   assert ff.degree()==1;v=-ff[0]/ff[1];co=[z(v)for z in q];cm=[[t(v)for t in row]for row in m]
   yield p,u,f,K,x,v,co,cm,M
def run():
 a=json.loads((prior/'finite.json').read_text());rs=[dict(p=1009,u=440,radical=a['radical'])]
 p,u=1031,559;C=M.get(('g','v'),p);g,v=C.gens();S,ms,_,_=src_checks(p,g,u,v);H=None;T=F([0,1],p);z0=[]
 for j in [3,2,1,0]:
  t=S.resultant(ms[j],1);a=t.to_dict();assert all(k==0 for i,k in a);f=F([a.get((i,0),0)for i in range(t.degrees()[0]+1)],p)
  e=[2910,2910,2574,2052][j];q,r=divmod(f,T**e);assert f.degree()==[23272,23272,20068,16708][j] and r.is_zero()and q[0]and f.leading_coefficient();H=q if H is None else H.gcd(q);z0.append([j,int(q[0]),int(f.leading_coefficient())])
  print('second place',p,u,'genuine strict minor',j,'degree',q.degree(),'constant/leading units',int(q[0]),int(f.leading_coefficient()))
 assert H.degree()==11886;Z=F([1],p)
 for q,e in H.factor_squarefree()[1]:Z*=q
 a=S.to_dict();lc=F([a.get((i,18),0)for i in range(43)],p);assert Z.degree()==646 and lc.degree()==42 and Z.gcd(lc).is_one()and Z.gcd(Z.derivative()).is_one()
 rs.append(dict(p=p,u=u,radical=list(map(int,Z)),constLead=z0,lc=list(map(int,lc))));print('complete strict reduced geometric diagonals at the two places: 644 and 646; V-leading coefficients are units on both')
 return rs
if __name__=='__main__':
 a=json.dumps(run(),sort_keys=True,separators=(',',':'))+'\n';path=D/'places.json'
 if os.getenv('RK8_EMIT')=='1':path.write_text(a)
 else:assert path.read_text()==a
