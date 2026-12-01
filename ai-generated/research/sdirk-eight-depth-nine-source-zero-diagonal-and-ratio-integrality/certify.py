"""Exact zero orders before specialization, and all finite residue norms of their nonzero leading terms."""
from series import *
from fractions import Fraction
import json,os
from hashlib import sha256
p=1009;u0=440
def run():
 qW,S=shape();qs=qstored();tab=[];vdeg=[351,351,303,252];gexp=[2910,2910,2574,2052];tols=[Fraction(0)]*4;lc=int(S[0][18][0]+u0*S[1][18][0])%p;assert lc;lead=[pow(lc,n,p)for n in vdeg];flags=[];count=0;cs=[];casecount={}
 for K,U,r,vseed,k,y,B,bb in start(S):
  a=make(qs,K,U,r,vseed,k,y,B,18);positions=[s for s,t,z in a];assert all(z is not None and s<t for s,t,z in a)
  G=K.M;dm=G.degree()//2;count+=dm;cc=(int(vseed[0][0])if vseed[0].degree()<=0 else 'quadratic');cs.append(cc);casecount[cc]=casecount.get(cc,0)+dm
  if cc=='quadratic':assert (2*vseed[0]**2-6*vseed[0]+3)%G==0
  else:assert cc in (1,2)
  for j,index in enumerate(positions):tols[j]+=Fraction(index*dm,r)
  gp=nmod_poly(list(map(int,G)),p);assert gp.degree()==G.degree()and gp.gcd(gp.derivative()).is_one();n0=0
  for ff,e in gp.factor()[1]:
   assert e==1;red=Coef(G,True,p,ff)
   if red(U)!=u0:continue
   n0+=ff.degree();ur=red(U);vr={i:red(q)for i,q in vseed.items()};br={ij:red(q)for ij,q in B.items()};ar=make(qs,red,ur,r,vr,k,red(y),br,18);assert [s for s,t,z in ar]==positions and all(red(o[2])==n[2]for o,n in zip(a,ar));norms=[int(z.norm())%p for s,t,z in ar];assert all(norms)
   for j,z in enumerate(norms):lead[j]=lead[j]*z%p
   flags.append(dict(c=cc,ram=r,d=ff.degree(),f=list(map(int,ff)),vals=positions,norms=norms,coeffs=[list(map(int,z.to_list()))for s,t,z in ar]))
  assert n0==dm
  print('center',cc,'ramification parameter gamma=t^'+str(r),'successive relative slopes',','.join(w[0]for w in bb),'orbit over quadratic base',dm,'four t-orders',*positions)
 assert count==18 and casecount=={'quadratic':6,1:6,2:6} and tols==gexp;print('exact gamma orders',*gexp,'primitive trailing residues',*lead)
 # Same numeric convention conversion as the infinity packet, factored on each row.
 C=fmpz_mpoly_ctx.get(('g','v','u'));g,v,u=C.gens();q,_=s.core(g,u,v);h=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);qs0=[t//h for t in q];h0=0
 from math import gcd
 for z in qs0:h0=gcd(h0,int((z%(u*u-2*u-1)).content()))
 ss,rr=divmod(qs0[0]*qs0[3]-qs0[1]*qs0[2],h);assert rr.is_zero();sc=int((ss%(u*u-2*u-1)).content());dr=[x*pow(sc,m,p)*pow(pow(h0,e,p)*pow(2*u0**2,-3,p)%p,18,p)%p for x,m,e in zip(lead,vdeg,[22,22,18,16])];print('predicted first nonzero coefficients in public unscaled convention',*dr)
 return dict(p=p,u=u0,vg=vdeg,lc=lc,gexp=gexp,lead=lead,direct=dr,flags=flags)
if __name__=='__main__':
 d=run();raw=json.dumps(d,sort_keys=True,separators=(',',':'))+'\n';target=Path(__file__).resolve().parent/'controls.json'
 if os.getenv('RK8_EMIT')=='1':target.write_text(raw)
 else:assert target.read_text()==raw
