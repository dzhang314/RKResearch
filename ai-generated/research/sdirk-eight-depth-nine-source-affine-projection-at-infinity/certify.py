"""Original seven number fields and every specializing face, with exact first nonzero Laurent coefficient."""
from jets import *
from flint import fmpz
import os,json
from math import prod
p=1009;w=440;vg=[351,351,303,252];degrees=[23272,23272,20068,16708]
def hashq(q):
 from hashlib import sha256
 return sha256(('/'.join([','.join(str(z)for z in q.numer()),str(q.denom())])).encode('ascii')).hexdigest()
def run():
 W,S=shape();A,B=S;H=Z([A[i][42]for i in range(19)]);I=Z([B[i][42]for i in range(19)]);Y=Z([0,1]);F=Y**12*(Y-1)**3*(2*Y-1)**3
 for X in [H,I]:assert F*X[18]==X*F[18]
 lc=int(H[18]+w*I[18])%p;assert lc!=0
 totals=[0]*4;leading=[pow(lc,n,p)for n in vg];records=[];tab=[]
 for c,sp,sh,qs,M,U,y in cases():
  assert sh==(12 if c==0 else 3) and max(x.degree()for x in sp[0])==sh
  K=Coef(M);D=branch(c,sp,qs,M,U,y,K,9);vs=[r.lo for r in D];values=[r.a[0]for r in D];gu=[hashq(q)for q in values];dm=M.degree()//2
  for j in range(4):totals[j]+=dm*vs[j]
  tab.append((str(c),M.degree(),vs));f=nmod_poly(list(map(int,M)),p);assert f.degree()==M.degree()and f.gcd(f.derivative()).is_one();deg=0
  for ff,e in f.factor()[1]:
   assert e==1;red=Coef(M,True,p,ff)
   if red(U)!=w:continue
   deg+=ff.degree();rr=branch(c,sp,qs,M,U,y,red,9);assert [x.lo for x in rr]==vs
   re=[x.a[0]for x in rr];assert all(red(q)==r for q,r in zip(values,re))
   norms=[int(r.norm())%p for r in re];assert all(norms)
   for j,z in enumerate(norms):leading[j]=leading[j]*z%p
   records.append(dict(c=str(c),f=list(map(int,ff)),vals=vs,norms=norms,coeffs=[list(map(int,k.to_list()))for k in re]))
  assert deg==dm
  print('infinity center',c,'orbit',M.degree(),'over the quadratic base',dm,'four valuations',*vs,'all exact leading terms preserve the selected place')
  records[-1]['hashes']=gu
 assert len(tab)==7 and all(42*m-t==k for m,t,k in zip(vg,totals,degrees)) and sum(len(x['f'])-1 for x in records)==18
 # Numeric constants relating the two published projective representatives.
 C=fmpz_mpoly_ctx.get(('g','v','u'));g,v,u=C.gens();q,_=s.core(g,u,v);h=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);q=[t//h for t in q];hh=fmpz(0)
 for z in q:hh=hh.gcd((z%(u*u-2*u-1)).content())
 aa,r=divmod(q[0]*q[3]-q[1]*q[2],h);assert r.is_zero();ss=(aa%(u*u-2*u-1)).content()
 assert int(ss)%p and int(hh)%p;exps=[22,22,18,16];direct=[a*pow(int(ss),m,p)*pow(pow(int(hh),e,p)*pow(2*w*w,-3,p)%p,18,p)%p for a,m,e in zip(leading,vg,exps)]
 print('original/projected degrees',*degrees,'leading coefficients in original primitive convention',*leading)
 print('predicted leading coefficients for public uncancelled incidence parametrization',*direct)
 return dict(p=p,u=w,lc=lc,vg=vg,gs=degrees,faces=records,leading=leading,direct=direct)
if __name__=='__main__':
 d=run();raw=json.dumps(d,sort_keys=True,separators=(',',':'))+'\n';target=R/'controls.json'
 if os.getenv('RK8_EMIT')=='1':target.write_text(raw)
 else:assert target.read_text()==raw
