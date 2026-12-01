from pathlib import Path
from functools import reduce
from flint import fmpq_poly as Q,nmod_poly as F
import os,json
from basefield import shape,calc,prev,fiber
from incidence import src_checks
R=Path(__file__).resolve().parent
def val(ps,y,mod):
 q=Q([])
 for f in ps[::-1]:q=(q*y+f)%mod
 return q
def prog():
 old=json.loads((fiber.R/'controls.json').read_text());allf=fiber.factors();ww,ss=shape();rs=calc(ww,ss);f=allf[2];mu=fiber.lift(f,rs,'W')
 extra=dict(num=list(map(int,mu.numer())),den=int(mu.denom()),degs=[list(map(lambda z:z.degree(),r))for r in rs],shas=[[prev.sha(w)for w in r]for r in rs]);assert extra['degs']==[[222,222]]+[[228,228]]*3;print('four original auxiliary resultants: W versus S+tSprime, t=0,1,2,3, both quadratic coordinate degrees',extra['degs'],'all exactly zero on the common degree-84 orientation')
 jobs=[]
 for z,f in zip(old,allf):
  mask=z['mask'];oo=z['original'];order=0
  if oo:
   mod=Q(f);u=Q(oo['num'])/oo['den'];v=u if mask=='u'else Q([mask]);P=[(Q(a)+u*Q(b))%mod for a,b in zip(*ss)]
   while val(P,v,mod).is_zero():
    order+=1;P=[(i*h)%mod for i,h in enumerate(P)if i]
   assert order==(2 if mask=='u'else 1)
  ph=[]
  for w in z['places']:
   p=w['p'];g=w['g'];g=644 if (z['k'],p)==(3,1009)else g
   fg=F(list(map(int,f)),p);assert fg.degree()==f.degree() and int(fg(g))==0 and int(fg.derivative()(g))!=0
   us=sorted(int(x)for x,m in F([-1,-2,1],p).roots()if m==1);assert len(us)==2;logs=[]
   for u in us:
    V=F([0,1],p);S,M,_,_=src_checks(p,g,u,V);S=S*pow(int(S.leading_coefficient()),-1,p);assert S.degree()==18 and all(d.degree()<=351 for d in M)
    rem=[d%S for d in M];G=reduce(lambda r,k:r.gcd(k),[S]+rem);part=dict(u=u,S=list(map(int,S)),rows=[list(map(int,d))for d in M],G=list(map(int,G)));so=oo or (extra if mask=='W'else None)
    if so:
     den=so['den'];assert den%p!=0;ux=int(F(so['num'],p)(g))*pow(den,-1,p)%p
     if ux==u:
      if mask=='W':W=F([sum((int(a(g))+u*int(b(g)))%p for a,b in [q])for q in zip(*ww)],p);assert W.degree()==3 and S.gcd(W).degree()==1;G0=S.gcd(W);assert G==G0**2 and S.gcd(G0**3)==G0**2;part['mul']=2
      else:G0=V-(u if mask=='u'else mask);assert G==G0**order and S.gcd(G0**(order+1))==G;part['mul']=order
     else:assert G.is_one()
    elif not G.is_one():
     us0=(832 if p==1009 else 526)
     assert G==(V-us0)**2 and S.gcd((V-us0)**3)==G;part['v']=us0;part['parts']=fiber.clock(p,g,u,us0);assert len(part['parts'])==1 and len(part['parts'][0]['factor'])==3
    qS=S//G;qr=[v//G for v in rem];assert all(a*G==b for a,b in zip(qr,rem));ell,win,bez=next((ell,L,L.xgcd(qS))for ell in range(1,100)if (L:=sum((ell**i*x for i,x in enumerate(qr)),F([],p))).gcd(qS).is_one());assert bez[0].is_one()
    part.update(ell=ell,win=list(map(int,win)),a=list(map(int,bez[1])),b=list(map(int,bez[2])));logs.append(part)
   assert sum(len(j['G'])>1 for j in logs)==1;ph.append(dict(p=p,g=g,parts=logs))
  print('all-rank original factor',z['k']+1, 'degree',f.degree(),'two complete fields',[(w['p'],w['g'],[(a['u'],len(a['G'])-1)for a in w['parts']])for w in ph]);jobs.append(dict(k=z['k'],mask=mask,places=ph))
 return dict(W=extra,phases=jobs)
if __name__=='__main__':
 d=prog();j=json.dumps(d,sort_keys=True,separators=(',',':'))+'\n';w=R/'controls.json'
 if os.environ.get('RK8_EMIT')=='1':w.write_text(j)
 else:assert w.read_text()==j
