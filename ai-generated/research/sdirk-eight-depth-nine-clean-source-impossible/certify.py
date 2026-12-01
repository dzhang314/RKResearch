"""Original smooth vertical sections in the three sextic diagonal fields: actual transverse orders."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
import json,sys,os
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'sdirk-eight-depth-nine-source-zero-diagonal-and-ratio-integrality'))
from series import *
fiber=SourceFileLoader('originalCharZeroSextics',str(D.parent/'sdirk-eight-depth-nine-source-rank-loss-impossible/certify.py')).load_module()
prev=fiber.prev
def swap(SS,c,U,K):
 A={}
 for j,(a,b)in enumerate(zip(*SS)):
  for i in range(1+max(a.degree(),b.degree())):
   z=K(a[i])+K.mul(U,K(b[i]))
   if z.is_zero():continue
   for h in range(j+1):
    n=comb(j,h)*c**(j-h)
    if n:A[h,i]=A.get((h,i),K(0))+n*z
 return {k:z for k,z in A.items()if not z.is_zero()}
def read(qq,SS,K,g0,U,c,n=22):
 Jet.ring=K;Jet.N=n;B=swap(SS,c,U,K);assert sum((K.mul(z,g0**j if K.red else (g0**j)%K.M)for(i,j),z in B.items()if i==0),K(0)).is_zero()
 ga=hs(B,K,g0,n);v=Jet.mono(0,c)+Jet.mono(1,1);q=[evq(z,ga,v,U)for z in qq];res=at_zero(q,U,v,ga)
 return [(a.lo,a.end,a.a[0]if a.a else None)for a in res],[(a.lo,bool(a.a))for a in q]
def run():
 qq=qstored();_,SS=shape();Qq=prev.polys();rec=[]
 # Common integer cofactor scale and forward T scale of the independent public I_3.
 C=fmpz_mpoly_ctx.get(('g','v','u'));g,v,u=C.gens();q,_=fiber.s.core(g,u,v);h=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);hh=0
 from math import gcd
 for z in q:hh=gcd(hh,int(((z//h)%(u*u-2*u-1)).content()))
 for i,c in [(5,0),(4,1),(0,2)]:
  M=fiber.factors()[i];K=Coef(M);U=fiber.lift(M,fiber.vals(Qq,c),c);g0=Q([0,1]);a,cs=read(qq,SS,K,g0,U,c,11);positions=[s for s,t,z in a];assert positions==[[75,75,63,57],[50,50,42,38],[25,25,21,19]][c]and all(z is not None and s<t for s,t,z in a);rr=[]
  for p,u0 in [(1009,440),(1031,559)]:
   d=0;gs=nmod_poly(list(map(int,M)),p);assert gs.degree()==6 and gs.gcd(gs.derivative()).is_one();sl=pow(hh,16,p)*pow(2*u0*u0,-3,p)%p;assert sl
   for ff,e in gs.factor()[1]:
    kk=Coef(M,True,p,ff);u=kk(U)
    if u!=u0:continue
    d+=ff.degree();b,qv=read(qq,SS,kk,kk(g0),u,c,11);assert [x for x,t,z in b]==positions and all(kk(z)==b[j][2]for j,(x,t,z)in enumerate(a));r=b[-1][2]*sl;assert not r.is_zero()
    # Explicit nonzero derivative and original field location for the henselian argument.
    B=swap(SS,c,u,kk);dv=sum((j*kk.mul(z,kk(g0)**(j-1))for(h,j),z in B.items()if h==0 and j),kk(0));assert not dv.is_zero()
    rr.append(dict(p=p,u=u0,f=list(map(int,ff)),j3=list(map(int,r.to_list())),slope=list(map(int,dv.to_list()))))
   assert d==3
  rec.append(dict(c=c,F=list(map(int,M)),U=[list(map(int,U.numer())),int(U.denom())],orders=positions,sections=rr));print('vertical center',c,'exact original minor orders',*positions,'all common field orientations and transverse derivative units verified at both places')
 return rec
if __name__=='__main__':
 raw=json.dumps(run(),sort_keys=True,separators=(',',':'))+'\n';target=D/'controls.json'
 if os.getenv('RK8_EMIT')=='1':target.write_text(raw)
 else:assert target.read_text()==raw
