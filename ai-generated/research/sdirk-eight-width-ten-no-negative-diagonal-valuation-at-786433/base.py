from pathlib import Path
import sys
THIS=Path(__file__).resolve().parent;UNIT=THIS.parent/'sdirk-eight-width-ten-no-unit-diagonal-at-786433';sys.path.insert(0,str(UNIT))
from fibres import p,F,KP as FF,so,ZZ,Z,make,alltests,reduce,comb,gcd,split
from flint import fmpq_poly as Q,fmpq as Rat,fmpq_mpoly_ctx as QZ
def prepare(alternate):
 s=make(alternate);_,js,qs=alltests(alternate)
 a=list(zip(('S','G','H-','H+','extra010','extra011','extra020','extra021','qrank010','qrank011'),s+js[0]+js[1]+qs[0]));return [(n,z.to_dict())for n,z in a]
def factorbase(ds):
 C=ZZ.get(('s','p'));s,pi=C.gens();top=[]
 for n,d in ds:
  deg=max(i for i,j,k in d);top.append(C.from_dict({(int(j),int(k)):v for(i,j,k),v in d.items()if i==deg}))
 S,G=top[:2];h,a=S.factor();assert h%p and S==h*pi**12*(s-pi-1)**3*(2*s-4*pi-1)**3
 def face(w,n):
  dd=w.to_dict();return F([int(dd.get((i,n-i),0))for i in range(n+1)],p)
 fac=[face(w,n)for w,n in ((S,18),(G,15))];assert fac[0].gcd(fac[1]).is_one()and(fac[0].degree()==18 or fac[1].degree()==15)
 def value(z,a,b,k,e):
  d=z.to_dict();n=max(i+j for i,j in d);x=Z([0,1]);sr=a+b*x;pr=k*x
  return sum((int(v)*sr**i*pr**j*e**(n-i-j)for (i,j),v in d.items()),Z([]))
 pts={}
 for name,l,deg in [('P',(0,1,0,1),[(1,5),(2,2),(3,2)]),('A',(1,1,1,1),[(1,1),(14,1)]),('B',(1,4,2,2),[(15,1)])]:
  f=value(G,*l);assert f.degree()==15;h,q=f.factor();assert h%p and sorted((f.degree(),m)for f,m in q)==deg
  fi=F([1],p)
  for f,m in q:
   v=F(list(map(int,f)),p);assert v.degree()==f.degree()and v.gcd(v.derivative()).is_one()and fi.gcd(v).is_one();fi*=v;pts[name,f.degree()]=f
  if name=='B':
   cut=value(top[4],*l);assert F(list(map(int,cut)),p).gcd(fi).is_one()
 print('gamma-infinity complete finite projective support: P line 1/2/3, A line 1/14, B line 15 removed; top binary coprime and all residue degrees preserved',flush=True)
 return pts
