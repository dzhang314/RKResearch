"""Exact, guarded degree-42 carrier analysis; no numerical or reduction place is used."""
from flint import fmpz_poly as Z, fmpq_poly as Q
from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import combinations
from math import lcm,gcd,prod
import os
PTH=Path(os.environ.get("RK_RESEARCH_ROOT",Path(__file__).resolve().parent.parent))
old=SourceFileLoader('single',str(PTH/'sdirk-eight-depth-seven-single-first-level/certify.py')).load_module()
m=old.m;P=old.D['d42'];Qp=Q(P);g=Z([0,1]);key=(1,2,3,4)
F=lambda q:Q(q)%Qp
def inv(q):
 h,u,_=F(q).xgcd(Qp);assert h==1;return F(u)
def z(p):
 p=Q(p);assert p.denom()==1;return p.numer()
def rem(p):return z(F(p))
def prs(f):
 f=list(map(Q,f));den=lcm(*[int(p.denom())for p in f]);f=[z(p*den)for p in f];a=0
 for x in f:
  for n in x:a=gcd(a,abs(int(n)))
 assert a>0
 d=gcd(a,den);return (a//d,den//d),[z(Q(x)/a)for x in f]
def bil(i):
 d=m.covariance(key,[0],[i]);return [d[mask] for mask in (0,1,1<<i,1+(1<<i))]
f,_,_=m.projection(key);j=old.rowcubic()
a,b,c,d=f;h,jb,jc,jd=j
B=c*h-jc*a;C=d*h-jd*a;D=C+c*jb-jc*b;E=d*jb-jd*b;G=d*jc-jd*c
prefixLin=(B*G-C*E,D*G-E*E)
X=F(-prefixLin[0]*inv(prefixLin[1]))
aa=old.qgcd(f,j,Qp);assert len(aa)==2 and aa[0]==-X and aa[1]==1
def nextClock(i):
 a,b,c,d=bil(i);return F(-(a+b*X)*inv(c+d*X))
cs=[Q(g),X,F(2*X-g),nextClock(2),nextClock(3)]
# N=420 makes the diagonal integral; D times every ordinary clock then belongs to Z[420*g].
U=420
mu=Q([Q(P)[k]/U**k for k in range(len(P))]);H=z(mu/mu[42]);assert H[42]==1
DS=lcm(U,*[int(Q([x[i]/U**i for i in range(len(x))]).denom())for x in cs])
csn=[z(x*DS) for x in cs]
tri={1:prefixLin}
for i,l in [(2,3),(3,4)]:
 a,b,c,d=bil(i);tri[l]=(b*csn[1]+a*DS,d*csn[1]+c*DS)
def line_data(k):
 a,b=tri[k];u=inv(b)
 nonzero=int(u.denom());up=u.numer()
 fit=a*DS+b*csn[k];unit=b*up-Z([nonzero])
 assert not divmod(fit,P)[1]and not divmod(unit,P)[1]
 return up,nonzero,fit,unit
def poly4(a,b,c,d,M):
 return a*b*c*d*M[0]-(a*b*c+a*b*d+a*c*d+b*c*d)*M[1]+(a*b+a*c+a*d+b*c+b*d+c*d)*M[2]-(a+b+c+d)*M[3]+M[4]
es=[];vs=[];mom=[m.stack('C'*k+'N'*3)*DS**k*U**3 for k in range(5)]
for i,x in enumerate(csn):
 corner=[csn[(i+j)%5] for j in range(1,5)]
 es.append(prod((x-y for y in corner),start=Z([1])));vs.append(poly4(*corner,mom))
ce,en=prs(map(F,es));cv,vn=prs(map(F,vs))
ds0=DS**2*g*g;ds1=2*(DS*g*csn[1]+(csn[1]-DS*g)*DS*g)-csn[1]**2
Is=[(csn[1]-x)*vn[0]*ds0+(x-csn[0])*vn[1]*ds1 for x in csn];Ws=[a*b for a,b in zip(en,vn)]
ci,In=prs(map(F,Is));cw,Wn=prs(map(F,Ws))
sectors=[In[i]**2*prod((Wn[j]for j in range(5) if j!=i),start=Z([1])) for i in range(5)]
raw=sum(sectors,Z([]));ct,zz=prs([F(raw)]);tn=zz[0];uit=inv(tn);ti=uit.numer();tc=int(uit.denom())
assert F(tn*ti)==Z([tc])
def norm(p):return sum(abs(int(k))for k in p)
def slotsbits(raw,mult=3):
 q,r=divmod(raw,P);assert not r
 return (len(q), (norm(raw)*mult+norm(q)*norm(P)).bit_length()+16)
if __name__=='__main__':
 print('monic coordinates through 420g and common scaling',DS.bit_length(),len(H)-1, max(int(abs(k)).bit_length()for k in H))
 for k in tri:
  uv,no,fit,unt=line_data(k);print('clock',k,'pivot degrees',*[q.degree()for q in tri[k]],'units',no.bit_length(),'decoded',slotsbits(fit),slotsbits(unt))
 for name,raws,scale,p in [('cardinal',es,ce,en),('moment',vs,cv,vn),('line',Is,ci,In),('weight',Ws,cw,Wn)]:
  print(name,'scalar bits',[x.bit_length()for x in scale],'residual heights',max(norm(k).bit_length()for k in p),'gates',[slotsbits(z0*scale[1]-z1*scale[0])for z0,z1 in zip(raws,p)])
 print('final nonzero',tn.degree(),norm(tn).bit_length(),tc.bit_length(),'gates',slotsbits(ct[1]*raw-ct[0]*tn),slotsbits(tn*ti-Z([tc])))
