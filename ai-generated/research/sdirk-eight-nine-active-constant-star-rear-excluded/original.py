from functools import lru_cache
from flint import fmpq as Rat,fmpq_poly as qp,fmpq_mpoly_ctx,nmod_poly,nmod_mpoly_ctx
from itertools import combinations
from math import gcd,lcm,prod,factorial
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-nine-active-constant-reverse-diagonal-finite'))
from front import front,front0,singular
C=fmpq_mpoly_ctx.get(('X','w','g','s','v'));X,w,g,s,v=C.gens();one=C.constant(1);zero=one-1;rel=v*v-Rat(1,2)
def can(q):return q%rel
def cv(q):return C.from_dict({(i,0,j,k,t):e for (i,j,k,t),e in q.to_dict().items()})
def conj(q):return C.from_dict({m:(-e if m[-1] else e) for m,e in q.to_dict().items()})
def div(q,t):
 q,t=can(q),can(t);tt=conj(t);z,r=divmod(can(q*tt),can(t*tt));assert not r and can(z*t)==q;return z
def Hor(c,x):
 y=zero
 for h in list(c)[::-1]:y=can(y*x+h)
 return y
def ev(q,i,x):
 d=q.to_dict();df={}
 for m,t in d.items():h=m[i];j=tuple(a if k!=i else 0 for k,a in enumerate(m));df.setdefault(h,{})[j]=t
 return Hor([C.from_dict(df.get(j,{})) for j in range(q.degrees()[i]+1)],x)
def linres(T,P,idx):
 a,b=ev(T,idx,zero),div(T-ev(T,idx,zero),(X,w,g,s)[idx]);c,d=ev(P,idx,zero),div(P-ev(P,idx,zero),(X,w,g,s)[idx]);assert b.degrees()[idx]==d.degrees()[idx]==0;return can(b*c-a*d)
def primitive(z):
 dd=z.to_dict();den=lcm(*(int(i.q) for i in dd.values()));nn=[int(w.p)*(den//int(w.q)) for w in dd.values()];cc=gcd(*nn);return (z*den)/cc
def bez3(a,b,idx=0):
 def coeff(q):
  d=q.to_dict();return [C.from_dict({tuple(h if k!=idx else 0 for k,h in enumerate(m)):n for m,n in d.items() if m[idx]==j}) for j in range(4)]
 a,b=coeff(a),coeff(b);M=[[zero]*3 for _ in range(3)]
 for i in range(1,4):
  for j in range(i):
   h=can(a[i]*b[j]-a[j]*b[i])
   for k in range(i-j):M[i-1-k][j+k]+=h
 return can(sum((M[0][j]*can(M[1][(j+1)%3]*M[2][(j+2)%3]-M[1][(j+2)%3]*M[2][(j+1)%3]) for j in range(3)),zero))
@lru_cache(None)
def orig(fr):
 A=2+2*v;B=2-2*v if fr else 3+4*v;m=zero if fr else (1+6*v)/2;ha=(A-1)/2;hb=(B-1-m)/2;L=lambda z:Hor([1,-20,90,-140,70],z);M=lambda z:Hor([-1,12,-30,20],z);LA,LB,MA,MB=[F(can(g*t)) for F,t in ((L,A),(L,B),(M,A),(M,B))];H=can(LA*LB);V=can((B-A)*H);z0=lambda Y:can(ha*LB*(B-Y)+hb*LA*(Y-A));z1=lambda Y:can(MA*LB*(B-Y)+MB*LA*(Y-A));Z0=lambda Y:can(ha*LB*(g*B-Y)+hb*LA*(Y-g*A));Z1=lambda Y:can(MA*LB*(g*B-Y)+MB*LA*(Y-g*A));hs=div(-(s**3/3-s*s-(A+B)*(s*s/2-s)+A*B*(s-1)),-4*one/3+2*(A+B)-2*A*B);sAB=can((s-A)*(s-B));Den=div(can(V*M(g*s)-z1(s)*L(g*s)),sAB);Num=div(can(V*hs-z0(s)*L(g*s)),sAB);sig=div(can((hb*LA-ha*LB)*Den-(MB*LA-MA*LB)*Num),can(g*H));de=div(Den,g*g);hp=div(can(Z0(X)*L(X)*Den+Num*can(g*V*M(X)-Z1(X)*L(X))),can(g*H));hden=div(can(g*V*Den),can(g*H));x=1-g;c0=x-g;B2=(X-c0)**2-g*g*w;l=L(X);hq,hr=divmod(hp,B2);lq,lr=divmod(l,B2);assert hr.degrees()[0]<=1 and lr.degrees()[0]<=1;T=can(ev(hp,0,x)+g*g*ev(hq,0,x));r0=ev(T,1,zero);r1=div(T-r0,w);Z=can(g*g*(hq*lr-lq*hr)+hp*(L(x)+g*g*ev(lq,0,x)));J=div(can(Z-ev(Z,0,x)),X-x);ja,jb,js=[ev(J,0,can(g*t)) for t in (A,B,s)];f4=div(can((B-A)*g*ha*hb*hden*J-hp*can(hb*(g*B-X)*ja+ha*(X-g*A)*jb)),can((X-g*A)*(X-g*B)));fs=ev(f4,0,g*s);U=div(f4-fs,X-g*s);S=primitive(div(linres(T,fs,1),can(g**5*de)));Mc=primitive(div(ev(linres(T,U,1),0,g*X),g**4));a,b=map(cv,front(fr)[:2]);Ef=cv(front0(fr));Ns=[]
 for j,n in ((a,12),(b,15)):
  F=primitive(div(bez3(Mc,j),can(g**n*H**3*de**2*sig**2)));Ns.append(F)
 assert S.degrees()[2:4]==(21,8) and Mc.degrees()[:4]==(3,0,30,10) and [q.degrees()[2:4] for q in Ns]==[(93,33),(90,33)]
 print('symmetric original star, both true fifth eliminants',fr,T.degrees(),fs.degrees(),S.degrees(),Mc.degrees(),[q.degrees() for q in Ns],flush=True);return S,Ef,*Ns,{'H':H,'g':g,'xA':can(x-g*A),'xB':can(x-g*B),'sing':cv(singular(fr)),'quart':can(hb*LA-ha*LB),'den':de,'num':Num,'sig':sig,'r0':r0,'r1':r1}
def intbasis(q): # paired integer coefficients in basis 1,sqrt(2)=2v
 d=q.to_dict();c=lcm(*(int(z.q)*(2 if m[-1] else 1) for m,z in d.items()));out={m:int(z.p)*(c//(int(z.q)*(2 if m[-1] else 1))) for m,z in d.items()};co=gcd(*out.values());return {m:a//co for m,a in out.items()}
def proth():
 for k in range(2**17+1,2**21,2):
  p=(k<<40)+1
  for a in [3,5,7,11,13,17,19,23,29,31]:
   if pow(a,(p-1)//2,p)==p-1:
    z=pow(a,(p-1)//8,p);delta=(z+pow(z,-1,p))%p;assert delta**2%p==2 and 0<k<(1<<40) and k%2==1;yield p,a,delta;break
def modbasis(q,p,sg):
 K=nmod_mpoly_ctx.get(('g','s'),p);d={}
 for (i,h,j,k,t),a in q.items():
  assert i==h==0;m=(j,k);d[m]=(d.get(m,0)+a*(sg if t else 1))%p
 return K.from_dict(d)
@lru_cache(None)
def lift(fr):
 S,E=orig(fr)[:2];a,b=map(intbasis,(S,E));bound=(1<<9)*factorial(19)*(sum(abs(z)*(2 if m[-1] else 1) for m,z in a.items()))**11*(sum(abs(z)*(2 if m[-1] else 1) for m,z in b.items()))**8;aa=[0]*472;bb=[0]*472;M=1;ps=0
 for p,n,sg in proth():
  zs=[]
  for v0 in (sg,-sg):
   sm,em=modbasis(a,p,v0),modbasis(b,p,v0);assert sm.degrees()==(21,8) and em.degrees()==(30,11);r=sm.resultant(em,1);d=r.to_dict();assert r.degrees()==(471,0);zs.append([int(d.get((j,0),0)) for j in range(472)])
  ivm=pow(M,-1,p);i2=pow(2,-1,p);ids=pow(2*sg,-1,p)
  for j,(j0,j1) in enumerate(zip(*zs)):
   aa[j]+=M*((((j0+j1)*i2-aa[j])*ivm)%p);bb[j]+=M*((((j0-j1)*ids-bb[j])*ivm)%p)
  M*=p;ps+=1
  if M>2*bound:break
 assert M>2*bound and (ps,M.bit_length(),bound.bit_length())==((27,1540,1497) if fr else (40,2281,2275))
 out=[]
 for z in (aa,bb):
  cs=[x if 2*x<=M else x-M for x in z];assert max(map(abs,cs))<=bound;out.append(cs)
 cont=gcd(*out[0],*out[1]);ZZ=C.from_dict({(0,0,j,0,t):n*(2 if t else 1)//cont for t,col in enumerate(out) for j,n in enumerate(col) if n});print('full original star diagonal recovered',fr,ps,M.bit_length(),bound.bit_length(),ZZ.degrees(),flush=True);return ZZ
