from base import *
import jets as ad
from types import SimpleNamespace
D,lin,pp,mul,add,scale,divmon,hull=ad.D,ad.lin,ad.pp,ad.mul,ad.add,ad.scale,ad.divmon,ad.hull
v7,fa7,bt8,fb8,c9=A0,fa0,b80,fb,c90
def sq(x):
 v=nz(x.v.sqrt());return D(v,None if x.d is None else [z/(2*v)for z in x.d])
def jvec(v):return [D(z)for z in v]
def deter(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0])
def ddet(rows):
 # via Schur after selecting a stable minor, rather than derivative of singular full determinant.
 co=lin([z[:4]for z in rows[:4]],[z[4]for z in rows[:4]]);return rows[4][4]-sum((v*w for v,w in zip(co,rows[4][:4])),D(Z))
def fraw(XS,ab,rr,ds=False,det=False):
 n=len(XS);ad.width=n;xx=[D(t,[O if i==j else Z for j in range(n)]if ds else None)for i,t in enumerate(XS)];kg=xx[0]/1000;lev=xx[1]*10000;root=xx[2:11]
 giv=[D(z)for z in ((1-u)*s,u*s,s,v7*s,bt8*s)];vv=[D(z*s**4)for z in (oldmark[2],oldmark[3],oldmark[4],fa7,fb8)]
 SS=ad.fit(giv,[kg*pp(T0.coeffs(),t)/z-z for t,z in zip(giv,vv)])
 def bmark(t):
  sv=pp(SS,t);dis=sv*sv+4*kg*pp(T0.coeffs(),t);return (-sv+(1 if sv.v<0 else -1)*sq(dis))/2
 giv+=[D(c9*s),D(O)];vv+=[bmark(t)for t in giv[-2:]];m=mset;K=hull0(uu);F4=fit0(uu,[-O/H_0(t)for t in uu])
 mat=[[pp(K.coeffs(),t)*t**j for j in range(3)]+[-z*t**j for j in range(4)]for t,z in zip(giv,vv)]
 sol=lin(mat,[-pp(F4.coeffs(),t)+z*t**4*lev for t,z in zip(giv,vv)]);F=add(jvec(F4.coeffs()),mul(jvec(K.coeffs()),sol[:3]));L=sol[3:]+[lev];G=add(add(mul(F,F),mul(SS,mul(L,F))),scale(mul(jvec(T0.coeffs()),mul(L,L)),-kg));quot=divmon(G,hull(giv));qs=[pp(quot,t)/quot[-1]for t in root]
 fresh=root+[D(m[-1]),D(O)];ff=[pp(F,t)/pp(L,t)for t in root]+[D(Z),vv[-1]];r0=[giv[i]for i in(0,1,3,4,5)];f0=[vv[i]for i in(0,1,3,4,5)]
 Pp=[mul(jvec((X*(X-s)).coeffs()),ad.fit(r0,[-z*t**j/t for t,z in zip(r0,f0)]))for j in range(3)]
 Qq=[jvec(((X-s)*X**j).coeffs())for j in range(3)]
 ee=[[pp(p,t)+z*pp(q,t)for p,q in zip(Pp,Qq)]for t,z in zip(fresh,ff)]
 ids=[i for i in range(11)if i not in ab];mm=[[t**j for j in range(5)]+[z*t**j for j in range(4)]for t,z in ((fresh[i],ff[i])for i in ids)]
 sol=lin(mm,[-fresh[i]**5 for i in ids]);P0=sol[:5]+[D(O)]
 def integral(q):return sum((z/(i+1)for i,z in enumerate(q)),D(Z))
 goal=[integral(mul(P0,ad.prim(p)))for p in Pp];qs.append(deter(ee[ab[0]],ee[ab[1]],goal))
 tail=list(rr)+[10];y=[1-fresh[i]for i in tail];f=[ff[i]for i in tail];t=y[2];ga=t*t/(6*f[2])
 def fit2(j):
  v=y[j];m=f[j];rw=[v,v*v/2,v**3/3+ga*m*v]
  taps=lin([[y[i]**r for i in range(j,4)]for r in range(4-j)],rw[:4-j])
  return [sum((c*y[i]**3 for i,c in zip(range(j,4),taps)),D(Z))-v**4/4,sum((c*y[i]*f[i]for i,c in zip(range(j,4),taps)),D(Z))]
 b2,b3=fit2(1),fit2(2);ar,be=lin([[f[i]*y[i],f[i]*y[i]**2]for i in(1,2)],[b2[0],b3[0]]);c,d=lin([[f[i]*y[i],f[i]*y[i]**2]for i in(1,2)],[b2[1],b3[1]])
 yy=y[0];fz=f[0];tar=[yy,yy**2/2,yy**3/3+ga*fz*yy,yy**4/4+fz*yy*(ar+be*yy),fz*yy*(c+d*yy)]
 ma=[[v**j for v in y]+[tar[j]]for j in range(4)]+[[v*z for v,z in zip(y,f)]+[tar[4]]];qs.append(ddet(ma))
 if det:return SimpleNamespace(fresh=fresh,ff=ff,ee=ee,giv=giv,vv=vv,Pp=Pp,Qq=Qq,F=F,L=L,S=SS,G=G,K=kg,r2=(ar,be,c,d),M=M)
 return M([[z.v]for z in qs]),M([ad.dm(z)for z in qs])if ds else None
def refine(kn,ids,rids):
 for i in range(10):
  R,J=fraw(kn,ids,rids,True);dx=sole(J,[r[0]for r in R.tolist()]);kn=[(v-d).mid()for v,d in zip(kn,dx)]
  if max(abs(z).upper()for z in dx)<A('1e-180'):break
 return kn
CENTER=['1.8718075540552991809255', '0.5024463933102944684894', '-3.986873311498224028311', '-0.088207604421737567068', '0.0506690712595893315397', '0.1609718209578499286550', '0.4540750152180872460343', '0.4781169686092010004381', '0.8694342581814883637888', '0.9521945052539155403067', '1.4370025295377011940445']

ab=(3,8);rv=(5,6,2)
kn=refine([A(x)for x in CENTER],ab,rv);rad=A('1e-110')
box=[v+A(0,rad)for v in kn];rc,J=fraw(kn,ab,rv,True);_,jb=fraw(box,ab,rv,True)
inv=J.inv();I=M([[int(i==j)for j in range(11)]for i in range(11)])
mov=max(abs(r[0]).upper()for r in (inv*rc).tolist());lip=max(sum((abs(v).upper()for v in row),Z)for row in (I-inv*jb).tolist())
assert mov+lip*rad<rad and mov<A('7.33e-241') and lip<A('8.71e-69') and A('1.94e-16')<J.det()<A('1.95e-16')
geo=fraw(box,ab,rv,False,True)
poly=lambda a:P([v.v for v in a])
kg,level=geo.K.v,box[1]*10000
known,knownz=[[t.v for t in r]for r in (geo.giv,geo.vv)]
SS,F,L,G=map(poly,(geo.S,geo.F,geo.L,geo.G))
rr=box[2:];allr=known+rr
def rough(t,z=None):
 z=F(t)/nz(L(t))if z is None else z
 n=[t-x for x in allr if 0 not in t-x];assert len(n)==15
 return t,kg*L(t)/nz(z*G[16]*prod(n,start=O)),z
def meas(t):return t,(H_0(t)+O/nz(F(t)))/nz(T0.derivative()(t)),Z
