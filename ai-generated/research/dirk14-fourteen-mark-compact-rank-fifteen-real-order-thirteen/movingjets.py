from prevgeom import *
from math import comb,prod
cst=ad.c;prod0=lambda vals:prod(vals,start=D(O));summ=lambda vals:sum(vals,D(Z))
def ffq(xs,der=True):
 s,m,n,b,th,a,bb,z,k,l,lam,beta,*zz=var(xs,der);t=(1-m)*(1+b);aa=ad.hull([D(Z),s,m,n,D(O)])
 mom0=lambda k:summ(co/(i+k+1)for i,co in enumerate(aa))
 p=ad.lin([[mom0(i+j)for i in range(4)]for j in range(4)],[-mom0(j+4)for j in range(4)])+[D(O)]
 f1=summ(co*mom0(i+4)for i,co in enumerate(p));F=240*b**4-240*th*b**3+(96*th**2+24*th)*b**2+(-16*th**3+16*th)*b+th**4-th**2
 pb=[summ(co*comb(j,i)*(-t)**i for j,co in enumerate(p)if j>=i)for i in range(5)];bm=[D(O)]
 for j in range(1,6):bm.append(bm[-1]*j/(j+th))
 f2=summ(d*w for d,w in zip(pb,bm[1:]));old=[(1-u)*s,u*s,s];f0=[oldmark[j]*s**4 for j in (2,3,4)];pc=[ad.pp(p,x)for x in old]
 q0,q1,et=ad.lin([[f,f*x,v]for f,x,v in zip(f0,old,pc)],[x*v for x,v in zip(old,pc)]);q=[q0,q1];Q=[ad.pp(q,x)for x in zz]
 diff=lambda p:[v*i for i,v in enumerate(p)if i]
 pz=[ad.pp(p,x)for x in zz];dp=[ad.pp(diff(p),x)for x in zz];T=ad.mul(aa,p);ht=[summ(v/(j-i)for j,v in enumerate(T)if j>i)for i in range(9)]
 hs=ad.pp(ht,s);hz=[ad.pp(ht,x)for x in zz];wt=[f/ad.pp(diff(T),x)for x,f in zip(zz,hz)];ch=[x*hs/(s*f)for x,f in zip(zz,hz)]
 vbeta=[summ(pb[j]*bm[j-i] for j in range(i+1,5))for i in range(4)];xb=[(1-x)/t for x in zz];H=[-e*w/ad.pp(vbeta,e)for e,w in zip(xb,Q)] # common nonzero scale
 ca=[ad.hull([D(Z),s]+zz[:i]+zz[i+1:])for i in range(4)];ic=[ad.scale(ad.prim(h),1/ad.pp(h,x))for h,x in zip(ca,zz)];iv=ad.prim(ad.mul([D(Z),-s,D(O)],p));js=ad.pp(iv,s)
 b5=[prod0(x-z for z in old+[a*s,bb*s])for x in zz];b6=[v*(x-z)for x,v in zip(zz,b5)];b8=[v*(x-k)*(x-l)for x,v in zip(zz,b6)]
 it=[[ad.pp(h,x)for h in ic]for x in zz];i0=[ad.pp(h,s)for h in ic];iz=[ad.pp(iv,x)for x in zz];j0=[x-w*js for x,w in zip(iz,ch)]
 jmat=[[y-w*j for y,j in zip(row,i0)]for row,w in zip(it,ch)];kmat=[[y-w*j/js for y,j in zip(row,i0)]for row,w in zip(it,iz)]
 e1=[y2**2/(pd*v*(x-k))for x,y2,pd,v in zip(zz,Q,dp,b6)];e2=[y2**2/(pd*v*(x-l))for x,y2,pd,v in zip(zz,Q,dp,b6)]
 eq1=summ(x*y for x,y in zip(e1,j0));eq2=summ(x*y for x,y in zip(e2,j0));vr=[v*(x-k)/q for x,v,q in zip(zz,b6,Q)]
 eq3=summ(v*summ(d*w for d,w in zip(row,vr))for v,row in zip(e1,jmat));eq4=summ(q**3/(w*dd**2*h*b)for q,w,dd,h,b in zip(Q,wt,dp,H,b8))
 pts=old+[a*s,bb*s,z]
 def marks(count):
  rr=pts[:count];return [ad.pp(q,x)/(ad.pp(p,x)*prod0(x-y for j,y in enumerate(rr)if j!=i))for i,x in enumerate(rr)]
 m5,m6=marks(5),marks(6);spec=[]
 for i in range(5):
  pv=lambda x:x**(i+1)*(x-s);jp=lambda x:x**(i+3)/(i+3)-s*x**(i+2)/(i+2)
  spec.append(summ(mc*jp(x)for mc,x in zip(m6,pts))-lam*jp(s)-beta*summ(mc*pv(x)for mc,x in zip(m5,pts)))
 return rr([f1,f2,F,eq1,eq2,eq3,eq4,*spec,*pz],der)
init=['.5363292381309196','.44314848202534924','.06615484617775180','.02581550561096491','.92814909549608677','-2.450779283640315','1.6064209969328395','.91103037199694878','.52651393134205896','.61843492261650673','-1348707.8575305','2.1000026592084','.21232770943739546','.52525579025201504','.78743467923897682','.93380679087342643']
if __name__=='__main__':
 box,rep=certify(ffq,init,'1e-185');print([v.str(16)for v in box]);print('certificate',*[v.str(9)for v in rep])
