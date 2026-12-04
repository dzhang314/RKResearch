from pathlib import Path
import os,sys
import hashlib
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent));prev=base/'dirk14-tilted-fourteen-marks-seven-complete-order-thirteen';assert hashlib.sha256((prev/'SHA256SUMS').read_bytes()).hexdigest()=='720fc752b0c4dbc8f44ccd7b6cc34dc4c0d4a3eff022f749429cb8ad60de9fd1'
for line in (prev/'SHA256SUMS').read_text().splitlines():
 sha,name=line.split();assert hashlib.sha256((prev/name).read_bytes()).hexdigest()==sha
sys.path.insert(0,str(prev))
from tiltsource import *
import tiltjets as ad
from math import prod
ctx.dps=435;D=ad.D
from flint import arb as A,arb_poly as P,arb_mat as M
def rt(f,seed,r='.00001'):
 a=A(seed)-A(r);b=A(seed)+A(r);sg=f(a)>0;assert sg and f(b)<0 or f(a)<0 and f(b)>0,(str(seed),f(a),f(b))
 for _ in range(1000):
  c=((a+b)/2).mid();q=f(c)
  if 0 in q:break
  if(q>0)==sg:a=c
  else:b=c
 return a.union(b)
def cert(fun,sds):
 n=len(sds);c=list(map(A,sds))
 for _ in range(9):
  f,J=fun([D(z,[O if i==j else Z for j in range(n)])for i,z in enumerate(c)]);step=sole(J,f);c=[(z-t).mid()for z,t in zip(c,step)]
 f,J=fun([D(z,[O if i==j else Z for j in range(n)])for i,z in enumerate(c)]);rad=A('1e-240'if n==5 else '1e-190');bx=[z+A(0,rad)for z in c];ij=M([[z.mid()for z in row]for row in J.tolist()]).inv();dr=M([[int(i==j)for j in range(n)]for i in range(n)])-ij*fun([D(z,[O if i==j else Z for j in range(n)])for i,z in enumerate(bx)])[1];rn=max(sum(abs(z).upper()for z in row)for row in dr.tolist());di=max(abs(z).upper()for z in ij*M([[z]for z in f]));assert di+rad*rn<rad;return bx,(di,rn,J.det())
ps=[P([O]),X]
for j in range(1,8):ps.append(((2*j+1)*X*ps[-1]-j*ps[-2])*(O/(j+1)))
jj=[ps[i+1].derivative()for i in (5,6,7)];jj=[q*(O/q[q.degree()])for q in jj];coef=[(1+A(5).sqrt())*(-O/10),(1-A(5).sqrt())*(-O/10)]
def scalar(q,save=False):
 s,n,m,a,b=q;H=ad.add(ad.add([D(z)for z in jj[2].coeffs()],[D(z)*a for z in jj[1].coeffs()]),[D(z)*b for z in jj[0].coeffs()]);cs=[2*z-1 for z in (s,n,m)];K=ad.divmon(H,ad.hull(cs));e=[ad.pp(H,z)for z in cs]+[ad.pp(K,2*q*s-1)-ad.pp(K,2*s-1)*r for q,r in zip((1-u,u),coef)]
 if save:return P([z.v for z in K])(2*X-1)*(O/16)
 return [q.v for q in e],M([q.d for q in e])
(s,n,m,ja,jb),cert1=cert(scalar,['.65361192888167','.34279571757109','.058482403685351','.016164165717354','.12471631496124']);pm=scalar([D(z)for z in(s,n,m,ja,jb)],True);zz=[rt(pm,z)for z in('.1834316294','.9412728807','.8154559588','.4968673981')]
old=[s*(1-u),s*u,s];f0=[s**4*oldmark[j]for j in(2,3,4)];lam=f0[2]/nz(pm(s))
for t,z in zip(old,f0):assert 0 in z-lam*pm(t)
p0=pm(1-X)
def beta(q):
 th,rr=q;d=(1-m)*(1+rr);mu=[D(O)]
 for j in range(1,6):mu.append(mu[-1]*j/(j+th))
 c=sum((d**j*mu[j+1]*p0[j]for j in range(5)),D(Z));G=240*rr**4-240*th*rr**3+(96*th**2+24*th)*rr**2+(-16*th**3+16*th)*rr+th**4-th**2
 return [c.v,G.v],M([c.d,G.d])
(th,rho),cert2=cert(beta,['.9277562718187319','-.04254776001206929']);d=(1-m)*(1+rho);pb=pm(1-d*X);v=(1-m)/d;mu=[O]
for j in range(1,6):mu.append(mu[-1]*j/(j+th))
K=P([sum((pb[i]*mu[i-j]for i in range(j+1,5)),Z)for j in range(4)]);T=hull0([Z,s,n,m,O]+zz);TT=P([sum((T[j]/(j-i)for j in range(i+1,10)),Z)for i in range(9)]);omega=lambda z:TT(z)/nz(T.derivative()(z))
def gg(eta,zeta,a):
 qm=(X-eta)*(O/lam);qb=qm(1-d*X);fish=lambda z:pm(z)/nz(qm(z));zb=[(1-z)/d for z in zz];H3=fit0(zb,[-z*qb(z)/nz((z-1)*K(z))for z in zb])
 def inlet(t):
  fz=lam*pm(t*s)/s**4;return EE(t,fz),WW(t,fz,B)
 ea,wa=inlet(a);la=wa[0]/nz(ea[0]);gf=fish(a*s)*K3(a)
 def eighth(x):
  ee,ww=inlet(x);ww=[t+(la*e-r)/nz(gf)*fish(x*s)*K3(x)for t,e,r in zip(ww,ea,wa)];return M([ea,ee,ww]).det()
 return locals()
