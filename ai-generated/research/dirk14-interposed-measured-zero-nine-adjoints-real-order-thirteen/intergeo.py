from intereight import *
from pathlib import Path
import sys,os
import hashlib
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent));tdir=base/'dirk14-tilted-fourteen-marks-seven-complete-order-thirteen'
assert hashlib.sha256((tdir/'SHA256SUMS').read_bytes()).hexdigest()=='720fc752b0c4dbc8f44ccd7b6cc34dc4c0d4a3eff022f749429cb8ad60de9fd1'
for line in (tdir/'SHA256SUMS').read_text().splitlines():
 h,f=line.split();assert hashlib.sha256((tdir/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base/'dirk14-tilted-fourteen-marks-seven-complete-order-thirteen'))
from tiltsource import K3,Ps,Qs,B,JP,oldmark,EE,WW,hull0,fit0
scale=d;qm=Q;pm=p;eta=et;fish=lambda z:pm(z)/nz(qm(z));old=s3;zz=zi
T=hull0([Z,s,n,O]+zz);TT=P([sum((T[j]/(j-i)for j in range(i+1,9)),Z)for i in range(8)]);omega=lambda z:TT(z)/nz(T.derivative()(z))
def inlet(a):
 aa=a*s;fa=(aa-eta)*fish(aa)/s**4;ea=EE(a,fa);wa=WW(a,fa,B);la=wa[0]/nz(ea[0]);gf=fish(aa)*K3(a)
 def back(x):
  tt=s*x;fz=(tt-eta)*fish(tt)/s**4;ee=EE(x,fz);ww=WW(x,fz,B);ww=[z+(la*ri-ro)/nz(gf)*fish(tt)*K3(x)for z,ri,ro in zip(ww,ea,wa)];return M([ea,ee,ww]).det()
 return ea,wa,la,gf,back
def I(a,b,seed,ur,verbose=False):
 al=A(a);ea,wa,la,gf,back=inlet(al);be=rt(back,b);B5=hull0(old+[s*al,s*be]);xs,gg,rr,ks,ls,der,F,G,sg=sixth(seed);u6=rt(sg,ur);nz(F[0](u6));d6=1-d*u6;term=[1-d*t for t in hs+[xs[-1]]];H5=hull0(term);C3=fit0(zz,[-qm(z)**3/nz(omega(z)*pm.derivative()(z)*B5(z)*H5(z))for z in zz]);kap=-pm(d6)/nz(C3(d6));C4=pm+kap*C3; 
 return locals()
