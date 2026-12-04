from sing6case import *
from itertools import combinations
def params(eta,a):
 qm=(X-eta)*(O/lam);qb=qm(1-scale*X);fish=lambda z:pm(z)/nz(qm(z));zb=[(1-z)/scale for z in zz];H3=fit0(zb,[-z*qb(z)/nz((z-1)*K(z))for z in zb]);S1=X-zeta
 def inlet(t):
  fz=lam*pm(t*s)/s**4;return EE(t,fz),WW(t,fz,B)
 ea,wa=inlet(a);la=wa[0]/nz(ea[0]);gf=fish(a*s)*K3(a)
 def eighth(x):
  ee,ww=inlet(x);ww=[t+(la*e-r)/nz(gf)*fish(x*s)*K3(x)for t,e,r in zip(ww,ea,wa)];return M([ea,ee,ww]).det()
 return locals()
T=hull0([Z,s,n,m,O]+zz);TT=P([sum((T[j]/(j-i)for j in range(i+1,10)),Z)for i in range(9)]);omega=lambda z:TT(z)/nz(T.derivative()(z))
def comp(q,a,b,hs):
 qm,S1=q['qm'],q['S1'];term=[1-scale*z for z in hs+[O,w5,u6]];B5=hull0(old+[a*s,b*s]);H6=hull0(term);C3=fit0(zz,[-qm(z)**2*S1(z)/nz(omega(z)*pm.derivative()(z)*B5(z)*H6(z))for z in zz]);kap=1/nz(C3[3]);return term,C3,kap
