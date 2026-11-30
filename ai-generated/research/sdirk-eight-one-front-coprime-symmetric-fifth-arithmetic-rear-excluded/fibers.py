from arith import *
from sixth import fm,fres
def classify(p,v):
 T,F,R=projection(p,v);td=T.to_dict();fd=F.to_dict();T0,F0,hs,pars=get();Ad,Sn,Pd,Pn,Pu=pars;q0,q1,delta,*_=hs;g=X;x=1-g;zL=[1,-20,90,-140,70];p0=g*q0;q=lambda z:p0+q1*z;Sphys=Sn*Pu;N3=lambda z: Pd*z*z-g*Sphys*z+g*g*Pn
 guards={'diag':g,'pole':sum((zL[i]*(-p0)**i*q1**(4-i) for i in range(5)),K(0)),'qx':q(x),'denS':Ad,'denP':Pu,'hpair':delta,'q1':q1,'qa':q(g*A0),'qearly':Pd*q0*q0+Sphys*q0*q1+Pn*q1*q1,'headpair':Sn*Sn*Pd-4*Pn*Ad*Ad,'aEarly':Pd*A0*A0-Sphys*A0+Pn,'bEarly':Pd*B0*B0-Sphys*B0+Pn,'Ax':g*A0-x,'PEnd':N3(x)}
 good=R;B=[]
 for nm,z in guards.items():
  redz=red(z,p,v);h0=good.gcd(redz)
  if h0.degree()==0:continue
  h=h0//h0.gcd(h0.derivative());B.append((nm,h.degree()))
  while (h1:=good.gcd(redz)).degree()>0:good=good//h1
 good=good/good.leading_coefficient();print('first direct-guard split',p,v,good.degree(),good.gcd(good.derivative()).degree(),B,flush=True)
 fac=good.factor()[1];obs=Counter();ubad=Counter();rows=[]
 for ft,j in fac:
  K0,Q,g=fm(p,ft);Z=Q.gen();ev=lambda z:at(z,g,p,v);x=1-g;S=ev(Sn)/ev(Ad);P=ev(Pn)/ev(Pd);pp,rq=map(ev,(p0,q1));q=lambda z:pp+rq*z
  span=lambda U:Q([ev(z) for z in U.c]);tt,ff=span(T0),span(F0);dg=tt.gcd(ff);obs[(tt.degree(),ff.degree(),dg.degree(),j)]+=ft.degree()
  if dg.degree()!=1:continue
  u=-dg[0]/dg[1];c=x-g*u;y=x-2*g*u;k=1+2*u-u*u;J=4*u**3-12*u*u+3*u+2;H=-2+u+4*u*u-u**3;ma=g*K0(2+2*v);EP=lambda z:z*z-g*S*z+g*g*P
  fl={'u':u,'k':k,'J':J,'H':H,'cA':c-ma,'yA':y-ma,'cM':EP(c),'yM':EP(y),'qc':q(c),'qy':q(y)}
  bd=[nm for nm,z in fl.items() if z.is_zero()]
  if bd:ubad[tuple(bd)]+=ft.degree()
  else:rows.append((ft,j))
 print('arithmetic full remainder g true-u profiles',p,v,obs,'veto',ubad,'regular',sum(ft.degree() for ft,j in rows),flush=True)
 return guards,good
if __name__=='__main__':
 for p,v in [(20353,2922),(28921,6095)]:classify(p,v)
