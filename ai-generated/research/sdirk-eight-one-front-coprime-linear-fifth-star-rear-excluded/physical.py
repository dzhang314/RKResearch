from geometry import *
from flint import fmpz_mod_poly_ctx
from collections import Counter
def evM(f,t,g):
 m=f.to_dict();p=f.context().modulus();T=[t**j for j in range(f.degrees()[0]+1)]
 if hasattr(g,'degree'):
  B=g.context()
  return B([sum((int(m.get((i,j),0))*q for i,q in enumerate(T)),t*0) for j in range(1+f.degrees()[1])])
 return sum((int(a)*T[i]*g**j for (i,j),a in m.items()),0*t)
def physical(fr,v,p,Q,g,s,y,n,d,q0,q1,ds):
 K=Q.base_field();a=K(2+2*v);b=K(2-2*v);ha=(a-1)/2;hb=(b-1)/2;one=K(1);zero=K(0);Z=Q.gen()
 hh=ds[-1];hc=[sum(int(w.p)*pow(int(w.q),-1,p)*pow(v,i,p) for (j1,j2,j3,j4,i),w in expr(h).to_dict().items()) for h in hh];hs=polval(list(map(K,hc)),s);delta=hs*(s-a)
 L=Q([1,-20,90,-140,70]);W=Q([sum(L[j]/(j-i) for j in range(i+1,5)) for i in range(4)])
 pole=-q0/q1;lp=L(pole);eta=-W(pole)/lp;nu=(W(pole)*L.derivative()(pole)-W.derivative()(pole)*lp)/(lp*lp)
 mm=[nu,eta+pole*nu]
 for j in range(8):mm.append(1/K(j+1)+2*pole*mm[-1]-pole**2*mm[-2])
 x=1-g;t=1-2*g;D6=(Z-g*a)*(Z-g*s)*(Z-g*y)*(Z-x)*((Z-t)**2-n/d);cs=D6.coeffs()
 m0,m1,m2,m3=[sum((c*mm[j+i] for i,c in enumerate(cs)),zero) for j in range(4)]
 U=(m1*m3-m2*m2)+(m1*m2-m0*m3)*g*Z+(m0*m2-m1*m1)*g*g*Z**2
 p0=s-1-2*hs;p1=s*s/2-s-2*hs;xa=(b*p0-p1)/(b-a);xb=p0-xa;tv=s**3-s**4/4+2*hs+xa*a**3+xb*b**3;av=hs+xa*ha+xb*hb
 qt=(a**3-a**4/4+2*ha)/ha;qa=one
 MT=delta*qt+(tv-qt*hs)*(Z-a);MA=delta*qa+(av-qa*hs)*(Z-a)
 # Qphysical from raw Q is divided by (s-a). Read the same physical profile L/t in normalized variable.
 # q_phys(gZ)=g*(q0raw+q1raw*Z)/(s-a); its active amplitude numerator must be normalized consistently.
 qn=q0+q1*g*Z; C=ha*qn(a)*L(g*Z)/L(g*a)
 M0=delta*(qn*(Z-1)-2*C);M1=delta*(qn*(Z*Z/2-Z)-2*C);M2=delta*(qn*(Z**3/3-Z*Z)-4*C/3);M3=delta*qn*(Z**4/4-Z**3)+(MT-2*delta)*C
 F3=(Z-a)*(Z-b)*(Z-s);HH=Q(hc)-hc[-1]*F3
 A=(MA-delta)*C-sum((x*y for x,y in zip(HH.coeffs(),[M0,M1,M2])),Q([]));V=sum((x*y for x,y in zip(F3.coeffs(),[M0,M1,M2,M3])),Q([]))
 G=F3(y)*qn(y)*A+(HH(y)*qn(y)-C(y))*V;H=(Z-a)*(Z-s)*(Z-y);r,rem=divmod(G,H)
 return U,G,r,rem,D6
