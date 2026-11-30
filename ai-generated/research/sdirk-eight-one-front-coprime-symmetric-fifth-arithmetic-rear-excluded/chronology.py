from fibers import *
def six(p,v,regular,raw):
 guards,gg=classify(p,v);om=red(regular,p,v);assert om.degree()==335 and om/om.leading_coefficient()==gg;rc=red(raw,p,v);_,_,tgt=projection(p,v);assert rc.degree()==812 and rc/rc.leading_coefficient()==tgt/tgt.leading_coefficient();T,F,hs,pars=get();Ad,Sn,Pd,Pn,Pu=pars;nrow=0;obs=Counter();rr=[];ns=[]
 for ft,e in gg.factor()[1]:
  k,Q,g=fm(p,ft);Z=Q.gen();one=k(1);zero=k(0);ev=lambda y:at(y,g,p,v);TT,FF=Q([ev(z) for z in T.c]),Q([ev(z) for z in F.c]);Gd=TT.gcd(FF);assert (TT.degree(),FF.degree(),Gd.degree())==(5,9,1);u=-Gd[0]/Gd[1];Uo=Z-u;val=TT[5]*FF[9]*fres(TT//Uo,FF//Uo);assert not val.is_zero();x=1-g;t9=x-g*u;t8=x-2*g*u;A=k(2+2*v);S=ev(Sn)/ev(Ad);P=ev(Pn)/ev(Pd);q0,q1,delta,t0,t1,a0,a1=map(ev,hs)
  L=Q([1,-20,90,-140,70]);W=Q([sum(L[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);pole=-g*q0/q1;lp=L(pole);eta=-W(pole)/lp;nu=(W(pole)*L.derivative()(pole)-W.derivative()(pole)*lp)/(lp*lp)
  mm=[nu,eta+pole*nu]
  for j in range(8):mm.append(1/k(j+1)+2*pole*mm[-1]-pole**2*mm[-2])
  D6=(Z-g*A)*(Z-x)*(Z**2-g*S*Z+g*g*P)*(Z-t8)*(Z-t9);cs=D6.coeffs();m0,m1,m2,m3=[sum((c*mm[j+i] for i,c in enumerate(cs)),zero) for j in range(4)]
  U=(m1*m3-m2*m2)+(m1*m2-m0*m3)*g*Z+(m0*m2-m1*m1)*g*g*Z**2
  C=delta*L(g*Z);qq=q0+q1*Z;tt=t0+t1*Z;aa=a0+a1*Z
  M0=delta*(qq*(Z-1)-2*C);M1=delta*(qq*(Z**2/2-Z)-2*C);M2=delta*(qq*(Z**3/3-Z**2)-4*C/3);M3=delta*qq*(Z**4/4-Z**3)+(tt-2*delta)*C
  G=(aa-delta)*C-(6*M0-18*M1+9*M2-M3)/8;S0=(Z-A)*(Z**2-S*Z+P);R,rem=divmod(G,S0);assert rem.is_zero()
  a=k(2+2*v);pa=g*a;EP=lambda z:z*z-g*S*z+g*g*P;qp=lambda z:g*q0+q1*z
  for z in [ev(u0) for u0 in guards.values()]+[u,1+2*u-u*u,4*u**3-12*u*u+3*u+2,-2+u+4*u*u-u**3,t9-pa,t8-pa,EP(t9),EP(t8),qp(t9),qp(t8)]:val*=z
  assert not val.is_zero();rr.append((ft,int(val.norm())))
  z0=G.gcd(U);zval=U[2]*fres(U,G);assert not zval.is_zero() and e==1 and (U.degree(),G.degree(),z0.degree(),R.gcd(U).degree())==(2,5,0,0);ns.append((ft,int(zval.norm())));obs[(U.degree(),G.degree(),z0.degree(),R.gcd(U).degree())]+=ft.degree();nrow+=ft.degree()
 print('unreduced true sixth arithmetic and true pair',p,v,nrow,obs,flush=True)
 assert nrow==335;return gg,rr,ns
