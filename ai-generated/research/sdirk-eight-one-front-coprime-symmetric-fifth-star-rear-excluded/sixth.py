from curve import *
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
def fm(p,ft):
 F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ft.coeffs()))));return F,fq_default_poly_ctx(F),(F.gen() if ft.degree()>1 else F(-int(ft[0])))
def fres(A,B):
 F=A.context().base_field();m=A.degree();n=B.degree()
 if m<0 or n<0:return F(0)
 if n==0:return B[0]**m
 if m<n:return (-1)**(m*n)*fres(B,A)
 r=A%B
 if r.is_zero():return F(0)
 return (-1)**(m*n)*B[n]**(m-r.degree())*fres(B,r)
def residual(p,v,good):
 f,gs,(Ad,Sn,Pd,Pn,Pu,hs,n,d)=geom();fac=good.factor()[1];num=0;obs=Counter();rows=[]
 for ft,e in fac:
  F,Q,g=fm(p,ft);Z=Q.gen();zero=F(0);one=F(1)
  A,B=[F(2+s*2*v) for s in (1,-1)]
  ev=lambda u:at(u,g,p,v)
  vguard=one
  for z in gs.values():vguard*=ev(z)
  assert not vguard.is_zero()
  S=ev(Sn)/ev(Ad);P=ev(Pn)/ev(Pd);omega=ev(n)/ev(d);q0,q1,delta,t0,t1,a0,a1=map(ev,hs);xx=1-g;t=1-2*g
  L=Q([1,-20,90,-140,70]);W=Q([sum(L[j]/(j-i) for j in range(i+1,5)) for i in range(4)]);pole=-g*q0/q1;lp=L(pole);eta=-W(pole)/lp;nu=(W(pole)*L.derivative()(pole)-W.derivative()(pole)*lp)/(lp*lp)
  mm=[nu,eta+pole*nu]
  for j in range(8):mm.append(1/F(j+1)+2*pole*mm[-1]-pole**2*mm[-2])
  D6=(Z-g*A)*(Z-xx)*(Z**2-g*S*Z+g*g*P)*((Z-t)**2-omega);cs=D6.coeffs()
  m0,m1,m2,m3=[sum((c*mm[j+i] for i,c in enumerate(cs)),zero) for j in range(4)]
  U=(m1*m3-m2*m2)+(m1*m2-m0*m3)*g*Z+(m0*m2-m1*m1)*g*g*Z**2
  C=delta*L(g*Z);qq=q0+q1*Z;T=t0+t1*Z;Ah=a0+a1*Z
  M0=delta*(qq*(Z-1)-2*C);M1=delta*(qq*(Z**2/2-Z)-2*C);M2=delta*(qq*(Z**3/3-Z**2)-4*C/3);M3=delta*qq*(Z**4/4-Z**3)+(T-2*delta)*C
  G=(Ah-delta)*C-(6*M0-18*M1+9*M2-M3)/8
  H=(Z-A)*(Z**2-S*Z+P);R,rem=divmod(G,H);assert rem.is_zero(),('rem',p,ft.degree(),str(rem)[:120])
  z0=G.gcd(U);obs[(U.degree(),G.degree(),z0.degree(),R.gcd(U).degree())]+=ft.degree()
  assert e==1 and U.degree()==2 and G.degree()==5 and R.degree()==2 and z0==1
  zval=U[2]*fres(U,G)*vguard;assert not zval.is_zero();rows.append((ft,int(zval.norm())));num+=ft.degree()
 print('symmetric fifth actual sixth and missing quadratic',p,v,'factors',len(fac),'physical residual',num,'ranks',sorted(obs.items()),flush=True)
 assert num==97;return rows
