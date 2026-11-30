"""Independent literal stage taps and nodal cofactor, reconstructed on every finite fourth fiber."""
def direct(E,C,g,s,vt,vu,name,T,m,k,a0,b0):
 X=C.gen();u=E(vu);A=E(2+2*vt);B=E(2-2*vt if name=='star' else 3+4*vt);q0=E(0) if name=='star' else E(1+6*vt)/2
 ha=(A-1)/2;hb=(B-1-q0)/2;tt=1-g;cc=tt-g*u
 ell5=lambda z:z**5-E(5)/2*z**4+E(20)/9*z**3-E(5)/6*z*z+E(5)/42*z-E(1)/252
 ell4=lambda z:z**4-2*z**3+E(9)/7*z*z-E(2)/7*z+E(1)/70
 H=(A*B-(A+B+A*B)*X+(1+(A+B)/2)*X**2-X**3/3)/(-E(4)/3+2*(A+B)-2*A*B);assert H(A)==ha and H(B)==hb
 # Genuine signed cofactor, independently fitted in Newton rather than Vandermonde form.
 ip=C.zero();pad=C.one()
 for e in (g*A,g*B,cc,tt):
  assert not ell5(e).is_zero() and not T(e).is_zero() and not pad(e).is_zero()
  ip+=pad*((-T(e)**2*ell4(e)/ell5(e)-ip(e))/pad(e));pad*=X-e
 K,rr=divmod(T**2*ell4(X)+ell5(X)*ip,pad);assert rr.is_zero() and K.degree()==4
 kg=K(g*X);assert kg/kg.leading_coefficient()==k/k.leading_coefficient()
 # A coincident fourth is not a tableau, and needs no Vandermonde division.
 if (s-A).is_zero() or (s-B).is_zero():return
 def taps(ns,ms):
  ts=[]
  for i,v in enumerate(ns):
   num=C.one();den=E.one()
   for j,w in enumerate(ns):
    if i!=j:num*=X-w;den*=v-w
   ts.append(sum((num[j]*ms[j] for j in range(len(ns))),0*ms[0])/den)
  for i,val in enumerate(ms):assert sum((z*v**i for z,v in zip(ts,ns)),0*ms[0])==val
  return ts
 lin=lambda x,va,vb:((B-x)*(va/ha)+(x-A)*(vb/hb))/(B-A)
 tA=A**3+A-1-A**4/4;tB=B**3+B-1-q0+q0*A**3-B**4/4
 def row(x,h,den,ns,hv):
  ms=((x-1)*den-2*h,(x*x/2-x)*den-2*h,(x**3/3-x*x)*den-E(4)/3*h)
  z=taps(ns,ms[:len(ns)]);ra=h+sum((w*v for w,v in zip(z,hv)),0*h)-lin(x,ha,hb+q0*ha)*h
  rt=(x**3-x**4/4)*den+2*h+sum((w*v**3 for w,v in zip(z,ns)),0*h)-lin(x,tA,tB)*h
  rl=ell4(g*x)*den-lin(x,ell4(g*A),ell4(g*B))*h;return ra,rt,rl
 h4=H(s);ra,rt,rl=row(s,h4,E.one(),(A,B),(ha,hb))
 tt5=T(g*X);hh=m*ell5(g*X);va,vt0,vl=row(X,hh,tt5,(A,B,s),(ha,hb,h4))
 pad5=(s-A)*(s-B)*(X-A)*(X-B)*(X-s)
 assert rl*va-ra*vl==pad5*a0 and rl*vt0-rt*vl==pad5*b0
