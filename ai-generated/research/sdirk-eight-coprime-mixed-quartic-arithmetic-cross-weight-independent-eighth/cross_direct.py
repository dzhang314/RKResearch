"""Independent physical fourth/fifth rows plus four-peg Newton calibrations on a complete terminal interpolation grid."""
from cross_receipts import *
from chronology import fqres
def direct(ix,p):
 (F,G,J),_,_=solve(ix);rd,ii,n,A,B,s,Y,C,L,S,T0,*_=regular(ix);f,V,_=clock0()[ix];f0=M([int(a) for a in f.coeffs()],p)
 for ff,_ in f0.factor()[1]:
  E=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,ff.coeffs()))));P=fq_default_poly_ctx(E);x=P.gen();a=E.gen() if ff.degree()>1 else E(-int(ff[0]));o=E.one();zero=E.zero()
  def array(z):
   dc={}
   for (i,j,k,v,w),h in z.to_dict().items():assert not(v or w);dc[i,k]=dc.get((i,k),zero)+a**j*(int(h.p)*pow(int(h.q),-1,p)%p)
   return [P([dc.get((i,k),zero) for k in range(z.degrees()[2]+1)]) for i in range(z.degrees()[0]+1)]
  aa,bb,Y0=(array(z)[0][0] for z in (A,B,Y));v=aa-2;assert (v*v-2).is_zero();m=(1+3*v)/2;ha=(aa-1)/2;hb=(bb-1-m)/2;H=(aa*bb-(aa+bb+aa*bb)*x+(1+(aa+bb)/2)*x**2-x**3/3)/(-E(4)/3+2*(aa+bb)-2*aa*bb);pegs=[aa,bb,a,Y0];h4=H(a);phi=x**3-4*x*x-x+2
  st,tt,ff0,gg,jj=[array(z) for z in (S,T0,F,G,J)];count=0
  for ti in range(1,500):
   t=E(ti);U=t+1;ell=x**4-2*U*x**3+E(9)/7*U**2*x*x-E(2)/7*U**3*x+U**4/70
   if any((t-k).is_zero() for k in pegs):continue
   h,T=P([q(t) for q in st]),P([q(t) for q in tt]);vals=[h(k) for k in pegs]
   if any(c.is_zero() for c in vals) or any(T(k).is_zero() for k in pegs):continue
   # All literal taps through a stage depend affinely on its true amplitude.
   def row(z,hh,ns,hs):
    ms=(z-1-2*hh,z*z/2-z-2*hh,z**3/3-z*z-E(4)/3*hh);qv=[]
    for i,nd in enumerate(ns):
     f=P.one();d=o
     for j,k in enumerate(ns):
      if i!=j:f*=x-k;d*=nd-k
     qv.append(sum((f[k]*ms[k] for k in range(len(ns))),zero)/d)
    lin=lambda c,d:((bb-z)*c/ha+(z-aa)*d/hb)/(bb-aa);l2=aa**3+aa-1-aa**4/4;l3=bb**3+bb-1-m+m*aa**3-bb**4/4
    return (hh+sum((u*c for u,c in zip(qv,hs)),zero)-lin(ha,hb+m*ha)*hh,z**3-z**4/4+2*hh+sum((u*c**3 for u,c in zip(qv,ns)),zero)-lin(l2,l3)*hh,ell(z)-lin(ell(aa),ell(bb))*hh)
   r0,r1,r2=row(a,h4,pegs[:2],[ha,hb]);w0,w1,w2=row(Y0,h(Y0)/T(Y0),pegs[:3],[ha,hb,h4]);assert r2*w0==r0*w2 and r2*w1==r1*w2
   ip=P.zero();pad=P.one();scale=o
   for j,k in enumerate(pegs):
    scale*=h(k)*pad(k);ip+=pad*((-T(k)**2*ell(k)/h(k)-ip(k))/pad(k));pad*=x-k
   q,rm=divmod(T*T*ell+h*ip,pad);assert rm.is_zero();q*=scale
   gap,rm=divmod(q(t-x)-q(t),x);assert rm.is_zero();r=2*h(t-x)*T(t)-(1+2*x-x*x)*h(t)*T(t-x)
   assert ff0[0](t)==q(t) and gg[0](t)==fqres(E,phi,gap) and jj[0](t)==fqres(E,phi,r)
   count+=1
   if count>=195:break
  assert count>=195;print('full-grade true literal and Newton terminal grid',ix,p,ff.degree(),count,flush=True)
if __name__=='__main__':
 for i in (0,1):direct(i,12289)
