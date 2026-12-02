"""Exact affine-contact determinant in each fixed cubic algebra."""
import sys
from itertools import permutations
from math import prod
import importlib.util
from pathlib import Path

sys.dont_write_bytecode = True
source = (Path(__file__).resolve().parents[1]
          / "erk12-nineteen-quiet-complementary-one-late-rough" / "replay.py")
spec=importlib.util.spec_from_file_location('one',source)
M=importlib.util.module_from_spec(spec); spec.loader.exec_module(M)
R=M.R
def gates(prime,xs):
 R.SPLITS[prime]=xs
 xs,card,f,u1=R.fixed(prime)
 w={z:R.unit(R.ev(R.J(card[z]),1),prime) for z in xs}
 jq={z:R.J(R.divlin(R.F,z)) for z in xs}
 def K(p,r,z): return R.ev(jq[z],r)/f[r]-R.ev(jq[z],p)/f[p]
 def C(p,r,z): return u1(p,z)*K(p,r,z)/R.Q(R.unit(z*(z-p),prime))
 def one(p,a,b,c,d):
  zs=(a,b,c,d); y={z:1-z for z in zs}
  gamma=R.Q(2*y[d],3)
  r={z:w[z]*y[z] for z in zs}; t={z:r[z]*(y[z]-gamma) for z in zs}
  rr={z:w[z]*y[z]**2/2 for z in zs}
  qq={z:w[z]*y[z]**2*(y[z]-y[d])/3 for z in zs}
  delta=R.unit(r[c]*t[d]-r[d]*t[c],prime)
  def solve(x,z): return (x*t[d]-z*r[d])/delta,(z*r[c]-x*t[c])/delta
  ca=R.interp(zs,[C(p,a,z) for z in zs],prime)
  leader=R.unit(R.Q(b-p,R.unit(a-p,prime))*ca[3],prime)
  cb=R.interp((b,c,d),[C(p,b,z)-leader*z**3 for z in (b,c,d)],prime)+[leader]
  HC=[1]
  for z in (b,c,d): HC=R.mul_lin(HC,z)
  A=M.Alg(prime,ca); u=A.elem([0,1,0]); zero=A.coerce(0); one=A.coerce(1)
  def ev(poly,x):
   T=zero
   for k in reversed(poly):T=T*x+k
   return T
  def divlin(poly,x):
   c=[zero]*(len(poly)-1); c[-1]=A.coerce(poly[-1])
   for i in range(len(c)-2,-1,-1): c[i]=A.coerce(poly[i+1])+x*c[i+1]
   return c
  n=[x/ca[-1] for x in divlin(ca,u)]
  def rem(poly):
   cs=[A.coerce(k) for k in poly]
   for j in range(len(cs)-1,1,-1):
    for i in range(2): cs[j-2+i]=cs[j-2+i]-n[i]*cs[j]
   return cs[:2]
  def det(x,z): return x[0]*z[1]-x[1]*z[0]
  R0,RX,RH=rem(cb),rem([0]+cb),rem(HC)
  DD=det(R0,RH)
  rho=det(RX,RH)/DD; beta=-det(R0,RX)/DD
  Tbr=beta*ev(HC,rho)/ev(n,rho)
  sigma={z:ev(n,A.coerce(z))/(R.unit(R.ev(R.derivative(R.divlin(R.D,p)),z)*u1(p,z),prime)*(z-rho)) for z in zs}
  G={d:-rr[d], c:w[c]*y[c]**2*(R.Q(y[c],y[d])-R.Q(3,2))}
  Wdc=w[c]*y[c]**2*(y[c]-y[d])/R.unit(w[d]*y[d]**2,prime)
  Dcd=lambda x:(x-c)*(x-d)
  Eps=(G[d]/sigma[d]-G[c]/sigma[c])/(c-d)
  Jcs,Jds=solve(Eps,zero)
  def L(tau,x):
   return G[c]*(c-tau)*(x-d)/sigma[c]/(c-d)+G[d]*(d-tau)*(x-c)/sigma[d]/(d-c)
  def row(j):
   Uj=sigma[c]*c**j*Jcs+sigma[d]*d**j*Jds
   Ucj=(sigma[d]/sigma[c])*d**j*Wdc/(c-d)
   def QV(tau,x): return (Uj+Ucj)*Dcd(x)+(c-tau)*Ucj*(x-d)
   def Vb(tau):
    Cb,Db=solve((b-tau)*rr[b]+sigma[b]*L(tau,A.coerce(b)), (b-tau)*qq[b])
    return (sigma[c]*c**j*Cb+sigma[d]*d**j*Db)/sigma[b]
   assert (QV(A.coerce(b),A.coerce(b))-Vb(A.coerce(b))).c==(0,0,0)
   lam=(Vb(zero)-QV(zero,A.coerce(b)))/(b*Dcd(b))
   def E(tau):
    Jbr=-f[b]*(rho-tau)*Tbr
    Jcr,Jdr=solve(L(tau,rho)-r[b]*Jbr,-t[b]*Jbr)
    return QV(tau,rho)+lam*Dcd(rho)*(rho-tau)-sum(sigma[z]*z**j*J for z,J in zip((b,c,d),(Jbr,Jcr,Jdr)))
   return E(zero), E(one)-E(zero), lambda tau,x: QV(tau,x)+lam*Dcd(x)*(x-tau)
  a0,a1,V0=row(0); _,_,V1=row(1)
  Tb_a=((a-rho)*ev(cb,A.coerce(a))+beta*ev(HC,A.coerce(a)))/ev(n,A.coerce(a))
  Wba=f[b]*(-sigma[a]*Tb_a+K(p,b,a)/R.unit(R.ev(R.derivative(R.F),a),prime))
  def Ea(tau):
   Wca,Wda=solve((a-tau)*(rr[a]-r[b]*Wba)+sigma[a]*L(tau,A.coerce(a)),(a-tau)*(qq[a]-t[b]*Wba))
   return V1(tau,A.coerce(a))-rho*V0(tau,A.coerce(a))-sum(sigma[z]*(z-rho)*W for z,W in zip((b,c,d),((a-tau)*Wba,Wca,Wda)))/sigma[a]
  b0,b1=Ea(zero),Ea(one)-Ea(zero)
  gate=a0*b1-a1*b0
  nn=gate.norm()
  if not nn: raise ArithmeticError('final')
  return DD.norm(),nn
 rows = [one(*orientation) for orientation in permutations(xs)]
 assert len(rows) == 120
 answer = [prod(row[j] for row in rows) % prime for j in range(2)]
 assert answer == [629,253]
 print("120 exact remainder / affine-contact unit products 629/253 mod 1013")


if __name__ == "__main__":
 gates(1013, (347,468,507,546,667))
