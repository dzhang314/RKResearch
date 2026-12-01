from ingress import star
from sys import argv
def nod(lab,F,P,g,beta,H,early,Q):
 u=P.gen();x=1-g;fixed=early.roots();assert len(fixed)==2 and all(m==1 for f,m in fixed);s,t=[P([a]) for a,m in fixed];rows=[]
 for phase in ('star','arith'):
  if phase=='star':
   c=x-g*(1+u);d=x-g*(1-u);k=2-u*u;j=P(1);z=P(-1)
   # Compare H(d)/k to the line of H(x),H(c)/k without assuming H is nonzero.
   raw=(c-x)*H(d)-(c-d)*k*H(x)-(d-x)*H(c);pad=g*u*(1-u*u);degree=2
  else:
   c=x-g*u;d=x-2*g*u;k=1+2*u-u*u;j=2+3*u-12*u*u+4*u**3;z=-2+u+4*u*u-u**3
   # (c-x) H(d)Z + kJ(c-d)H(x) + J(d-x)H(c) = 0.
   raw=(c-x)*H(d)*z+k*j*(c-d)*H(x)+j*(d-x)*H(c);pad=-g*u**3;degree=5
  phi,rem=divmod(raw,pad);assert rem.is_zero() and phi.degree()==degree
  phi=phi.monic();one=P(1);zero=P(0);pc=lambda a:a if hasattr(a,'degree') and isinstance(a,type(u)) else P([a]);red=lambda a:pc(a)%phi
  def inv(q):
   q=red(q);d,b,c=q.xgcd(phi)
   assert d==1,('nonunit',lab,F.degree(),phase,q.gcd(phi).degree())
   return b%phi
  # Scalar arithmetic in F[u]/phi. Factorization of phi is unnecessary.
  x0=red(x);c=red(c);d=red(d);k=red(k);j=red(j);z=red(z)
  slope=red((H(x)*k-H(c))*inv(k*(x0-c)));inter=red(H(x)-slope*x0)
  def Leg(a):return red((((70*a-140)*a+90)*a-20)*a+1)
  def R(a):return red((a-beta)*Leg(a))
  sites=[s,t,x0,c,d]
  vals=[red((slope*a+inter)*R(a)*inv(H(a))) for a in (s,t)]+[R(x0),red(R(c)*inv(k)),red(-z*R(d)*inv(k*j))]
  # Each pair encodes a polynomial of degree <2 in the physical fourth/fifth clock Z.
  def mul(v,w):
   ab=red(v[1]*w[1])
   return [red(v[0]*w[0]-Q[0]*ab),red(v[0]*w[1]+v[1]*w[0]-Q[1]*ab)]
  def val(cs):
   a=[zero,zero]
   for f in list(cs)[::-1]:b,c0=a;a=[red(pc(f)-Q[0]*c0),red(b-Q[1]*c0)]
   return a
  V=[zero,zero]
  for i,at in enumerate(sites):
   basis=[one,zero];den=one
   for n,at2 in enumerate(sites):
    if n!=i:basis=mul(basis,[-at2,one]);den=red(den*(at-at2))
   q=red(vals[i]*inv(den))
   V=[red(c0+q*d0) for c0,d0 in zip(V,basis)]
  HV=mul(val(H.coeffs()),V);T=mul(mul([inter,slope],[-pc(beta),one]),val((1,-20,90,-140,70)))
  e,f=[red(v-w) for v,w in zip(HV,T)]
  gg=phi.gcd(e).gcd(f)
  assert phi.gcd(e)==1 and phi.gcd(f)==1 and gg==1
  rows.append([phase,phi.gcd(e).degree(),phi.gcd(f).degree(),gg.degree()])
 print(lab,F.degree(),rows,flush=True);return rows
if __name__=='__main__':
 for data in star():nod(*data)
