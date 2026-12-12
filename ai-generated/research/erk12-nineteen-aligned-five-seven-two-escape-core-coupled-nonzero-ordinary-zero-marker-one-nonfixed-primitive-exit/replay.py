#!/usr/bin/env python3
# Exact characteristic-zero polynomial formation and residue gcds.
from sympy import symbols, cancel, expand, Rational
x,y,e,j,z,d0,d1,d2,A=symbols('x y e j z d0 d1 d2 A')
q=x*x-e*x+j; q2=4-2*e+j;u=7*e-3*j-16
f=x*x*(2-x); wh=x*x*(x-1)*(3*x-7)/3; wv=(14-3*x*x-3*x)/12
r=f+2*x*(x-1)*(x-2-u)/u
wscale=6*q2*x/u
assert cancel(u*(f*f-f*r-wscale*wh)-2*x**3*(x-1)*q)==0
A0=(-10*e+9*j/2+20)*x*x+(25*e-21*j/2-52)*x-j
assert cancel((u*(2*f-r)-6*q2*x*wv)/x-A0)==0
D=d0+d1*x+d2*x*x; J=A*(x-z)
v=f+x*(x-1)*q*J/D
W0=wh+wv*(v-f)
E=2*x*D*D+J*D*A0+u*(x-1)*q*J*J
assert cancel(u*D*D*(v*v-v*r-wscale*W0)-x*x*(x-1)*q*E)==0
nu=2*x*x+(2-3*e)*x+3*j; den=x*(x-2)
kn=(6*e-3*j-8)*x*x+(-22*e+9*j+40)*x+2*j
gamma=20-8*e+3*j
assert expand(kn-Rational(2,3)*nu-(6*e-3*j-8-Rational(4,3))*den-gamma*x)==0
assert cancel((nu*den.subs(x,y)-nu.subs(x,y)*den)/(y-x)-((6-3*e)*x*y+3*j*(x+y-2)))==0
T=(x-2)*(x-z); alpha,beta=symbols('alpha beta'); L=alpha*x+beta
assert cancel((L*T.subs(x,y)-L.subs(x,y)*T)/(y-x)-(alpha*x*y+beta*(x+y-2-z)-2*z*alpha))==0
print('Harmonic square identity and both original-row secant projections: exact.',flush=True)
from sympy import QQ, GF, Poly, CRootOf, symbols
from sympy.polys.rings import ring
from functools import reduce
def model(K,a,which):
 J,r=ring('j',K); XR,x=ring('x',K)
 t=K.quo(a,K(2)); D5=132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
 assert D5.evaluate(x,a)==K.zero and a!=K.zero
 out=(x*D5).exquo(x-a)
 N=sum((c*t**i[0]*x**i[0]for i,c in out.items()),XR.zero)
 N0=N.evaluate(x,K.one);assert N0!=K.zero;N=N/N0
 f=x*x*(2-x)
 H=(N-f*(2-x)**(which-2)).exquo(x*(x-1))
 A,B,C,H0=(H[(i,)] for i in [3,2,1,0]);assert A!=K.zero and H0!=K.zero
 assert H.evaluate(x,K(2))!=K.zero
 if which==2:
  z0=-H0/A;L=r*(z0-2*r);Zn=z0*(z0-2*r)
  En=r*(2*z0+(C+2*B)/A*r-r*r)
  Jn=r*L; An=A*L;dn=-A*(En+Zn)-B*L
  D=[L-dn,dn,J.zero]
 else:
  B2=H.evaluate(x,K(2)); B2p=H.diff(x).evaluate(x,K(2))
  k=-B2/H0; C2=B2p/B2
  v=((2-r)**2-k*r*(2-r))/2+k*r*(C2*(2-r)-1)
  w=2*r*(2-r)**2
  L=v*w; Zn=r*L
  Jn=2*(2-r)**2*w; En=(4*L+Jn-2*k*r*(2-r)*w)/2
  An=-H0*v*v;dn=A*L-An
  D=[2*(L-dn),3*dn-L,-dn]
  # If harmonic degree drops to two, its two nonold roots give e,j exactly.
  H2=H-A*x*(2-x)**2
  if H2.degree()==2:
   J0=H2[(2,)]; eh=-H2[(1,)]/J0; jh=H2[(0,)]/J0
   q2=K(4)-2*eh+jh
   assert q2!=K.zero
   U0=7*eh-3*jh-16
   Ga=20-8*eh+3*jh
   ell=Ga*J0/(4*A)-4       # pi - 2*s = ell
   sp=(-6*jh-(3*eh-6)*ell)/(2*(3*eh-6)-3*jh)
   pp=2*sp+ell
   DD=(2-x)*(1+A*(x-1))
   A0=(-10*eh+9*jh/2+20)*x*x+(25*eh-21*jh/2-52)*x-jh
   EE=2*x*DD*DD+J0*DD*A0+U0*(x-1)*(x*x-eh*x+jh)*J0**2
   assert EE.rem(x*x-sp*x+pp)!=XR.zero
  else:assert H2.degree()<2
 Q2=4*L-2*En+Jn; Un=7*En-3*Jn-16*L; gn=20*L-8*En+3*Jn
 a0=3*En-6*L;b0=-3*Jn;c0=-6*Jn
 Al=2*D[1]*L**2-gn*An*L/2+2*D[2]*(2*L+Zn)*L
 Be=2*D[0]*L**2+gn*An*Zn/2-4*D[2]*Zn*L
 c1=Be*(2*L+Zn)+2*Zn*Al
 det=a0*Be-b0*Al
 PP=c0*Be*L-b0*c1; SS=a0*c1-c0*Al*L
 return J,r,L,En,Jn,Zn,An,D,Un,gn,Q2,det,PP,SS,dn

def raw(K,a,which):
 J,r,L,e,j,Z,A,D,U,g,guardq,det,P,S,delta=model(K,a,which)
 assert L!=0 and det!=0 and P!=0 and S!=0
 L2=L*L
 def add(X,Y):
  return [(X[i] if i<len(X) else J.zero)+(Y[i] if i<len(Y) else J.zero) for i in range(max(len(X),len(Y)))]
 def scl(X,t):return [x*t for x in X]
 def mul(X,Y):
  out=[J.zero]*(len(X)+len(Y)-1)
  for i,c in enumerate(X):
   for k,u in enumerate(Y):out[i+k]+=c*u
  return out
 H=[-A*Z,A*L]
 Q=[j,-e,L]
 G0=[-j,25*e-21*j/2-52*L,-10*e+9*j/2+20*L]
 E=add(add(scl([J.zero]+mul(D,D),2*L**4),scl(mul(mul(H,D),G0),L2)),scl(mul(mul([-J.one,J.one],Q),mul(H,H)),U))
 assert len(E)<=6
 # The exact forbidden factors in this calculation.
 guard=L*j*guardq*U*A*(e*e-4*j)
 def deflate(P,G):
  assert P!=0 and G!=0
  while True:
   h=P.gcd(G)
   if h.degree()==0:return P
   P=P.exquo(h)
 sg=[deflate(g,guard)for g in (det,P,S)]
 den=L*det
 gg=den.gcd(S).gcd(P)
 den=den.exquo(gg);P=P.exquo(gg);S=S.exquo(gg)
 uv=[(J.one,J.zero),(J.zero,J.one)]
 for i in range(2,6):
  u,v=uv[-1];uv.append((-P*v,den*u+S*v))
 assert len(E)==6
 cc=[]
 for k in range(2):
  z=(E[0] if k==0 else E[1])*den**4
  for i in range(2,6):z+=E[i]*uv[i][k]*den**(5-i)
  cc.append(deflate(z,guard*den))
 return sg,cc

def polout(P):
 return [P[(i,)] if (i,) in P else P.ring.domain.zero for i in range(P.degree()+1)]
def replay():
 x=symbols('x'); quartic=Poly(66*x**4-132*x**3+84*x**2-18*x+1,x)
 assert quartic.is_irreducible and quartic.gcd(quartic.diff()).degree()==0
 K=QQ.algebraic_field(CRootOf(quartic.as_expr(),0))
 from flint import fmpz_mod_poly_ctx
 p=1609; G=GF(p); C=fmpz_mod_poly_ctx(p)
 assert 132%p!=0
 D5=C([-1,20,-120,300,-330,132])
 assert sorted((int(r),m) for r,m in D5.roots())==[(256,1),(464,1),(805,1),(1146,1),(1354,1)]
 def red(v):
  assert G(v.denominator)!=G.zero
  return G(v.numerator)/G(v.denominator)
 def phi(a,c):
  v=G.zero
  for d in c.to_list():v=v*a+red(d)
  return v
 R,j=ring('j',G)
 for m in (2,3):
  for K0,a0,places,sgdeg in [(QQ,QQ(1,2),[805],[3,0,3]),(K,K.unit,[256,464,1146,1354],[3,1,3])]:
   sg,rr=raw(K0,a0,m)
   assert [q.degree()for q in sg]==sgdeg
   assert [q.degree()for q in rr]==[15,16]
   for aa in places:
    a=G(aa)
    def at(P):
     return sum(((red(c)if K0==QQ else phi(a,c))*j**i for i,c in enumerate(polout(P))),R.zero)
    S=[at(P)for P in sg];V=[at(P)for P in rr]
    assert [P.degree()for P in S]==sgdeg and [P.degree()for P in V]==[15,16]
    assert reduce(lambda a,b:a.gcd(b),S).degree()==0 and V[0].gcd(V[1]).degree()==0
  print(f'Multiplicity {m-1} at a with one nonfixed root: five checked places, singular and degree-(15,16) regular gates passed.',flush=True)
replay()
