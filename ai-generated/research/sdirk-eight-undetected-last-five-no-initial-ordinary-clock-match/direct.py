"""Refit the full seven-degree silent-fourth equation from actual fourth/fifth/sixth taps and test the two individual signed projections independently."""
from families import *
from uncal import head
def independent(F,Y,p,v,fr,re,g,pe,k,S,lead,rho,y,ns,hs,DO,DT):
 X=Y.gen();z=pe[0];o=F(0);one=F(1);zero=Y.zero();a,b=ns[0][0],ns[1][0];ha,hb=hs[0][0],hs[1][0];m=o if fr=='star' else F(1+6*v)/2;L4,ell,la,lt=head(F,Y,fr,v,g,[a,b],[ha,hb],o,o);M=lambda e,h:L.ord3(e,h)
 def herr(t,h):
  m0,m1,m2=M(t,h);return m2-(a+b)*m1+a*b*m0
 delta=herr(o,one)-herr(o,o);H=lambda t:-herr(t,o)/delta;points=[]
 for j in range(42):
  s=F(j);E2=(s-a)*(s-b)
  if E2.is_zero():continue
  h=H(s);D=(L4(s)-ell(s)*h)/E2
  if D.is_zero():continue
  A,T=L.literal(F,X,[a,b],[ha,hb],s,h);alA=(A-la(s)*h)/(D*E2);alT=(T-lt(s)*h)/(D*E2);early=[a,b,s];am=[ha,hb,h];ts=[F(i) for i in range(9,24) if F(i) not in early][:3];N=lambda t:(t-a)*(t-b)*(t-s)
  def read(t,q):
   v5=H(t)+q*N(t);aa,tt=L.literal(F,X,early,am,t,v5);return [D*(w-l(t)*v5-bc*(L4(t)-ell(t)*v5))/N(t) for w,l,bc in ((aa,la,alA),(tt,lt,alT))]
  def cross(q):
   u,v,w=[read(t,q) for t in ts];a0=L.ips(X,ts[:2],[u[0],v[0]]);b0=L.ips(X,ts[:2],[u[1],v[1]]);assert a0(ts[2])==w[0] and b0(ts[2])==w[1];return a0[0]*b0[1]-a0[1]*b0[0]
  sig=L.ips(X,[o,one,-one],[cross(q) for q in (o,one,-one)]);t=ts[0];don=early+[t];mom=M(z,o)+[z**4/4-z**3+alT*L4(z)];cur=[]
  for n in don:
   l=L.prod(Y.one(),[(X-j)/(n-j) for j in don if j!=n]);cur.append(sum((c*mm for c,mm in zip(l.coeffs(),mom)),o))
  def calc(q):return D*(sum((e*h for e,h in zip(cur,am+[H(t)+q*N(t)])),o)-alA*L4(z))
  f=calc(o);q=calc(one)-f;points.append((s,(sig[0]*q*q-sig[1]*f*q+sig[2]*f*f)/D))
  if len(points)==10:break
 assert len(points)==10;new=L.ips(X,[a for a,b in points[:8]],[b for a,b in points[:8]]);assert new==S*lead and all(new(a)==b for a,b in points[8:])
 # Barycentric cofactors, with no h_i or silent/ordinary gap used as a denominator.
 R=lambda a:a%S;coeff=[]
 for j in range(4):
  other=[i for i in range(4) if i!=j];w=Y.one()
  for i in other:w=R(w*hs[i])
  for a0,b0 in itertools.combinations(other,2):w=R(w*(ns[b0]-ns[a0]))
  coeff.append((-1)**(j+3)*w)
 def fit(P,t):
  h=zero
  for e in reversed(P.coeffs()):h=R(t*h+e)
  return h
 cp=[g*i for i in pe];cards=[L.prod(Y.one(),[(X-c)/(d-c) for c in cp if c!=d]) for d in cp];weights=[sum((e/(i+1) for i,e in enumerate(f.coeffs())),o) for f in cards];assert all(sum((b*e**k for b,e in zip(weights,cp)),o)==one/(k+1) for k in range(8));wd=[R(sum((q*fit(P,g*t) for q,t in zip(coeff,ns)),zero)) for P in cards];wt=R(weights[4]*wd[3]-k*weights[3]*wd[4]);os=L.prod(Y.one(),[X-e for e in pe]);wo=R(sum((q*fit(os,t) for q,t in zip(coeff,ns)),zero));assert wt==DT and wo==DO and wt.gcd(S)==wo.gcd(S)==1
 # Verify the independently simplified quadratic-in-y equations, using the true y!=s only over the original field, not as a modular division.
 sy=X;yy=y;ss=ns[2];Hpoly=H(X);E2=(X-a)*(X-b)
 for P,scale,target in ((os,one,DO),(cards[3](g*X)*weights[4]-k*cards[4](g*X)*weights[3],one,DT)):
  line=L.ips(X,[a,b],[P(a)/ha,P(b)/hb]);J,rem=divmod(P-Hpoly*line,E2);assert rem.is_zero();sy_num=R(fit(Hpoly,ss)*fit(J,yy)-fit(Hpoly,yy)*fit(J,ss));xtra=R((yy-ss)*rho*(fit(Hpoly,ss)*fit(line,yy)+fit(J,ss)*fit(E2,yy)));# both vanish precisely on a genuine signed incidence, modulo explicit head factors.
  # A cofactor expansion gives the full, un-divided relation target = (-/+) product of early factors times (sy_num-xtra).
  diff=R(sy_num-xtra);assert diff.gcd(S)==1
def order(F,Y,fr,re,p,v,which,at,g,pe,k):
 a=F(2+2*v if which==2 else (2-2*v if fr=='star' else 3+4*v));assert pe[at-6]==a
 t=1-g;gap=t-g*pe[3];assert 1+2*gap/g-(gap/g)**2==k
 if at<=7:
  from importlib.util import spec_from_file_location,module_from_spec
  # Direct reduced cardinal/Legendre check below already reconstructs all five ordinary weights; check the actual missing masked node too.
  lost=pe[1] if at==6 else pe[0];known=[a,pe[2],pe[3],pe[4]];N=L.prod(Y.one(),[Y.gen()-e for e in known]);v0,v1=[sum((q/(g**(i+j)*(i+j+1)) for i,q in enumerate(N.coeffs())),F(0)) for j in (0,1)];assert not v0.is_zero() and v1==lost*v0
 else:
  # Three literal known ordinal sites; their raw rank-two recurrence reconstructs both remaining ordinary sites.
  N=L.prod(Y.one(),[Y.gen()-e for e in pe[2:]]);M=[sum((q/(g**(i+j)*(i+j+1)) for i,q in enumerate(N.coeffs())),F(0)) for j in range(5)];assert all(M[j+2]-(pe[0]+pe[1])*M[j+1]+pe[0]*pe[1]*M[j]==0 for j in range(3))
if __name__=='__main__':
 for p,vs in CPL:
  for v,fr,re,which,at in itertools.product(vs,('star','arithmetic'),('star','arithmetic'),(2,3),range(6,11)):run(fr,re,p,v,which,at,control=independent,ordering=order)
