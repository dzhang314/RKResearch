"""Rebuild the actual fourth/fifth/sixth from direct strict tap fits; retain both root choices via the literal four-site ordinary mask."""
from endpoint import *
from uncal import head,mpol
def independent(F,Y,fr,re,p,v,g,z,s,y,rho,ns,hs,Om,q,cur,T):
 x=Y.gen();o=F(0);one=F(1);a,b=ns[:2];ha,hb=hs[:2];m=o if fr=='star' else F(1+6*v)/2;L4,ell,la,lt=head(F,Y,fr,v,g,[a,b],[ha,hb],o,o)
 def err(t,h):
  a0,a1,a2=L.ord3(t,h);return a2-(a+b)*a1+a*b*a0
 H=lambda t:-err(t,o)/(err(o,one)-err(o,o));h=H(s);gap=L4(s)-ell(s)*h;assert not gap.is_zero();da,dt=L.literal(F,x,[a,b],[ha,hb],s,h);al=(da-la(s)*h)/gap;at=(dt-lt(s)*h)/gap;assert all(not (l-r).is_zero() for l,r in itertools.combinations(ns,2)) and h==hs[2]
 H5=H(y)+rho*(y-a)*(y-b)*(y-s);a5,t5=L.literal(F,x,[a,b,s],[ha,hb,h],y,H5);assert H5==hs[3] and a5==la(y)*H5+al*(L4(y)-ell(y)*H5) and t5==lt(y)*H5+at*(L4(y)-ell(y)*H5)
 # Fifth interpolation coordinate from a separate trial amplitude at the same distinct physical fifth.
 moms=L.ord3(z,o)+[z**4/4-z**3+at*L4(z)];taps=[]
 for nd in ns:
  c=L.prod(Y.one(),[(x-m)/(nd-m) for m in ns if m!=nd]);taps.append(sum((a*b for a,b in zip(c.coeffs(),moms)),o))
 assert sum((u*j for u,j in zip(taps,hs)),o)==al*L4(z) and not taps[3].is_zero()
 assert (al*L4(z)-sum((u*H(n) for u,n in zip(taps,ns)),o))/(taps[3]*(y-a)*(y-b)*(y-s))==rho
 # Independently recover both possible last gaps and the remaining ordinary clock from raw physical moments; do not extend the reverse quadratic.
 tail=1-g;gap=x;dt=2*g-gap if re=='star' else 2*gap;tabs=[0*x+g*z,0*x+tail,tail-gap,tail-dt];co=mpol(tabs);MM=[sum((f/(i+j+1) for i,f in enumerate(co)),Y.zero()) for j in range(4)];a0,a1,a2,a3=MM;n=(a0*a2-a1*a1).gcd(a0*a3-a1*a2).gcd(a1*a3-a2*a2);assert n==q;h,u,_=a0.xgcd(q);assert h==1;last=(u*a1)%q;pe=[g*z+0*x,last,tail-dt,tail-gap,tail+0*x];R=lambda a:a%q
 # Each field element is lifted to a constant polynomial before computing in F[w]/(q).
 def qrprod(aa):
  h=Y.one()
  for j in aa:h=R(h*j)
  return h
 def qi(v):
  h,u,_=v.xgcd(q);assert h==1;return u%q
 def basis(k,u):
  return R(qrprod([u-e for i,e in enumerate(pe) if i!=k])*qi(qrprod([pe[k]-e for i,e in enumerate(pe) if i!=k])))
 assert all(R(Om(e/g)).is_zero() for e in pe)
 # Physical ordinary quadrature masses by integrating the factored cardinal in the quotient.
 weights=[]
 for k in range(5):
  # factored polynomial in its physical variable, integrated coefficientwise over the quotient
  cc=[Y.one()]
  for i,nd in enumerate(pe):
   if i!=k:cc=[R((cc[j-1] if j else Y.zero())-(cc[j] if j<len(cc) else Y.zero())*nd) for j in range(len(cc)+1)]
  den=qrprod([pe[k]-nd for i,nd in enumerate(pe) if i!=k]);weights.append(R(qi(den)*sum((e*(one/(j+1)) for j,e in enumerate(cc)),Y.zero())))
 for j in range(8):assert R(sum((b*R(e**j) for b,e in zip(weights,pe)),Y.zero()))==Y([one/(j+1)])
 # Pole-free literal 4-by-4 determinant for twist; cardinal minors with independent normalized physical weights at w=9,10.
 def det(vals):
  return sum(((-1)**sum(per[i]>per[j] for i,j in itertools.combinations(range(4),2))*qrprod([([hs[i]+0*x,hs[i]*ns[i]+0*x,hs[i]*ns[i]**2+0*x,vals[i]])[per[i]] for i in range(4)]) for per in itertools.permutations(range(4))),Y.zero())%q
 assert det([qrprod([(nd+0*x)-t/g for t in pe]) for nd in ns])==Y([cur])
 Rk=R(1+2*x/g-(x/g)**2);t=R(weights[4]*det([basis(3,g*e) for e in ns])-Rk*weights[3]*det([basis(4,g*e) for e in ns]));assert t.gcd(q)==1
 assert R(t*Om.derivative()(pe[3]/g)*Om.derivative()(pe[4]/g))==T%q

if __name__=='__main__':
 for p,vs in CPL:
  for v,fr,re,pos in itertools.product(vs,('star','arithmetic'),('star','arithmetic'),('sixth','last')):evaluate(fr,re,p,v,pos,control=independent)
