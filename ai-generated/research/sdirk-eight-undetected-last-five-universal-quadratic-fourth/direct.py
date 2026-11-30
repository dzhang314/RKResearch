"""Regenerate the complete fourth polynomial (up to its original nonzero scalar) by actual weights, literal fourth h, and independent terminal middle tap."""
from anchor import *
def literal(F,Y,p,v,fr,re,g,pe,k,tw):
 X=Y.gen();o=F(0);one=F(1);a=F(2+2*v);b=F(2-2*v if fr=='star' else 3+4*v);m=o if fr=='star' else F(1+6*v)/2;ha=(a-1)/2;hb=(b-1-m)/2;U=(X-pe[0])*(X-pe[1]);cards=[L.prod(Y.one(),[(X-f)/(r-f) for f in pe if f!=r]) for r in pe];bs=[sum((c/(g**j*(j+1)) for j,c in enumerate(q.coeffs())),o) for q in cards]
 assert all(not val.is_zero() for val in bs) and all(sum((w*(g*e)**j for w,e in zip(bs,pe)),o)==one/(j+1) for j in range(8))
 u=(1-g)/g-pe[3];d=(1-g)/g-pe[2];mid=o if re=='star' else 2*u*(3*u-2)/(-2+u+4*u**2-u**3);kd=1+2*d-d*d+2*u*mid;assert d*(kd)==k*(d+(k-1)*mid)
 mu=[h*w*U(e) for h,w,e in zip((kd,k,one),bs[2:],pe[2:])];lam=lambda Q:sum((l*Q(e) for l,e in zip(mu,pe[2:])),o)
 def rr(t,h):
  p,q,r=L.ord3(t,h);return r-(a+b)*q+a*b*p
 H=lambda t:-rr(t,o)/(rr(o,one)-rr(o,o));args=[F(i) for i in range(11) if F(i) not in (a,b)][:5];vals=[];basis=(X-a)*(X-b)
 for s in args:
  P=(X-b)*(X-s);Q=(X-a)*(X-s);hh=H(s);assert rr(s,hh).is_zero();actual=L.det(F,[[lam(X*P),-lam(P),U(a)/ha],[lam(X*Q),-lam(Q),U(b)/hb],[hh*lam(X*basis),-hh*lam(basis),U(s)]]);vals.append(actual/((s-a)*(s-b)))
 new=L.ips(X,args[:3],vals[:3]);assert all(new(j)==k for j,k in zip(args[3:],vals[3:])) and not new.is_zero() and tw/tw.leading_coefficient()==new/new.leading_coefficient()
 # Independently check the power-moment factor D(s) is not the zero polynomial, by a literal three-atom sum at r_8.
 s=pe[2];f=(X-s)*(X-a);q=(X-s)*(X-b);w=lam(X*f)*lam(q)-lam(X*q)*lam(f);assert not w.is_zero()
if __name__=='__main__':
 for p,vs in CPL:
  for v,fr,re in itertools.product(vs,('star','arithmetic'),('star','arithmetic')):
   rt=sorted((int(x),int(j)) for x,j in monic4fr(p,v,fr).roots());assert len(rt)==3 and all(j==1 for x,j in rt)
   for e,j in rt:fixed(fr,re,p,v,e,control=literal)
