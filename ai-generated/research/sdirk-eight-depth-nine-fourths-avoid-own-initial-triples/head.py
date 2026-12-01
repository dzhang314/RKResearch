"""Characteristic-zero fourth pole, raw chronological and occupied-site identities."""
import sympy as s
u,x,z=s.symbols('u x z');b=1+2*u-u*u;k=4*u-b*(2-u);j=4*u**3-12*u*u+3*u+2;t=-b*j/k;sites=[1,1+u,1+2*u];vals=[1,b,t]
tt=2*(3*u-2)*(x-1-u)*(x-1)+k*(1+2*(x-1)-(x-1)**2);D=s.factor(sum(d*s.prod(x-tt for tt in sites if tt!=a)/s.prod(a-tt for tt in sites if tt!=a)for d,a in zip(vals,sites)))
d2,d1,d0=s.Poly(D,x).all_coeffs();V=(x-1)/b-d1/2-d2*(1+x+(x-1)/b)/3;U=s.integrate(s.expand(D),x)-D;eq=lambda z:s.cancel(z)==0
F=[4*u*u+u-2,u**5-9*u**4+14*u**3+16*u**2-6*u-4,2*u**3-8*u**2+u+2];K=-2*u**3*(u-2)*(u-1)**2/(3*b*k*k)
assert eq(tt-k*D)and eq(U-D*V-K*s.prod(x-y for y in sites))
for i,(D0,T0)in enumerate([((u-2)*F[0],3*k),((u-1)*F[1],3*b*k),(-F[2],3*b)]):assert eq(T0*V.subs(x,sites[i])-D0)
assert all(s.Poly(f,u).is_irreducible for f in F)and all(s.gcd(f,u*(u-1)*(u-2)*b*k*j)==1 for f in F)
# Identity used to fit the first Legendre equation at stage 4, with own fourth z != D.
L,P,B=s.symbols('L P B');assert s.expand((L-z*(P-B*D+B*z))-(L-z*P-B*z*(z-D)))==0
print('exact live-head identity, nonzero cubic remainder scale, three original fourth-pole shift fields of degrees 2,5,3, and two-ended quartic fit')
