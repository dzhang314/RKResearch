"""Shift-scale invariant of every ordered pair of distinct Legendre roots and three complete original side fields."""
import sympy as s
from sympy import Poly
x,t,u,z=s.symbols('x t u z')
L=lambda t:70*t**4-140*t**3+90*t*t-20*t+1
psi=s.Poly(s.cancel(s.resultant(L(t),L(t*x),t)/(x-1)**4),x).primitive()[1];print('palind',psi,flush=True)
pw=[2,z-2]
for k in range(2,7):pw.append(s.expand((z-2)*pw[-1]-pw[-2]))
p0=s.Poly(s.expand(psi.nth(6)+sum(psi.nth(6+j)*pw[j]for j in range(1,7))),z);print('Gauss invariant',p0,flush=True)
hh=[4*u*u+u-2,u**5-9*u**4+14*u**3+16*u**2-6*u-4,2*u**3-8*u**2+u+2];b=1+2*u-u*u;k=4*u-b*(2-u);j=4*u**3-12*u*u+3*u+2;ta=-b*j/k;d=[1,b,ta];pts=[1+i*u for i in range(3)];D=s.factor(sum(w*s.prod(x-n for n in pts if n!=a)/s.prod(a-n for n in pts if n!=a)for a,w in zip(pts,d)));U=s.Poly(s.factor(s.integrate(s.expand(D),x)-D),x);V=s.Poly(s.factor((x-1)/b-s.Poly(D,x).nth(1)/2-s.Poly(D,x).nth(2)*(1+x+(x-1)/b)/3),x)
for a,F in zip(pts,hh):
 q,r=U.div(s.Poly(x-a,x));coef=[s.factor(w)for w in q.all_coeffs()];l,m,n=coef
 def red(val):
  nu,de=s.fraction(s.factor(val));f=s.Poly(F,u,domain='QQ');return (s.Poly(nu,u,domain='QQ')*s.invert(s.Poly(de,u,domain='QQ'),f))%f
 assert red(r.as_expr()).is_zero and red(V.eval(a)).is_zero and not red(V.nth(1)).is_zero
 ll,mm,nn=map(red,[l,m,n])
 rr=red(m*m/(l*n));out=s.rem(s.Poly(p0.as_expr().subs(z,rr.as_expr()),u,domain='QQ'),s.Poly(F,u,domain='QQ'));print('F',s.degree(F,u),'rho',rr,'nonzero',out,flush=True);assert not out.is_zero and not ll.is_zero and not nn.is_zero
