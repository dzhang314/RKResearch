"""Exact original contact and saturated true dual algebra."""
from sympy import Rational as Q, expand, symbols
uz,vz,dz,ru,rv,rd,a,b,T,g=symbols("uz vz dz ru rv rd a b T g")
assert expand((dz*rv-vz*rd).subs({dz:(a+b*T)*vz+g*uz,
                              rd:(a+b*T)*rv+g*ru})-g*(uz*rv-vz*ru))==0
print("actual pooled earlier contact cancels both affine coefficients without dividing at x")

G,H,gy,hy,k,t=symbols("G H gy hy k t")
G1=G-t*k*gy;H1=H-t*k*hy
assert expand(gy*H1-hy*G1-(gy*H-hy*G))==0
assert expand((gy*H1).subs(t,G/(k*gy))-(gy*H-hy*G))==0
print("actual first paid y tap leaves a single true residual covector; Pstar(x)=0 is undivided")

z,s=symbols("z s")
A=12*z*z-45*z+40;D=15*(z-2)**2
common=(3*z*z-15*z+20)*A*(z*A-2*D)
g0=-Q(3,2)*z*z*(z-2)*sum(c*z**j for j,c in enumerate(
 [-600*s+8400,-3300*s-21850,10475*s+22470,-11160*s-11430,5715*s+2880,-1440*s-288,144*s]))
g1=-3*z*(z-2)*A*sum(c*z**j for j,c in enumerate([200,-105*s-305,155*s+150,-75*s-24,12*s]))
g2=-A*A*sum(c*z**j for j,c in enumerate([-60,30*s+55,-27*s-12,6*s]))
for i,g in enumerate((g0,g1,g2)):
 lhs=16*z*z*D**(2-i)*A**(i+1)*(A-D)*(A-s*D)
 rhs=z**(2-i)*A**3*(3*z*z*A*A-15*z*A*D+20*D*D)*2**(i+1)*(2-z)*(2-s*z)
 assert expand(lhs-rhs-16*common*g)==0
print("true normalized opening entries checked after removing the physical pole/common factors")
