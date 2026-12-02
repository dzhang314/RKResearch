"""Exact original early contrast formulas and the real virtual-evaluation exclusion."""
import sympy as S
Y,q,z,s,a,d,b,D,w=S.symbols("Y q z s a d b D w")
R=S.Rational
G=Y*(Y-q)*(Y-z)**2
I=S.integrate(G,(Y,0,q))
assert S.expand(I+q**3*(3*q*q-10*q*z+10*z*z)/60)==0
assert S.expand(3*q*q-10*q*z+10*z*z-(10*(z-q/2)**2+q*q/2))==0
# Virtual q evaluator on a raw same-clock triple: Omega annihilates 1 and d.
da=-q*q/2
pool=lambda x,y:w*x+(1-w)*y
omega=lambda x,y,z:x-pool(y,z)-da/D*(y-pool(y,z))
assert S.cancel(omega(R(1),R(1),R(1)))==0
assert S.cancel(omega(da,D,-D*w/(1-w)))==0
assert S.expand(omega(q*a,q*b,q*d)-q*omega(a,b,d))==0
print("arbitrary signed twin fractions; virtual q truth contradicts nonzero real primitive")
# Matched s includes raw s1 with only old origin,a,p1 donors.
es=s**3/6+s*D+(1-s)*b
fs=-(s/2)*(s*s/2+D-b)+b*d
E=es-(2*s/3)*D
assert S.expand(fs+R(3,2)*E-b*(d+R(3,2)-s))==0
D0=-s*s/2-3*(1-s)*b/s
assert S.cancel(E.subs(D,D0))==0
gp=-(2*s-1)/12
hp=(2-3*s)*d/6
eta=S.cancel(hp/gp)
g_s1=s**4/4+s*s*D+(1-s*s)*b
h_s1=(1-s)*b*d
raw=h_s1-eta*g_s1+eta*s*s*D/2
assert S.cancel(raw.subs(D,D0)-(1-s)*b*d*3*(s-1)**2/(2*s-1))==0
print("rank-one quartic with actual live s1 tap gives missing contrast, independently of split")
