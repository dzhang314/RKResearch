"""Exact original early word identities with nonzero d and no pure old direction."""
from math import prod
from sympy import QQ, Poly
from sympy.polys.fields import field

F,s,t,d,x=field('s t d x',QQ)
o=F(1)
A=s*s/2+d
fs=-A/2
es=A-s**3/3
F0=-fs/(s-1)
E0=2*d/3-(es-2*d/3)/(s-1)
v=(E0-d)/(s*(s-1))
b=d-s*v
assert -b/2+v*d-F0==-(2*d+s)*(2*d+s*s)/(12*(s-1)**2)

def quartic(delta):
    B=(delta+o/2)/(s-1)
    A=-o/2-B
    G=lambda Y:(s+1)*Y**3/3-s*Y*Y/2-Y**4/4
    H=lambda Y:A*Y*Y/2+B*Y**3/3
    I=lambda Q,Y:Q(s)*Y*(Y-1)/(s*(s-1))-2*delta*Q(o)*Y*(Y-s)/(1-s)
    return G(t)*I(H,t)-H(t)*I(G,t)

d0=s*(s-3*o/2)
assert s*s/2+d0==3*s*(s-1)/2
assert s*s/4+d0*s/2==s*s*(s-1)/2
assert quartic(d0)==s*t**3*(s-t)**2*(t-1)/8
assert quartic(-s/2)==-s*t**4*(s-t)*(t-1)/24
assert quartic(-s*s/2)==-s*s*t**4*(s-t)*(t-1)/16
print('Origin-first and after-one original quartic crosses, both cubic branches and live first tap')

# Exact moment dual profiles for the actual three augmented nonzero sites.
N=[o,s,t]
E=[prod((x-z for j,z in enumerate(N)if j!=i),start=o)for i in range(3)]
D=[prod((u-z for j,z in enumerate(N)if j!=i),start=o)for i,u in enumerate(N)]
for m in range(1,4):
    qq=[F(Poly(q.numer.as_expr(),x.as_expr()).nth(m-1))/y for q,y in zip(E,N)]
    for k in range(1,4):
        assert sum(g*y**k/e for g,y,e in zip(qq,N,D))==(1 if k==m else 0)
dd=-s*(s+t)/(2*(1+t))
gg=s*(1+s)/(t*(1+t))
alpha=s*s/2+dd
f=-alpha*(t-1)/(2*(s-1))
e=2*dd/3+(alpha-s**3/3-2*dd/3)*(t-1)/(s-1)
B=(dd/s+o/2)/(s-1)
A=-o/2-B
assert A+B==-o/2 and A*s+B*s*s==dd
assert gg*(A*t*t/2+B*t**3/3)-(f-A*dd-B*e)==-s*t*(s-t)*(t-1)/(4*(t+1)**2)
print('After-two rank-free profiles; the remaining actual second cubic read has a nonzero collision product')
