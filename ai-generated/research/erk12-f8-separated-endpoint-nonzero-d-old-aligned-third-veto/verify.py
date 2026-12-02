"""Original old-aligned cubic ingress and the exact third-nonunit quartic cross."""
from math import prod
from sympy import QQ, factor, resultant
from sympy.polys.fields import field

F,s,t,d,y=field('s t d y',QQ);O=F(1)
B=(d/s+O/2)/(s-1);A=-O/2-B
alpha=s*s/2+d
E=lambda y:2*d/3+(alpha-s**3/3-2*d/3)*(y-1)/(s-1)
f=lambda y:-alpha*(y-1)/(2*(s-1))
H=lambda y:A*y*y/2+B*y**3/3
J=lambda y:f(y)-A*d-B*E(y)
q=J(t)/H(t)
U=-4*d*t+6*d+3*s*s-2*s*t
N=-4*d*d*s+4*d*d*t-4*d*s**3*t-2*d*s**3+12*d*s*s*t-2*d*s*s-4*d*s*t+s**4*t-s**4
assert H(t)==-t*t*U/(12*s*(s-1))
assert J(t)==-N/(12*s*(s-1)**2)
ss,tt,dd=[v.as_expr()for v in [s,t,d]]
assert factor(resultant(H(t).numer.as_expr(),J(t).numer.as_expr(),dd)-
              48*ss**2*tt**5*(ss-1)**2*(ss-tt)*(tt-1))==0
assert q==N/(t*t*(s-1)*U)
g=[-2*d,O,q];nds=[O,s,t]
c=(d/q-A*t-B*t*t)/(t*(t-1)*(t-s))
a=A+c*s;b=B-c*(s+1)
assert c==-(2*d+s)*(2*d+s*s)**2/(2*s*(s-1)*N)
assert [z*(a+b*z+c*z*z)for z in nds]==[d/k for k in g]
assert factor(q.as_expr().subs(dd,-ss/2)-ss/tt)==0
assert factor(q.as_expr().subs(dd,-ss**2/2)-ss**2/tt**2)==0
print('Actual second cubic has no guarded zero-over-zero; real rank loss gives only the two inverse profiles')
G=lambda z:-a*z*z/(2*c)-b*z**3/(3*c)-z**4/4
sig1=1+s+t;sig2=s+t+s*t;sig3=s*t
beta=b/c+sig1
X0=c*sig3-beta*a;X1=a-c*sig2-beta*b
L=lambda z:X0*z*z/2+X1*z**3/3
D=lambda z:z*(a+b*z+c*z*z)
assert [X0*z+X1*z*z+beta*D(z)for z in nds]==[z*D(z)for z in nds]
I2=lambda q,z:sum(g[i]*q(v)*prod((z-w)/(v-w)for j,w in enumerate(nds)if i!=j)
                  for i,v in enumerate(nds))
cross=G(y)*I2(L,y)-L(y)*I2(G,y)
Q=y*y*prod(y-v for v in nds)
assert cross==-Q*d*(2*d+s*s)*(y-t)/(4*U)
print('Actual third nonunit quartic cross forces y=t outside the true d-rank-loss cases')
