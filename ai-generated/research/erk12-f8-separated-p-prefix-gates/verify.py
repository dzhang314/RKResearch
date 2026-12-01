"""Original separated-p pure-cubic prefix, retaining the physical horizon."""
import sympy as S
Q=S.Rational
eq=lambda f,g=0:S.cancel(f-g)==0
a,b,x,s,t,n=S.symbols("a_old b_old x_old s t nu")
normx=s*b*(a-b)/(s*(a*a-2*a)+3*a*a)
d=a*x-b*b/2
gm=(a*b*(b+1)+2*d*(a+1))/(a*b+2*d)
gamma=3*(s+1)/(s+3)
assert eq(gm.subs(x,normx),gamma)
A0=-(a-b)*(2*a*x-b*b)/(2*a*x)
B0=-(a-b)*(2*a*x-b*b)*(a*a*x-a*b-2*a*x+b*b)/(4*a**3*x*x)
assert eq((A0/2+B0*s/3).subs(x,normx))
assert eq(B0.subs(x,normx),-3*A0.subs(x,normx)/(2*s))
g=(1-s)/s**2
assert eq((-(A0/2+B0/3)/(-A0*s-B0*s*s)).subs(x,normx),g)
D=s*(s-1)
m=-(s-1)*(4*s*s-3)/(4*(s+3))
zs=s**4/(4*s*s-3)
E=lambda y:y*y/2+gamma*(y**3/3-y*y/2)-y**4/4
assert eq(Q(1,4)-gamma/6+g*D*(s+1-gamma),m)
assert eq(E(s),zs*m)
alpha=(n*m-E(t))/(D*(s+1-gamma))
L=S.Matrix([Q(-1,6)-g*D,t**3/3-t*t/2-alpha*D,s**3/3-s*s/2])
print("actual p/s pure cubic modes, zero mixed Cd reads, unchanged real latent aliases")
o=S.Integer(1)
F1=lambda y:3*(s*s-zs)*y*y-2*(s-zs)*y**3
F4=lambda y:y**5/5-(s*s+s+1)*y**3/3+(s*s+s)*y*y/2
X=S.Matrix([F1(y)for y in (o,t,s)])
Y=S.Matrix([F4(y)for y in (o,t,s)])
W=[S.factor(v*5*(4*s*s-3)/(s*(s-1)))for v in X.cross(Y)]
RR=S.factor(sum(v*w for v,w in zip(W,L)))
dn=S.factor(S.diff(RR,n))
assert eq(dn,3*s*s*(s-1)**2*(4*s*s-3)*(3*s*s-s-1)/4)
n0=S.factor(n-RR/dn)
assert not n0.has(n) and eq(RR.subs(n,n0))
b0=S.factor(sum(w*v for w,v in zip(W,(o,n0,zs))))
assert eq(b0,-s**3*t*t*(s+3)*(s-t)*(t-1)*(4*s**3-5*s*s*t+s*s-3*s+3*t)/(4*s*s-3))
tau=S.factor(sum(w*v for w,v in zip(W,(o,t*n0,s*zs)))/b0)
S0={s:Q(3),t:Q(2)}
assert n0.subs(S0)==Q(408,253) and tau.subs(S0)==10 and zs.subs(S0)==Q(27,11)
w=[S.factor((v/b0).subs(S0))for v in W]
nn=n0.subs(S0);mm=m.subs(S0);zz=zs.subs(S0)
al=S.factor(alpha.subs(n,nn).subs(S0));gg=g.subs(S0)
d0=w[0]*gg+w[1]*al
rr=lambda j:sum(v*y**j for v,y in zip(w,(1,2,3)))
assert sum(v*y for v,y in zip(w,(1,nn,zz)))==1
assert sum(v*y for v,y in zip(w,(1,2*nn,3*zz)))==10
assert sum(v*l.subs(n,nn).subs(S0)for v,l in zip(w,L))==0
for j in range(1,5):
    assert rr(j+1)/(j+1)+mm*int(j==3)-d0*(3**j-zz)==0
Z=S.Matrix([[1,nn,zz],[1,2*nn,3*zz],[l.subs(n,nn).subs(S0)for l in L]])
assert Z.det()!=0
print("exact rational regular prefix s=3, t=2, nu=408/253, z_s=27/11, true physical horizon=10")
print("normalized non-dark covector",w,"raw t innovation",al,"entire original four high prefix equations on YP3 and latent rank three")
