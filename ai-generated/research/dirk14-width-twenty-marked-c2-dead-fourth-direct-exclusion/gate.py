"""Dead fourth: exact interpolant, exceptional endpoint reads and primitive cross."""
import sys
import sympy as s
mode=sys.argv[1]
assert mode in ("fast","direct")
t,e=s.symbols("t e")
z=84*e-7
u2=(12-156*e)/z;u1=(84*e-6)/z;u0=(4-60*e)/(5*z)
U=t**3+u2*t*t+u1*t+u0
V=s.cancel((t-1)*U)
mu=[s.Rational(1,j+2)-e for j in range(6)]
M=s.Matrix(3,3,lambda i,j:mu[i+j])
b=s.Matrix(mu[3:6])
assert s.expand(M.det()-(1-12*e)/43200)==0
singular=s.Rational(1,12)
kernel=s.Matrix([s.Rational(1,5),-1,1])
assert M.subs(e,singular)*kernel==s.zeros(3,1)
assert kernel.dot(b.subs(e,singular))==-s.Rational(1,2100)
if mode=="fast":
    assert all(s.cancel(v-w)==0 for v,w in zip(M.inv()*(-b),[u0,u1,u2]))
else:
    assert all(s.cancel(v)==0 for v in M*s.Matrix([u0,u1,u2])+b)
assert s.cancel(U.subs(t,1)+1/(35*(12*e-1)))==0
N=s.cancel(mu[0]*t*t+(mu[1]+u2*mu[0])*t+(mu[2]+u2*mu[1]+u1*mu[0]))
h=-420*t*(t-1)*(5*t*t-5*t+1)
K=s.QQ.frac_field(e)
P=lambda p:s.Poly(p,t,domain=K)
def rem(p):
    if mode=="fast":
        return s.rem(p,U,t)
    p=P(p)
    while not p.is_zero and p.degree()>=3:
        d=p.degree()
        p=p-P(p.LC()*t**(d-3))*P(U)
    return p.as_expr()
if mode=="fast":
    assert s.cancel(t*(t-1)*s.invert((t-1)*N,U,t)-h)==0
else:
    assert s.cancel(rem(s.cancel(N*h/t)-1))==0
f=t*V
J=lambda g:s.Poly(g,t).integrate().as_expr()
assert all(s.cancel(J(g).subs(t,1))==0 for g in (f,t*f,h,t*h))
qf,qtf,qh,qth=[rem(s.cancel(N*J(g)/t)) for g in (f,t*f,h,t*h)]
assert max(map(lambda p:s.degree(p,t),(qf,qtf,qh,qth)))==2
endpoint=[
 [ (15*e-1)*(120*e-7)/(110250*(12*e-1)**2), (30*e-1)/(220500*(12*e-1)**2)],
 [- (15*e-1)*(240*e-13)/(771750*(12*e-1)**2),(300*e-11)/(1543500*(12*e-1)**2)],
]
for q,ends in zip((qf,qtf),endpoint):
    assert all(s.cancel(q.subs(t,c)-v)==0 for c,v in zip((0,1),ends))
if mode=="fast":
    cross=s.cancel(J(J(f))*(t*qh-qth)-J(J(h))*(t*qf-qtf))
    assert s.cancel(cross-t**3*V*(t-1)**2/84)==0
else:
    cross=P(J(J(f)))*P(t*qh-qth)-P(J(J(h)))*P(t*qf-qtf)
    assert cross.mul_ground(84)==P(t**3*V*(t-1)**2)
print("Dead donor fourth: all interposed endpoints excluded, and uninterrupted cross = t^3 V(t) (t-1)^2 / 84.")
