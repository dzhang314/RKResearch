#!/usr/bin/env python3
"""Old Cauchy rank/zero equations and actual Jacobi control rank."""
from pathlib import Path
from runpy import run_path
from hashlib import sha256
import sympy as S
from contextlib import redirect_stdout
from io import StringIO
path=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-cauchy-nine-site-shared-printed-zero"/"replay.py"
assert sha256((path.parent/"SHA256SUMS").read_bytes()).hexdigest()==(
    "ffab8b52e6e62e7ad97c55df4a3917003cc8b09734252b060ec651a51eaabee7")
for line in (path.parent/"SHA256SUMS").read_text().splitlines():
    sh,file=line.split("  ")
    assert sha256((path.parent/file).read_bytes()).hexdigest()==sh
with redirect_stdout(StringIO()):
    A=run_path(str(path))
bb,det,tr,ev,der,co,FF,GG,U,V,Jv,uc,vc,lam,Q,R=[A[k]for k in
    ('bb','det','tr','ev','der','coef','FF','GG','U','V','Jv','u','v','lam','Q','R')]
nu=GG[0]/FF[0]
Wt=[y-nu*x for x,y in zip(FF,GG,strict=True)]
E0=[ev(der(c),uc)for c in A['C']]
E1=[ev(der(c),vc)for c in A['C']]
J0=A['J'](uc);J01=[ev(der(c),uc)for c in A['I']]
Jv1=[ev(der(c),vc)for c in A['I']]
D1=det(tr([FF,U,Wt,J0]))
Du=det(tr([FF,E0,Wt,J0]))+det(tr([FF,U,Wt,J01]))
Dv=det(tr([FF,U,E1,Jv]))+det(tr([FF,U,V,Jv1]))
assert bb('-.000006202')<D1<bb('-.000006201')
assert bb(".0001154")<Du<bb(".0001156")
assert bb("-.2676")<Dv<bb("-.2674")
x=A['J7'].gens[0];S=A['S'];J7=A['J7'].monic().as_expr()
J6=S.Poly(S.jacobi(6,1,1,2*x-1),x).monic().as_expr()
J5=S.Poly(S.jacobi(5,1,1,2*x-1),x).monic().as_expr()
Z=[[bb(a)for a in reversed(S.Poly(f,x).all_coeffs())]for f in (J6,J5,S.diff(J7,x))]
xd=lambda y:[-ev(f,y)/ev(Z[2],y)for f in Z[:2]]
a,s,z=[xd(R[i])for i in (2,4,0)]
M=[[ (w*b-c)/lam for b,c in zip(a,rest,strict=True)]for w,rest in ((uc,s),(vc,z))]
assert bb('.59046')<det(M)<bb('.59048')
print('Exact original old-gate and physical two-shape Jacobians are independent at the fixed ingress.')

x,r,al,u,v=S.symbols("X r alpha u v")
Q=S.Rational
J=lambda f:S.integrate(f,(x,0,x))
H=lambda f:S.integrate(S.Poly(f-f.subs(x,r),x).exquo(S.Poly(x-r,x)).as_expr(),(x,0,1))
F=lambda P:S.cancel(al*P.subs(x,r)-H(P))
pol=[x*(x-1)*(5*x*x-5*x+1),x*(x-1)*(14*x**3-21*x*x+9*x-1),
     -120*x*(x-1)*(x-Q(1,2)),x**6-x-Q(15,7)*x*(x-1)]
F0=[F(a)for a in pol]
JF=[F(J(a))for a in pol]
evs=lambda z:[f.subs(x,z)for f in pol]
js=lambda z:[J(f).subs(x,z)for f in pol]
W0=[0,0,F0[0]*JF[2]-JF[0]*F0[2],F0[0]*JF[3]-JF[0]*F0[3]]
R0=S.Matrix([F0,evs(u),W0,js(u)]).T.det(method="domain-ge")
S0=S.Matrix([F0,evs(u),evs(v),js(v)]).T.det(method="domain-ge")
P=S.Poly(S.cancel(R0/(u**4*(u-1)**4)),u)
R=S.Poly(S.cancel(S0/(u*v**4*(u-1)*(u-v)*(v-1)**4)),v)
assert P.degree()==4 and R.degree()==3
print("Only the live clock factors are removed to obtain the four-degree and three-degree original determinants.")
