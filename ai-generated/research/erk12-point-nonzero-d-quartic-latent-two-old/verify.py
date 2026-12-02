"""Original two-old-as-comparators ingress; only true through-four old alignment used."""
from sympy import QQ, factor, resultant, expand, integrate, symbols
from sympy.polys.fields import field
from pathlib import Path
from hashlib import sha256
import runpy
import os
K,r,d,s=field('r d s',QQ)
o=K(1)
p=r*r/2+d
B=(d/r+o/2)/(r-1); A=-o/2-B
E=lambda q:2*d/3+(p-r**3/3-2*d/3)*(q-1)/(r-1)
F=lambda q:-p*(q-1)/(2*(r-1))
L0=F(K(0))-A*d-B*E(K(0))
assert L0==(2*d+r)*(2*d+r*r)/(12*(r-1)**2)
U=lambda y:-r*y*y/2+(1+r)*y**3/3-y**4/4
c=(d+o/2)/(r-1);e=-o/2-c
J=lambda y:e*y*y/2+c*y**3/3
I=lambda W,x:-2*d*W(o)*x*(x-r)/(1-r)+W(r)*x*(x-1)/(r*(r-1))
V=(U(s)*I(J,s)-J(s)*I(U,s))/(s**3*(s-1)*(s-r))
R=K.from_expr(resultant(L0.numer.as_expr(),V.numer.as_expr(),d.as_expr()))
assert R==96*r**3*s*s*(r-1)**4
print('Before any real nonzero scalar: exact two-origin cubic factors and undivided nonzero quartic resultant')
D=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
for n,h in [('early','936824fbc8bf0987a1a89e99433694439ad6e9ad254ac183c1b0b888194d0531'),
            ('third-veto','a4b7a7547fb18cb219a6238cd2c8633742fa6e0ce24b4aa434c1c0309082c359')]:
    p=D/f'erk12-f8-separated-endpoint-nonzero-d-old-aligned-{n}'/'verify.py'
    assert sha256(p.read_bytes()).hexdigest()==h
    runpy.run_path(str(p),run_name='__main__')
T,k=symbols('T k')
assert expand(integrate(T**3*(T-1)*(T-k)**2,(T,0,1))+(k-QQ(2,3))**2/20+QQ(1,630))==0
print('Only exact nonterminal propagation is required, with a separate terminal-excluding moment proof')
