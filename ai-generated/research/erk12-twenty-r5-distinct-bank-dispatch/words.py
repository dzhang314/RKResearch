"""Independent real-field roots for the usual two-rough old-row identities."""
import sympy as S
from os import environ
from pathlib import Path
from hashlib import sha256
from runpy import run_path
ROOT=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
path=ROOT/'erk12-twenty-r5-moving-jacobi-depth-four'/'old_words.py'
assert sha256(path.read_bytes()).hexdigest()=='b4fe9a64b6f63bf1e960afbe722f90b4e0d566561ab3bd0af3cfde07e83cc278'
p=run_path(str(path))
Y,a,b,rho,r=(p[w]for w in ('Y','a','b','R','t'))
old,DR,clock,I=(p[w]for w in ('A','D','c','I'))
fac=S.factor
C=S.diag(*clock)
d=old*clock-C*clock/2
J=fac(DR(old*C*d))
base=(2*r-rho)*Y**2/6-rho*r*Y/3
scale=fac(J.subs(Y,rho)/base.subs(Y,rho))
assert scale!=0 and fac(J-scale*base)==0
assert fac(base.subs(Y,rho)+rho**3/6)==0
assert fac(base.subs(Y,r)-r*r*(2*r-3*rho)/6)==0
assert fac(DR(C*old*C*d).subs(Y,rho)-rho*J.subs(Y,rho))==0
assert fac(DR(C*old*C*d).subs(Y,r)-r*J.subs(Y,r))==0
print('true degree-four primitive and grade-five clock-prefix values at both physical old truthful receivers checked')
sub={r:3*rho/2}
for i in range(5):
    unit=S.eye(5)[:,i]
    assert fac((I(DR(unit)).subs(Y,r)-old[-1,i]).subs(sub))==0
sigma=Y*(Y-rho)*(Y-r)
assert fac((I(sigma).subs(Y,r)-r**4/36).subs(sub))==0
print('resonance r=3rho/2: final original full row = literal I_r D_R; I_r sigma=r^4/36')
