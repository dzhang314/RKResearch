"""Exact literal companion replay and the complementary two-receiver obstruction."""
from pathlib import Path
import subprocess,sys
import sympy as S
dirty=Path(__file__).resolve().parents[1]/'erk12-twenty-f11-r4-single-sensor-radau'/'verify.py'
subprocess.run([sys.executable,'-B',str(dirty)],check=True)

Y,y,z,a,b,s=S.symbols('Y y z a b s')
f=Y*(Y-y)*(Y-y/2)
Q=Y**2*(Y-y)**2/4
assert S.expand(S.diff(Q,Y)-f)==0
assert f.subs(Y,y)==0
assert Q.subs(Y,0)==Q.subs(Y,y)==0
assert S.factor(S.integrate(f,(Y,0,z)))==z**2*(y-z)**2/4

h0=Y*(Y-1)*(2*Y-1)
h1=h0*(2*Y-1)**2
P0=Y**2*(Y-1)**2/2
P1=P0-4*(Y*(1-Y))**3/3
assert all(S.expand(S.diff(P,Y)-h)==0 for P,h in [(P0,h0),(P1,h1)])
rows=lambda c:[P.subs(Y,c)for P in (P0,P1)]
r=S.Matrix([rows(S.Rational(1,2)),rows(a)]).det()
assert S.factor(r)==a**2*(a-1)**2*(2*a-1)**2/96
R0=P0.subs(Y,b)-s*h0.subs(Y,a)
R1=P1.subs(Y,b)-s*h1.subs(Y,a)
assert S.expand(R1-(2*a-1)**2*R0-P0.subs(Y,b)*(4*a*(1-a)-S.Rational(8,3)*b*(1-b)))==0
print('Exact midpoint/pilot determinant and full size-three reverse debt: second required primitive z^2(z-y)^2/4.')
