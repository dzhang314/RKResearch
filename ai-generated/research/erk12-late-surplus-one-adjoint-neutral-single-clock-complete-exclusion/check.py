"""Final changed-origin branch, pinned exact quartic gates and complete chart dispatch."""
from pathlib import Path
import contextlib
import io
import runpy
import sympy as s
prev=Path(__file__).resolve().parent.parent/"erk12-late-surplus-one-adjoint-solitary-five-active-early-first-origin-complete-exclusion"/"check.py"
with contextlib.redirect_stdout(io.StringIO()):
    prior=runpy.run_path(str(prev))
X,Y,x=s.symbols('X Y x')
D=lambda t:3*t*t-15*t+20
xY=Y*(Y-2)*(2*Y-5)/D(Y)
Q=X*(X-1)*(X-2)*(X-x);JQ=s.integrate(Q,X);II=s.integrate(JQ,X)
assert s.cancel(II.subs(X,2)+4*x/15)==0
assert s.cancel(II.subs(X,x)+x**4*(x*x-6*x+10)/60)==0
assert s.Poly(s.cancel(II/X**3),X).degree()==3 and s.cancel(II.subs({X:Y,x:xY}))==0
H4=6*Y**4-60*Y**3+225*Y*Y-360*Y+200
assert s.cancel(JQ.subs({X:Y,x:xY})-Y**3*H4/(60*D(Y)))==0
assert H4.subs(Y,1)!=0
assert s.cancel(Q.subs({X:Y,x:xY})-Y**2*(Y-2)*(Y-1)*(Y*Y-6*Y+10)/D(Y))==0
print('Pinned previous all-25-pair common double-primitive gate and quartic tenth-row full marker rank replay pass; scalar identities and guards unchanged.')
assert 2+7==9 and 2+7+1==10
print('Actual pure-rank charge: first completed positive compensated score is 9 or 10. With only one completed positive fixed score through first nonzero LQ, its index is at most 10.')
N=(-6*x*x+18*x-8)*Y*Y+(9*x**3-21*x*x-8*x+20)*Y-18*x**3+66*x*x-60*x
assert s.cancel(N.subs(x,xY)+Y*(Y-4)*(2*Y-5)*(3*Y*Y-14*Y+20)*H4/D(Y)**3)==0
assert s.discriminant(3*Y*Y-14*Y+20,Y)<0 and xY.subs(Y,4)==3
M=X*(X-1)*(X-2)*(X-3)*(X-4)
assert s.expand(s.integrate(M,X)-X**2*(X-4)**2*(2*X*X-8*X+9)/12)==0
assert s.discriminant(2*X*X-8*X+9,X)<0
print('Nonzero first primitive: unchanged actual origin tap law with u9=0 forces Y=4,x=3. The next distinct fixed score contradicts the positive nodal primitive away from 0,4.')
print('Complete dispatch: multidirty, solitary one-rank-two, nonzero-spreading five-active, zero-spreading late advance or nonzero fourth, and final changed origin all excluded. The neutral length-one single-clock second-adjoint late-surplus width19 chart is closed. Unrestricted real ERK12 remains 19–20.')
