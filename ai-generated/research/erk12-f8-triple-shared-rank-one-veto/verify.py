"""Exact original primitive interpolation and one-donor determinant."""
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import os
import sympy as S
ROOT=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
pure=ROOT/'erk12-twenty-f8-dense-five-zero-rank'/'verify.py'
assert sha256(pure.read_bytes()).hexdigest()=='5cab9100010a2b578f1fb129e992ea6cdd36aebd40fefd630aa58b562a730f5d'
old=ROOT/'erk12-triple-shared-rough-average-no-midpoint-veto'/'README.md'
assert sha256(old.read_bytes()).hexdigest()=='13223764bf62f318beaa866933e29a08ef891191fcf71c65576013e3ab8a285d'
Y,r,t,s=S.symbols('Y r t s')
I=lambda f,u:S.cancel(sum(a*u**(j+1)/(j+1)for (j,),a in S.Poly(f,Y).terms()))
eq=lambda x,y=0:S.cancel(x-y)==0
f=Y*(Y-1)*(Y-r)
M=S.Matrix([[I(q,1),I(q,r)]for q in (f,Y*f)])
assert eq(M.det(),-r**3*(r-1)**3/120)
A,B=(M.inv()*S.Matrix([I(q,t)for q in (f,Y*f)])).applyfunc(S.factor)
nu=r*r*(r-t)/(t-1)
D=r*r-4*r+1
assert eq((t-1)*A+(t-r)*nu*B,
          -2*t*t*(r-t)**2*(t-1)*(D*t+r*(r+1))/(r*(r-1)**3))
assert S.gcd(S.Poly(D,r),S.Poly(r*(r+1),r)).degree()==0
print('both actual profile readouts force D*t+r*(r+1)=0; singular D excluded exactly')
tc=-r*(r+1)/D
ac,bc,nc=[S.cancel(u.subs(t,tc))for u in (A,B,nu)]
zc=S.cancel(ac+bc*nc)
vv=Y*((r*r-nc)+(nc-r)*Y)/(r*(r-1))
assert eq(vv.subs(Y,0)) and eq(vv.subs(Y,1),1) and eq(vv.subs(Y,r),nc)
assert eq(I(vv,tc),ac*I(vv,1)+bc*I(vv,r))
V=[f,Y*f,vv]
R1=[I(q,s)for q in V]
R2=[S.cancel(((r-s)*I(q,1)+(s-1)*I(q,r)/nc)/(r-1))for q in V]
R3=[S.cancel(q.subs(Y,tc)-zc*q.subs(Y,1))for q in V]
det=S.Matrix([R1,R2,R3]).det()
target=r*r*s*s*(r-1)**2*(r+1)*(r-s)*(s-1)*(D*s+r*(r+1))**2/(10*D**4)
assert eq(det,target)
assert eq(D*s+r*(r+1),D*(s-tc))
print('original fourth-receiver one-donor determinant eliminates every distinct live s')
run_path(str(pure))
