"""Two actual donor equations, three residual branches, and exact projected algebra."""
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path
import os
import sympy as S

p=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(p.parent)))
base=repo/"erk12-f10-seven-label-true-filtration"
if not base.exists():
    base=p.parent/base.name
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="6924ef821fd7c7f2b98fac73443df7ae35ce2faa2d43e3f4df43e7045ae392ab"
for line in (base/"MANIFEST.sha256").read_text().splitlines():
    h,n=line.split()
    assert sha256((base/n).read_bytes()).hexdigest()==h

# Strict triangular signed example with a deleted earliest co-clock
# pivot and a nonzero leakage column, not an invariant quotient.
m=9; i0=3; I=tuple(range(m)); inds=[i for i in I if i!=i0]
M=S.Matrix(m,m,lambda i,j:(-1)**(i*j)*(2*i+j+1) if i>j else 0)
v=S.Matrix([0,0,0,-3,0,0,2,0,1])
C=S.diag(0,2,-1,1,0,3,1,-2,1)
lam=S.Matrix([2,-2,0,6,0,1,-4,2,1])
h=M*v
assert C*v==v and lam[i0]==-2*v[i0] and h[i0]==0
Id=S.eye(m)
J=Id[:,inds]; pi=Id[inds,:]-(J.T*v/v[i0])*Id[i0,:]
C0=C[inds,inds]; N=pi*M*J
assert pi*J==S.eye(m-1) and pi*v==S.zeros(m-1,1) and any(pi*h)
assert not any(N[i,j]for i in range(m-1)for j in range(i,m-1))
assert pi*C==C0*pi and C*J==J*C0 and J*pi*h==h
for j in range(7):
    assert C**j*lam==J*C0**j*pi*lam-2*v
    assert pi*M*C**j*lam==N*C0**j*pi*lam-2*pi*h
    assert pi*M*C**j*h==N*C0**j*pi*h
print("Pinned filtration and strict co-clock projected baseline, signed non-invariant seven-power replay")

s,t,r=S.symbols("s t r")
def eq(x,y=0):
    assert S.factor(x-y)==0, (x,y)
k=1/(3-2*s);rs=-2/(s*s*(3-2*s));u=k*(s-1)
eq(-2*u,s**2*rs/2+1)
eq(-2*u,s**3*rs/3+S.Rational(2,3))
Fs=-2*u-s**4*rs/4
F=S.Rational(1,2)+(Fs-S.Rational(1,2))*(t-1)/(s-1)
eq(F,-(s*t-3*s-t+4)/(2*(2*s-3)))
A=S.Matrix([[1,1],[-2,s*rs]])
eq(A.det(),-2*(s-1)*(2*s-1)/(s*(3-2*s)))
a,b=map(S.factor,A.inv()*S.Matrix([k*(t-1),t*t*r/2+1]))
eq(a+b,k*(t-1))
eq(-2*a+s*rs*b,t*t*r/2+1)
P=S.factor(-2*a+s*s*rs*b-t**3*r/3-S.Rational(2,3))
Q0=S.factor(-2*a+s**3*rs*b-t**4*r/4-F)
eq(P.diff(r)*Q0.subs(r,0)-Q0.diff(r)*P.subs(r,0),
   -t*t*(s-t)**2*(t-1)/(2*(2*s-3)*(2*s-1)))
eq(P.subs(t,0),2*s/(3*(2*s-3)))
eq(F.subs(s,S.Rational(1,2)),(5-t)/8)
a,b=S.Matrix([[1,1],[1,S.Rational(1,2)]]).inv()*S.Matrix([-S.Rational(1,2),-S.Rational(1,3)])
eq(-2*(a+b/4),S.Rational(1,2))
eq(F.subs({s:S.Rational(1,2),t:0}),S.Rational(5,8))
print("Exact third-rough determinant, regular zero coefficient, and singular zero incompatible quarter read")

nodes=list(map(Q,[-3,-1,0,2,3,4,7]))
den=[prod(u-v for v in nodes if u!=v)for u in nodes]
for d in range(7):
    assert sum(u**d/v for u,v in zip(nodes,den,strict=True))==int(d==6)
a,b,c=S.symbols("a b c")
K4=(1-t)*(1-a-t)*(1-b-t)*(1-c-t)
ps=S.cancel(K4/(1-t))
assert S.Poly(ps,t).degree()==3
test=S.expand(K4*t*t*ps)
assert S.Poly(test,t).degree()==9
eq(test,(1-t)*t*t*ps**2)
q=S.Symbol("u")*t+S.Symbol("v")
assert S.Poly(t*q*ps,t).degree()==5
print("Exact degree-five signed cardinal cutoff and degree-nine positive endpoint-weight test")
