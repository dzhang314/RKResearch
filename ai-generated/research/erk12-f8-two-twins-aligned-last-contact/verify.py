"""Independent exact signed exterior fixture for the eight-coordinate moment inverse."""
import sympy as S
from math import prod
from hashlib import sha256
from pathlib import Path
import os,runpy
x,t,s,y=S.symbols("x t s y")
K=lambda x:x*(x-1)
J=lambda u,z:S.integrate(S.expand(u),(z,0,1))
G=lambda z:132*z**5-330*z**4+300*z**3-120*z**2+20*z-1
T=list(map(S.Rational,("5/8","4/5","10/11","4","3/8","1/5","1/11","-3")))
T10=[*T,S.Integer(0),S.Integer(1)]
N=S.expand(prod(t-u for u in T10))
assert J(N,t)==J(t*N,t)==0
g=[J(S.div(N,t-u,t)[0],t)for u in T10]
wt=[a/prod(u-v for j,v in enumerate(T10)if j!=i)for i,(u,a) in enumerate(zip(T10,g))]
assert all(wt) and min(wt)<0<max(wt)
assert all(sum(w*u**k for w,u in zip(wt,T10))==S.Rational(1,k+1)for k in range(12))
for p in (S.Rational(5,8),S.Integer(-3)):
    Y=(1-x)/p
    y0=[u/p for u in T]
    M=S.Matrix([[v**j for v in y0]for j in range(1,6)]
             +[[v**j/a for v,a in zip(y0,g)]for j in range(3)])
    assert M.det()!=0
    for j in range(5):
        d=[a*u**j/prod(u-v for v in y0 if u!=v)for a,u in zip(g,y0)]
        assert list(M*S.Matrix(d))==[p**7*J(K(x)*Y**(k+j),x) for k in range(1,6)]+[0]*3
    for k in range(4):
        h=K(x)*x**k
        I=S.integrate(h,x)
        Q=S.expand(I-x*G(x)*I.subs(x,1))
        q=[Q.subs(x,1-u)*a for u,a in zip(T,wt)]
        expected=[J(I*Y**j,x)for j in range(1,6)]+[0]*3
        assert list(M*S.Matrix(q))==expected
print("exact ten-node signed exterior quadrature, two real scales of different sign")
print("actual 8x8 high rank; 10 rational Gram trace and 8 lambda Q basis comparisons")

P=y*(y-1)*(y-s)
I=S.integrate(P,y)
V=S.integrate(I,y)
U=(y-t)*P
assert S.expand(S.integrate(U,y)-((y-t)*I-V))==0
assert S.expand(S.integrate(K(x)*(x-S.Rational(1,2)),x)-K(x)**2/4)==0
print("true rank-one early primitive identity and independent full-forward-rank nonzero contact")

root=Path(os.environ.get("RK_JACOBI_CONTACT",str(Path(__file__).resolve().parent.parent/"erk12-f8-shifted-cubic-jacobi-last-contact")))
f=root/"resultants.py"
assert sha256(f.read_bytes()).hexdigest()=="a82fda76adf967b5fb3ebbb20df713c00d6495d866d56e86b0ed78673e209d83"
runpy.run_path(f)
