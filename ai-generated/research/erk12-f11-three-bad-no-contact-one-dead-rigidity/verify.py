"""Exact symbolic third-slot/second-slot weighted determinant and final degree gates."""
from hashlib import sha256
from pathlib import Path
from os import environ
import sympy as s
from subprocess import check_output
from functools import reduce
import sys
here=Path(__file__).resolve().parent
repo=Path(environ.get('RK_RESEARCH_DIR',here.parent))
p=repo/'erk12-f12-live-four-slot-reverse-rigidity'
m=(p/'MANIFEST.sha256').read_bytes()
assert sha256(m).hexdigest()=='d1f6af0ff5cb3d64fdc79efaf0eac067c560729c747c2e883459db7e98bfb5b5'
for line in m.decode().splitlines():
    d,f=line.split();assert sha256((p/f).read_bytes()).hexdigest()==d
assert check_output([sys.executable,'-B',str(p/'symbolic.py')])==(p/'symbolic.log').read_bytes()
X,u,w,b=s.symbols('X u w b')
fac=s.factor
a=-s.Rational(1,2)-b
def interp(pts,vals):
    return fac(sum(v*s.prod((X-h)/(r-h) for h in pts if h!=r) for r,v in zip(pts,vals,strict=True)))
P=a/2+b*X/3
L=interp([1,u],[P.subs(X,1)/(a+b),u*P.subs(X,u)/(a+b*u)])
K=b*a**2/(3*(a+b*u))
assert fac(X*P-(a+b*X)*L-K*(X-1)*(X-u))==0
pw=P.subs(X,w);lw=L.subs(X,w)
zeta=lw/K
p1=(u+zeta*a)/2+(-1-u+zeta*b)*X/3+X**2/4
p2=w*a/2+(w*b-a)*X/3-b*X**2/4
# All three interpolation formulas already use the finite reciprocal response.
# The weighted ratio at w is lw/pw and remains valid even when lambda_w=0.
def getq(f):
    return interp([1,u,w],[2*f.subs(X,1),-u*f.subs(X,u)/(a+b*u),
                           -lw*f.subs(X,w)/pw])
assert fac((p1*getq(p2)-p2*getq(p1))-a*(X-1)*(X-u)*(X-w)**2/(24*pw))==0
print('Weighted third-slot determinant uses the finite ratio lambda_w*w^2/eta_w = ell(w)/P(w); no dead weight division')
# Dead second slot, with following true live clock normalized to one.
ew=(u-1)*w**2*(2*w-3)/(2*(u-w))
aa=fac((ew*(w-u)+(1-u)*w/2)/(w*(1-w)))
assert fac(aa-(u-1)*(2*w-1)/2)==0
p1=-w/2+(1+w)*X/3-X**2/4
p2=(1-u)/4-aa/2+aa*X/3
def getq(f):
    return interp([1,u,w],[2*f.subs(X,1),0,-w**2*f.subs(X,w)/ew])
assert fac(p1*getq(p2)-p2*getq(p1)+(u-X)*(w-X)**2*(X-1)/(4*(2*w-3)))==0
assert s.Poly(X-s.Rational(3,2),X).gcd(s.Poly(X**2-2,X)).degree()==0
print('Dead second-slot determinant and nonzero third response checked exactly')
A,B,C=s.symbols('A B C');L=(X-A)*(X-B)*(X-C)
r=[s.cancel(L/(X-a0)) for a0 in (A,B,C)]+[L,X*L]
W=s.Matrix([[s.Poly(f,X).nth(i) for i in range(5)] for f in r])
assert s.cancel(W.det()/((A-B)*(A-C)*(B-C))) in (1,-1)
for n in (6,7):
    nodes=[s.Rational(i,11) for i in range(1,n+1)]
    Q=s.Poly(reduce(lambda a,t:a*(X-t),nodes,1),X)
    for k in range(n-1):assert sum(t**k/Q.diff().eval(t) for t in nodes)==0
def I(f):return sum(v/(j[0]+1) for j,v in s.Poly(f,X).terms())
for ell in (1,2):
    M=s.Matrix([[I(X*(1-X)**ell*X**(i+j)) for j in range(5)]for i in range(5)])
    assert all(M[:k,:k].det()>0 for k in range(1,6))
print('Generic cardinal rank, live six/seven-node top-degree exclusions and positive quartic-square Gram checked')
