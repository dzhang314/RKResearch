"""Algebraic controls for the full single-old-contact dispatch, including truthful r=0,y."""
from pathlib import Path
from os import environ
from hashlib import sha256
import sympy as s
here=Path(__file__).resolve().parent
repo=Path(environ.get('RK_RESEARCH_DIR',here.parent))
for n,dh in [
  ('erk12-f11-three-bad-retained-gaussian-inlet','df818adccf823a33c5406da48e316a7a04b4ffcc2498efd6579a0c238e969d88'),
  ('erk12-f11-three-bad-retained-live-closure','86b838ef9c862b24be4965769b9a98e070b6427f87d110a634a1f9adf7b58dac'),
  ('erk12-f11-three-bad-penultimate-quartic-exclusion','895b301df32aead716bf3c37054a3b1e759e01bd471e624e2b1c272b92d5794b'),
  ('erk12-f11-three-bad-terminal-contact-exclusion','49f328ec606a00a439ef63048540f493b43609a0f020aa531c6517fff52a826f')]:
    p=here.parent/n
    if not p.is_dir():p=repo/n
    m=(p/'MANIFEST.sha256').read_bytes();assert sha256(m).hexdigest()==dh
    for line in m.decode().splitlines():
        h,f=line.split();assert sha256((p/f).read_bytes()).hexdigest()==h
X,a,b,c,y=s.symbols('X a b c y')
K2=X*(X-y);L=(X-a)*(X-b)*(X-c);K=K2*L
def coeff(f,n):return [s.Poly(f,X).nth(i) for i in range(n)]
def integ(f):return sum(val/(deg[0]+1) for deg,val in s.Poly(f,X).terms())
# The independent bad-site cardinal reads and two integrated top coefficients.
M=s.Matrix([coeff(f,5) for f in ((X-b)*(X-c),(X-a)*(X-c),(X-a)*(X-b),L,X*L)])
assert s.cancel(M.det()/((b-a)*(c-a)*(c-b))) in (1,-1)
for r in [0,y]:
    K1=s.cancel(K2/(X-r));RR=(X-r)*L
    for t in (a,b,c):
        assert s.cancel(s.diff(RR,X).subs(X,t)/s.diff(K,X).subs(X,t)-1/K1.subs(X,t))==0
def gram(w,n):
    H=s.Matrix([[integ(w*X**(i+j)) for j in range(n)] for i in range(n)])
    ds=[H[:j,:j].det() for j in range(1,n+1)]
    assert all(d>0 for d in ds)
    return ds
print('truthful source cardinal rank and marked coefficients for r=0,y checked symbolically')
for e in (1,2):
    out=gram(X*(1-X)**e,5)
    print('interior quartic-square degree',5+4+e,'positive Gram determinant',out[-1])
print('terminal own-site R square uses X*(1-X)^2; no actuator assumption at y=1')
