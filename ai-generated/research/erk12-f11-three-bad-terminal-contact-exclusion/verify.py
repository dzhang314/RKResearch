"""Exact rank, degree, positivity and prerequisite checks for the terminal dispatch."""
from pathlib import Path
from os import environ
from hashlib import sha256
import sympy as s
here=Path(__file__).resolve().parent
repo=Path(environ.get('RK_RESEARCH_DIR',here.parent))
def pin(n,d):
    p=here.parent/n
    if not p.is_dir():p=repo/n
    m=(p/'MANIFEST.sha256').read_bytes();assert sha256(m).hexdigest()==d
    for l in m.decode().splitlines():
        h,f=l.split();assert sha256((p/f).read_bytes()).hexdigest()==h
pin('erk12-f11-three-bad-retained-live-closure','86b838ef9c862b24be4965769b9a98e070b6427f87d110a634a1f9adf7b58dac')
pin('erk12-f11-three-bad-penultimate-quartic-exclusion','895b301df32aead716bf3c37054a3b1e759e01bd471e624e2b1c272b92d5794b')
a,b,z,X=s.symbols('a b z X')
L=(X-a)*(X-b)*(X-z)
def coeff(poly,n):return [s.Poly(poly,X).nth(j) for j in range(n)]
m6=s.Matrix([coeff(f,6) for f in ((X-b)*(X-z),(X-a)*(X-z),(X-a)*(X-b),L,X*L,X**2*L)])
assert s.cancel(m6.det()/((a-b)*(a-z)*(b-z))) in (-1,1)
m5=s.Matrix([coeff(f,5) for f in ((X-b),(X-a),(X-a)*(X-b),X*(X-a)*(X-b),X**2*(X-a)*(X-b))])
assert s.factor(m5.det()) in (a-b,b-a)
def integ(h):return sum(v/(i[0]+1) for i,v in s.Poly(h,X).terms())
def positive(w,n):
    H=s.Matrix([[integ(w*X**(i+j)) for j in range(n)] for i in range(n)])
    return [s.factor(H[:i,:i].det()) for i in range(1,n+1)]
assert all(d>0 for d in positive(X,6))
for ell in (1,2):
    determinants=positive(X*(1-X)**(ell+1),4)
    assert all(d>0 for d in determinants)
    print('terminal z=1, ell',ell,'four strictly positive scalar Gram minors:',determinants)
print('general six and five test ranks certified by symbolic Vandermonde factors; degree-five positivity for z != 1')
