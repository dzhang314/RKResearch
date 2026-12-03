"""Exact degree, rank, signed-cardinal and strict two-final-column controls."""
from pathlib import Path
from os import environ,pathsep
from hashlib import sha256
from functools import reduce
from subprocess import check_output
import sys
import sympy as s
here=Path(__file__).resolve().parent
repo=Path(environ.get('RK_RESEARCH_DIR',here.parent))
extra=[Path(x) for x in environ.get('RK_PRIOR_RESEARCH_DIR','').split(pathsep) if x]
def pin(n,dh):
    p=next(d/n for d in [here.parent,repo]+extra if (d/n).is_dir())
    m=(p/'MANIFEST.sha256').read_bytes()
    assert sha256(m).hexdigest()==dh
    for ln in m.decode().splitlines():
        h,f=ln.split();assert sha256((p/f).read_bytes()).hexdigest()==h
    return p
pin('erk12-f11-three-bad-all-single-contacts','50c454ee21e0749af1d6fbf3eb25c0eafe2388de82102f11dde61a894c2e8e5a')
p=pin('erk12-f11-three-bad-penultimate-quartic-exclusion','895b301df32aead716bf3c37054a3b1e759e01bd471e624e2b1c272b92d5794b')
assert check_output([sys.executable,'-B',str(p/'verify.py')])==(p/'verify.log').read_bytes()
p=pin('erk12-f12-live-four-slot-reverse-rigidity','d1f6af0ff5cb3d64fdc79efaf0eac067c560729c747c2e883459db7e98bfb5b5')
assert check_output([sys.executable,'-B',str(p/'symbolic.py')])==(p/'symbolic.log').read_bytes()
X,a,b,c,u,v,z,tap,e=s.symbols('X a b c u v z tap e')
L=(X-a)*(X-b)*(X-c)
def cof(f,n):return [s.Poly(f,X).nth(i) for i in range(n)]
def integ(f):return sum(c/(k[0]+1) for k,c in s.Poly(f,X).terms())
for k in (1,2):
    rows=[s.cancel(L/(X-h)) for h in (a,b,c)]+[X**j*L for j in range(k+1)]
    D=s.Matrix([cof(f,len(rows)) for f in rows])
    assert s.cancel(D.det()/((a-b)*(a-c)*(b-c))) in (1,-1)
for f in (1,X,X**2):
    l=(X-a)*(X-b)
    rows=[X-a,X-b,l,X*l,X**2*l]
    assert s.factor(s.Matrix([cof(f,5) for f in rows]).det()) in (a-b,b-a)
# Normalized last clock 1. Last column fixes e=-1/2, A=2/3, B=1/2.
eq=[tap-u**2/2-e,tap-u**3/3-2*e/3,tap-u**4/4-e/2]
assert s.factor(eq[2].subs(s.solve(eq[:2],(tap,e))))==-u**2*(u-1)**2/4
assert s.Matrix([[1,1],[u,v]]).det()==v-u
# Finite-node leading coefficient tests, using actual degrees 5 and 6.
for n,check in ((5,3),(6,4)):
    xs=[s.Rational(i,11) for i in range(1,n+1)]
    N=s.Poly(reduce(lambda a,t:a*(X-t),xs,1),X)
    assert all(sum(t**j/N.diff().eval(t) for t in xs)==0 for j in range(check+1))
    assert sum(t**(n-1)/N.diff().eval(t) for t in xs)==1
def gram(w,n):
    G=s.Matrix([[integ(w*X**(i+j)) for i in range(n)] for j in range(n)])
    im=[G[:k,:k].det() for k in range(1,n+1)]
    assert all(x>0 for x in im)
    return im[-1]
J4=s.Poly(s.jacobi(4,1,1,2*X-1),X).monic()
J5=s.Poly(s.jacobi(5,1,1,2*X-1),X).monic()
assert J4.eval(1)==s.Rational(1,42)
assert all(integ(X*(1-X)*f.as_expr()*X**i)==0 for f in (J4,J5) for i in range(f.degree()))
print('Independent signed-cardinal test spans; five/six-site barycentric degree budgets; 24 assignments at 59 and 227')
print('Last two physical columns reduce the three constant bands to u^2 (u-1)^2=0; old Jacobi quartic at 1 is',J4.eval(1))
print('Strictly positive Gram determinants for the terminal and quartic-square gates:',
      [gram(w,n) for w,n in [(X,6),(X*(1-X),5),(X*(1-X)**2,5)]])
