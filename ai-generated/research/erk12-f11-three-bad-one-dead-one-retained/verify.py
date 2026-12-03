"""Four original marked degree budgets and exact exceptional-site controls."""
from pathlib import Path
from os import environ,pathsep
from hashlib import sha256
from functools import reduce
import sympy as s
here=Path(__file__).resolve().parent
repo=Path(environ.get('RK_RESEARCH_DIR',here.parent))
prior=[Path(z) for z in environ.get('RK_PRIOR_RESEARCH_DIR','').split(pathsep) if z]
for name,h in [
 ('erk12-f11-three-bad-two-old-contacts','c39789da9264c19610ea4e0ab6c4434f90851591f96f780ad341c8eb67e56c0a'),
 ('erk12-f11-three-bad-no-contact-one-dead-rigidity','3093a485049746a8321f6c944419a02fd44dc96b191ab8011ba6a8b9ca8c38f7'),
 ('erk12-f11-three-bad-penultimate-quartic-exclusion','895b301df32aead716bf3c37054a3b1e759e01bd471e624e2b1c272b92d5794b')]:
    p=next(root/name for root in [here.parent,repo]+prior if (root/name).is_dir())
    b=(p/'MANIFEST.sha256').read_bytes();assert sha256(b).hexdigest()==h
    for line in b.decode().splitlines():
        d,f=line.split();assert sha256((p/f).read_bytes()).hexdigest()==d
X,r,a,b,c,y=s.symbols('X r a b c y')
L=(X-a)*(X-b)*(X-c);K=X*(X-y)*L
table=[]
for truth in (False,True):
    for dead_retained in (True,False):
        m=7 if dead_retained else 6
        d=7-m
        h=3+int(truth);ls=3+int(truth and not dead_retained)
        qdeg=m-1-max(0,5-d-h)
        pdeg=m-7+h
        orth=m-2-pdeg
        assert qdeg==(5 if truth else 4)
        assert orth==(1 if truth else 2)
        if truth:
            for R in (0,y):
                F=(X-R)*L
                for t in (a,b,c):
                    assert s.cancel(s.diff(F,X).subs(X,t)/s.diff(K,X).subs(X,t)-(t-R)/(t*(t-y)))==0
        else:
            for t in (a,b):
                assert s.cancel(s.diff(L,X).subs(X,t)/s.diff(K,X).subs(X,t)-1/(t*(t-y)))==0
        table.append((truth,dead_retained,m,qdeg,pdeg,orth))
print('Four exact first-adjoint degree signatures (truthful, dead retained, live offsite, Q, P*, moment index):',table)
for n,q in ((5,3),(6,4)):
    ts=[s.Rational(i,9) for i in range(1,n+1)]
    B=s.Poly(reduce(lambda a,t:a*(X-t),ts,1),X)
    assert all(sum(t**j/B.diff().eval(t) for t in ts)==0 for j in range(q+1))
p0,p1,z=s.symbols('p0 p1 z')
assert s.cancel((p0+p1*X).subs(p0,-p1*z)/(X-z))==p1
print('Dead nodal cancellation and signed five/six-point degree tests checked exactly')
