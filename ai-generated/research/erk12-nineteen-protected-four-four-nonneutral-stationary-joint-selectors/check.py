"""Exact symbolic paired moments and 20 characteristic-zero endpoint matrices."""
from itertools import permutations
from pathlib import Path
import sys
from sympy import Matrix, integrate, symbols, factor
sys.path.insert(0, str(Path(__file__).resolve().parents[1] /
        'erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete'))
from lobatto import K, roots, monic, ev, J

y,u,v=symbols("y u v")
H=y*(y-u)*(y-v)
D=factor(Matrix([[integrate(y**k*H,(y,0,end)) for end in (u,v)]
                 for k in (0,1)]).det())
assert factor(D-u**3*v**3*(u-v)**3/120)==0
print("PASS formal two-interval moment determinant = u^3 v^3 (u-v)^3 / 120.")

for later, earlier in permutations(range(5),2):
    u=1-roots[later]; v=1-roots[earlier]
    p=monic(1-r for n,r in enumerate(roots) if n not in (later,earlier))
    p0,pu=p[0],ev(p,u)
    assert p0 and pu and u and v and u!=v
    DA=J([K(0)]+p,v)/(u*pu); D0=(J(p,v)-DA*pu)/p0
    assert DA
    m=[v**(k+1)/(k+1)-DA*u**k-(D0 if k==0 else 0) for k in range(5)]
    assert not sum(c*d for c,d in zip(p,m))
    assert not sum(c*d for c,d in zip(p,m[1:]))
    row=[p0*u**k-(pu if k==0 else 0) for k in range(3)]
    det=sum(m[j]*(m[1+(j+1)%3]*row[(j+2)%3]-
                   m[1+(j+2)%3]*row[(j+1)%3]) for j in range(3))
    assert det
    print(f"PASS later={later} earlier={earlier}: nonzero endpoint mass and rank three on quadratics.")
print("PASS all 20 ordered fixed pairs; j0=13, j=14 excluded.")
