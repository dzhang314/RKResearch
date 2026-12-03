"""Noncommon retained-bad determinants and the exact one-site quotient."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from os import environ
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import sympy as S

here=Path(__file__).resolve().parent
name="erk12-f11-five-eval-one-retained-contact-dispatch"
p=here.parent/name
if not p.exists():
    p=Path(environ["RK_RESEARCH_DIR"])/name
m=(p/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()==(here/"dispatch.sha256").read_text().strip()
for line in m.decode().splitlines():
    h,n=line.split()
    assert sha256((p/n).read_bytes()).hexdigest()==h
sp=spec_from_file_location("dispatch",p/"verify.py")
w=module_from_spec(sp)
with redirect_stdout(StringIO()):
    sp.loader.exec_module(w)
v=w.v
v.tighten_other_head()
incidence=[("-","-"),("-","+"),("+","-"),("+","-")]
active=[("+","+")]*4
# Same original D_t and D_K, and the two smaller companion minors
# that certify a nonzero retained actuator in the surviving chart.
def double_root_det(c,idx,mark):
    from flint import arb_poly
    from itertools import permutations
    from math import prod
    fac=[[arb_poly([0]),arb_poly([1])],[arb_poly([-1]),arb_poly([1])]]
    fac.extend([arb_poly([0,-c[j]]),arb_poly([1])]for j in (idx,idx,9,10))
    pp=v.prod_poly(fac)
    m=[sum((a*(v.O/(i+j+1)) for j,a in enumerate(pp)),arb_poly())
       for i in range(5+mark)]
    p=arb_poly()
    for P in permutations(range(3)):
        sign=(-1)**sum(P[i]>P[j]for j in range(3)for i in range(j))
        p+=sign*prod((m[i+j+mark]for i,j in enumerate(P)),start=arb_poly([1]))
    assert p.degree()==12 and 0 not in p[12]
    return p*(v.O/p[12])

for k,(i,g) in enumerate(((0,-1),(0,1),(1,-1),(1,1))):
    A,D,c=v.head(i,g)
    K=w.k5_det(c)
    for h,r in enumerate((7,8)):
        D=v.moment_det([c[r],c[9],c[10]],-1)
        R=v.resultant(K,D)
        R2=v.resultant(double_root_det(c,r,0),double_root_det(c,r,1))
        assert R==incidence[k][h] and R2==active[k][h]
        print(f"head {i},{g} retained bad {r}: K/marked resultant {R}; double-root resultant {R2}")

# The physical pure and transport identities imply zero separately,
# without dividing by the actuator or either actual transported value.
a,m,d,N,U=S.symbols("a m d N U")
P=a*m*N*U
Q=a*d*N*U
assert S.cancel(P*d/m-Q)==0
assert (P*d/m-Q).subs(U,0)==0

# In the Bezout formula the nonzero denominators are only the genuine
# quadrature normalizer I and the distinct nodal factor N.
p,P,Q,N,I,L=S.symbols("p P Q N I L")
assert S.cancel((P*p/I-Q).subs(p,(Q*I-N*L)/P)+N*L/I)==0
assert S.expand((p*P-Q*I).subs(p*P,Q*I-N*L)+N*L)==0
print("direct retained pure and paired reads force zero; exact Bezout gives the opposite guarded residual")
