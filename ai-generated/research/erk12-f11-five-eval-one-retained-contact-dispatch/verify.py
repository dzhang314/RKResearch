"""Exact retained contact dispatch: old scale determinants and interpolation."""
from fractions import Fraction as F
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from math import prod
from os import environ
from pathlib import Path
import sympy as S
from flint import arb_poly

here=Path(__file__).resolve().parent
name="erk12-f11-five-eval-distinct-live-order12-veto"
old=here.parent/name
if not old.exists():
    old=Path(environ["RK_RESEARCH_DIR"])/name
m=(old/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()==(here/"prior.sha256").read_text().strip()
for line in m.decode().splitlines():
    h,n=line.split()
    assert sha256((old/n).read_bytes()).hexdigest()==h
sp=spec_from_file_location("previous",old/"verify.py")
v=module_from_spec(sp)
sp.loader.exec_module(v)

X,Y=S.symbols("X Y")
Ms=S.symbols("m0:8")
ns=S.symbols("n0:7")+(S.Integer(1),)
N=sum(c*X**j for j,c in enumerate(ns))
for d in (2,3,4):
    qs=S.symbols("q0:"+str(d+1))
    Q=sum(c*X**i for i,c in enumerate(qs))
    G=S.Poly(S.cancel((Q.subs(X,Y)*N-Q*N.subs(X,Y))/(X-Y)),X,Y)
    B=S.Poly(sum(c*Ms[i]*Y**k for (i,k),c in G.terms()),Y)
    assert B.degree()<=6
    moment=lambda k:sum(c*Ms[k+i] for i,c in enumerate(qs))
    assert S.expand(B.nth(d)-sum(ns[j]*moment(j-d-1)
                               for j in range(d+1,8)))==0
print("exact seven-site integrated Bezout coefficient identity at degrees 2, 3, 4")

nodes=list(map(F,("-2/3","-1/3","1/6","2/7","7/11","8/9","1")))
r,s=F(13,17),F(2,5)
N=lambda z:prod(z-u for u in nodes)
d=[prod(x-y for y in nodes if x!=y) for x in nodes]
for drop in (0,1):
    Q=lambda z:(z*z-F(3,4)*z+F(7,5))*(z-r if drop else 1)
    live=[Q(x)/((x-r)*a) for x,a in zip(nodes,d,strict=True)]
    mr=-sum(live)
    assert mr==Q(r)/N(r)
    assert sum(a/(x-s) for x,a in zip(nodes,live,strict=True))+mr/(r-s)==-Q(s)/((s-r)*N(s))
    assert (not mr)==bool(drop)
print("original unpooled retained-contact transport and full zero-mark sum, including zero product")

def k5_det(c):
    fac=[[arb_poly([0]),arb_poly([1])]]
    fac.extend([arb_poly([0,-c[j]]),arb_poly([1])]for j in (7,8,9,10))
    pp=v.prod_poly(fac)
    m=[sum((a*(v.O/(i+j+1)) for j,a in enumerate(pp)),arb_poly())
       for i in range(7)]
    p=v.det_poly([[m[i+j]for j in range(4)]for i in range(4)])
    assert p.degree()==16 and 0 not in p[16]
    return p*(v.O/p[16])

if __name__=="__main__":
    v.tighten_other_head()

fixed=[(("+","+"),("-","+")),(("+","+"),("+","+")),
       (("+","+"),("+","+")),(("+","+"),("+","+"))]
if __name__=="__main__":
    for k,(i,branch) in enumerate(((0,-1),(0,1),(1,-1),(1,1))):
        A,D,c=v.head(i,branch)
        K=k5_det(c)
        for h,r in enumerate((7,8)):
            W=v.moment_det([c[r],c[9],c[10]],-1)
            rho=v.O/c[r]
            assert 0 not in c[r] and 0 not in rho
            signs=tuple("+" if a>0 else "-" for a in (K(rho),W(rho)) if 0 not in a)
            assert signs==fixed[k][h]
            print(f"head {i},{branch} physical bad contact {r}: unit fixed signs {signs}")
