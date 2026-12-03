"""Outward real stage-scale sign and independent positive Jacobi checks."""
from fractions import Fraction
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import os
from flint import arb,arb_poly,fmpq,ctx
import sympy as S

here=Path(__file__).resolve().parent
n="erk12-f11-movable-three-bad-two-mode-head"
p=here.parent/n
if not p.exists():p=Path(os.environ["RK_RESEARCH_DIR"])/n
m=(p/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()==(here/"prior.sha256").read_text().strip()
for line in m.decode().splitlines():
    h,f=line.split()
    assert sha256((p/f).read_bytes()).hexdigest()==h
spec=spec_from_file_location("real_three_bad_head",p/"head.py")
hd=module_from_spec(spec)
spec.loader.exec_module(hd)
X=hd.X
ctx.prec=1100
Z,O=arb(0),arb(1)

def rat(s):
    r=Fraction(str(s))
    return fmpq(r.numerator,r.denominator)
def ar(s):return arb(rat(s))
def ev(p,x):
    a=Z
    for v in reversed(p):a=a*x+v
    return a
def det(a,b):
    return a[0]*b[1]-a[1]*b[0]
def esign(x):
    assert 0 not in x,x
    return 1 if x>0 else -1

def audit(emit=False):
    F,x,y,sig,H,ACT,A0,D0,Qx,Qy=hd.build()
    root=ar(F.ext.as_expr()**2).sqrt()
    def embed(u):return ev([arb(a)for a in reversed(u.to_list())],root)
    y0=embed(y)
    sites=[embed(s)for _,i,s in ACT]
    M=[[embed(c)for c in a]for a,_,_ in ACT]
    js=[S.Poly(S.jacobi(j,1,1,2*X-1),X).monic()for j in (4,5,6)]
    def intq(f):
        return sum(c/S.Integer(i+1)for (i,),c in S.Poly(f,X).terms())
    for j,f in zip((4,5,6),js,strict=True):
        assert all(intq(f.as_expr()*X**(k+1)*(1-X))==0 for k in range(j))
    j4,j5,j6=[f.as_expr()for f in js]
    b5=intq(X*(1-X)*j5*j5)/intq(X*(1-X)*j4*j4)
    assert b5>0 and S.expand(j6-(X-S.Rational(1,2))*j5+b5*j4)==0
    J=[[ar(a)for a in reversed(f.all_coeffs())]for f in js]
    def polys(x):
        return [arb_poly([a*x**i for i,a in enumerate(f)])for f in J]
    JV=polys(y0)
    E=[[JV[0]*v[j]-JV[j]*v[0]for j in (1,2)]for v in map(polys,sites)]
    beta=[det(E[(i+1)%3],E[(i+2)%3])for i in range(3)]
    U=[sum((b*(a[j]/s)for b,a,s in zip(beta,M,sites,strict=True)),arb_poly())for j in range(2)]
    V=[sum((b*a[j]for b,a in zip(beta,M,strict=True)),arb_poly())for j in range(2)]
    H=det(U,V)
    l=rat("0.21102687793001010534259397568449")
    h=rat("0.21102687793001010534259397568451")
    raw_signs=(esign(H(arb(l))),esign(H(arb(h))))
    assert raw_signs[0]==-raw_signs[1]
    box=lambda l,h:arb((l+h)/2,(h-l)/2)
    s=esign(H.derivative()(box(l,h)))
    assert s==raw_signs[1]
    for b in beta:esign(b(box(l,h)))
    esign(JV[0](box(l,h)))
    i=max(range(2),key=lambda i:abs(float(U[i](box(l,h)).mid())))
    esign(U[i](box(l,h)))
    for _ in range(420):
        z=(h+l)/2
        if esign(H(arb(z)))==raw_signs[0]:l=z
        else:h=z
    rho=box(l,h)
    assert arb(h-l)<ar("1e-155")
    z=rho*V[i](rho)/U[i](rho)
    assert ar(".09059")<z<ar(".09061")
    c=[Z]+[rho*s for s in sites]+[rho*y0]
    assert all(Z<a<O for a in c[1:])
    assert all(0 not in a-b for i,a in enumerate(c)for b in c[:i])
    assert all(0 not in z-a for a in c+[O])
    truthful=rho*y0
    jy=ev(J[1],truthful)
    esign(jy)
    if emit:
        print("positive Jacobi J4,J5,J6 orthogonal over exact rationals; J6 recurrence checked")
        print("coupled scale signs",raw_signs,"derivative sign",s,"refined width < 1e-155")
        print("regular scale",rho.str(23),"all three dual entries live, both response modes present")
        print("second cofactor root",z.str(19),"distinct from all old sites and endpoint 1")
        print("J5 at the literal truthful nonzero site",jy.str(15),"separated from zero")
    return rho,z

if __name__=="__main__":
    audit(True)
