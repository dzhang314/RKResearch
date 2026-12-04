from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from os import environ
from pathlib import Path
from runpy import run_path
from fractions import Fraction
from math import prod
from functools import lru_cache
import sympy as S
from flint import arb_mat as M

root=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parents[1]))
def packet(name,h,replay=True):
    p=root/name
    assert sha256((p/"SHA256SUMS").read_bytes()).hexdigest()==h
    for line in (p/"SHA256SUMS").read_text().splitlines():
        h1,f=line.split(maxsplit=1)
        assert sha256((p/f).read_bytes()).hexdigest()==h1
    if replay:
        buf=StringIO()
        with redirect_stdout(buf):
            D=run_path(str(p/"replay.py"))
        assert buf.getvalue()==(p/"expected.txt").read_text()
        return D
packet("dirk14-degree-nine-singular-third-site-exclusion","279cf4982becc18fc73d231db0ac9637dcfefce03c8dcc78a4ab1e72f44dc95f")
packet("dirk14-degree-nine-rank-six-ninth-hermite-obstruction","1a3537f9f98e17b789e0feb4da457ea5143f1de88163d136745d7afdd5be359f",False)
D=packet("dirk14-degree-nine-complete-nonaliased-ninth-pilots","1e9bd5d325bcb4ddd5f67899ad8702e1a58b4f0df31e448f01c484457b64c20c")

x,r,a,s=S.symbols("x r a s")
QQ=S.Rational
Q=x*(x-1)*(5*x*x-5*x+1)
Q1=x*(x-1)*(14*x**3-21*x*x+9*x-1)
U0=x*(x-1)*(2*x-1)
I=lambda f:S.integrate(f,(x,0,x))
H=lambda f,rr:S.integrate(S.div(f-f.subs(x,rr),x-rr,x)[0],(x,0,1))
eq=lambda u,v:S.cancel(u-v)==0
g=1-27*s+225*s**2-825*s**3+1485*s**4-1287*s**5+429*s**6
j=x*g.subs(s,s*x)
B=x**2*(x-1)**2
w=S.factor((I(Q)*Q1-I(Q1)*Q)/B**2)
assert eq(w,(7*(2*x-1)**2+1)/12)
z=S.factor(I(Q).subs(x,r)*H(Q,r)-Q.subs(x,r)*H(I(Q),r))
assert eq(z,r*(r-1)/120)
print("Zero beta commutator: scaled Wronskian [7(2x-1)^2+1]/12 is positive. Proper-pole quartic divided-difference determinant is r(r-1)/120.")
for rr in (0,1):
    def phi(f,m=a):
        return S.factor(m*S.diff(f,x).subs(x,rr)-H(f,rr))
    def F(f):
        return phi(f,QQ(1,30))
    compatibility=S.factor(phi(Q)*phi(I(Q1))-phi(Q1)*phi(I(Q)))
    assert eq(compatibility,-(30*a-1)/5400) and F(Q)!=0
    U=S.factor((U0-Q*F(U0)/F(Q))/S.integrate(x*U0,(x,0,1)))
    P=S.factor(Q1-Q*F(Q1)/F(Q))
    sigma=F(I(Q))/F(Q)
    k=F(Q1)/F(Q)
    g3=F(I(U))
    sign=1-2*rr
    assert (sigma,k,g3)==(sign*QQ(1,6),-sign*QQ(1,3),sign*QQ(7,6))
    eu=S.cancel(I(U)/B);ep=S.cancel(I(P)/B)
    qc=7*x*x-(6+2*rr)*x+(1+rr)
    assert eq(ep,qc/3) and eq(eu,-10*sign*(16*x-(5+6*rr)))
    assert S.gcd(eu,ep)==1
    # A candidate singular site solves both qc=0 and F(j) I(U)=g3 j.
    eqn=S.factor(F(j)*I(U)-g3*j)
    res=S.resultant(qc,eqn,x)
    assert res and S.gcd(res,g)==1
    print(f"Anchor r={rr}: derivative coefficient 1/30, diagonal {sigma}, primitive-Jacobi coupling {g3}; no off-root scale or first double-equality site.")

# Real physical dirty pilot, independently reconstructed by the pinned first-nine replay.
bb,Z,O,nz,dot,tree,tr,lam=[D[k]for k in ("bb","Z","O","nz","dot","tree","tr","s")]
A=[[v/lam for v in q]for q in D["A"]]
cc=[v/lam for v in D["cc"]]
r=cc[8]
def close(y):
    assert 0 in y and abs(y).upper()<bb("1e-23"),y
def vc(k):
    return [t**k for t in cc]
def apply(f):
    return [dot(q,f) for q in A]
h=[v-z**3/3 for z,v in zip(cc,apply(vc(2)))]
b=list(D["bank"]["ww"])+[Z,Z]
bc=[t*w for t,w in zip(cc,b)]
d=[t**3*y for t,y in zip(cc,h)]
D1=nz(dot(bc,d))
assert abs(h[8]).lower()>bb(".01")
F=[-b[i]/nz(cc[i]-r) for i in range(7)]+[Z]
F += [-dot(F,h[:8])/nz(h[8])]
nz(F[8]);alpha=sum(F,Z);sigma=A[8][8]
base=[[O]+[Z]*8,[Z]*7+[O,Z],b,bc]
for i in range(9):
    close(F[i]*(cc[i]-r)+b[i])
close(dot(F,d));close(dot(F,[t*y for t,y in zip(cc,d)]))
for k in range(8):
    close(dot(F,vc(k))-alpha*r**k+sum((r**i/(k-i)for i in range(k)),Z))
ff=[dot(F,vc(k))for k in range(6)]
L=M([[dot(q,vc(k))for q in base]for k in range(4)])
g0=[y[0]for y in L.solve(M([[ff[k+1]/(k+1)-sigma*ff[k]]for k in range(4)])).tolist()]
for i in range(9):
    ei=[O if i==m else Z for m in range(9)]
    close(dot(F,apply(ei))-sigma*F[i]-dot(g0,[q[i]for q in base]))
@lru_cache(None)
def weights(t):
    if not t:return [O]*9
    return [prod(q,start=O)for q in zip(*(apply(weights(b))for b in t),strict=True)]
count=0
for n in range(1,8):
    for t in tree["trees"](n):
        z=bb(Fraction(n,tree["den"](t)))
        df=[y-z*k**(n-1)for y,k in zip(weights(t),cc)]
        close(dot(F,df));count+=1
assert count==85
assert abs(dot(F,[t*(t-1)*(5*t*t-5*t+1)for t in cc])).lower()>bb(".0001")
print("Original dirty-pilot check: nonzero cubic stage defect; all 85 physical profiles, both commutators on every coordinate, the contrast on scalar powers through seven, and the nonzero quartic decoder gate.")
print("Cap applies to arbitrary ninth row over the specified endpoint core and measured chronology; no general 20-stage DIRK exclusion.")
