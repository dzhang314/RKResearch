from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from os import environ
from pathlib import Path
from runpy import run_path
import sympy as S
from flint import nmod_poly as N, nmod_mat as M

here = Path(__file__).resolve().parent
prev = Path(environ.get("RK_RESEARCH_DIR",here.parent))/"dirk14-degree-nine-singular-first-site-decic"
assert sha256((prev/"SHA256SUMS").read_bytes()).hexdigest()=="123919121553793e665b753cb01a9a5b37af240b4b738bcd9d1b63b851d8e0d8"
for line in (prev/"SHA256SUMS").read_text().splitlines():
    h,f = line.split(maxsplit=1)
    assert sha256((prev/f).read_bytes()).hexdigest()==h
buf = StringIO()
with redirect_stdout(buf):
    dec = run_path(str(prev/"replay.py"))
assert buf.getvalue()==(prev/"expected.txt").read_text()
terms = S.Poly(dec["f"],dec["u"],dec["s"]).terms()
gg = [1,-27,225,-825,1485,-1287,429]

def reduced(p,s):
    scale = N(gg,p)
    assert not scale(s) and scale.derivative()(s)
    d = [0]*11
    for (i,j),a in terms:
        d[i] = (d[i]+int(a)*pow(s,j,p))%p
    f = N(d,p)
    assert f.degree()==10 and f.gcd(f.derivative()).degree()==0
    return f

def irreducible(f,p,n):
    x = N([0,1],p)
    assert f.degree()==n and pow(x,p**n,f)==x%f
    for q in S.factorint(n):
        assert f.gcd(pow(x,p**(n//q),f)-x).degree()==0

def operators(p,s,u):
    d = reduced(p,s)
    assert not d(u) and d.derivative()(u)
    x = N([0,1],p)
    inv = lambda a: pow(int(a)%p,-1,p)
    def I(f):
        return N([0]+[int(f[k])*inv(k+1)%p for k in range(f.degree()+1)],p)
    r = u*(7*u-4)*(7*u*u-6*u+1)*inv(2*(2*u-1)*(14*u*u-14*u+3))%p
    j = x*N([v*pow(s,i,p) for i,v in enumerate(gg)],p)
    h = x*N([v*pow(s,i,p) for i,v in enumerate([1,-20,120,-300,330,-132])],p)
    Q = x*(x-1)*(5*x*x-5*x+1)
    Q1 = x*(x-1)*(14*x**3-21*x*x+9*x-1)
    P = Q1-Q*(int(I(Q1)(u))*inv(I(Q)(u))%p)
    E = I(P)
    def hilb(f):
        a,b = divmod(f-int(f(r)),x-r)
        assert not b
        return int(I(a)(1))
    alpha = hilb(P)*inv(P(r))%p
    phi = lambda f: (alpha*int(f(r))-hilb(f))%p
    A = x*(x-1)*(2*x-1)
    A *= inv(I(x*A)(1))
    U = A-Q*(phi(A)*inv(phi(Q))%p)
    eta = int(I(U)(u))*inv(j(u))%p
    assert (phi(j)*eta-phi(I(U)))%p==0 and not E(u) and P(u)
    D = E+(x-u)*P
    raw = D*(I(U)-eta*j)-E**2*(int(U(u))*inv(P(u))%p)-(x-u)*E*U
    seven,rem = divmod(raw,(x*(x-1)*(x-u))**2)
    assert not rem and seven.degree()==7
    return seven,r,h,j,phi,I

p,s = 577,549
irreducible(reduced(p,s),p,10)
print("Decic irreducible over Q(s): simple scale lift and irreducible degree 10 at p=577, s=549.")
p,s,u = 541,391,116
seven,*_ = operators(p,s,u)
irreducible(seven,p,7)
print("Septic irreducible over Q(s,u): simple tower lift and irreducible degree 7 at p=541, s=391, u=116.")

def third(p,s,u,v):
    seven,r,h,j,phi,I = operators(p,s,u)
    assert not seven(v) and seven.derivative()(v)
    x = N([0,1],p)
    B = x*(x-1)*(x-u)*(x-v)
    vals = [1,u,v]
    assert len(set(vals+[0]))==4
    assert h(1) and j(u) and j(v) and not j(1)
    inv = lambda a: pow(int(a)%p,-1,p)
    Cs = [phi(B*x**k)*inv(phi(B))%p for k in (1,2,3)]
    base = [h,j,x*j]
    Z = M([[f(t) for f in base]for t in vals],p)
    assert Z.det()
    Qs = []
    for k,ck in enumerate(Cs,1):
        U = B*(x**k-ck)
        assert not phi(U)
        V = I(U)
        coeff = Z.solve(M([[V(t)]for t in vals],p)).entries()
        interpolant = sum((f*int(a)for f,a in zip(base,coeff)),N([],p))
        q,rem = divmod(V-interpolant,B)
        assert not rem and q.degree()<=4
        Qs.append(q)
    cross = [Qs[0]*(x**k-Cs[k-1])-Qs[k-1]*(x-Cs[0])for k in (2,3)]
    a,b = cross
    assert a.degree()==6 and b.degree()==7 and a.gcd(b).degree()==0
    # Determinant of the linear map (l,r) -> l*a+r*b with deg l<7,deg r<6.
    rows = [[(f*x**k)[i] for i in range(13)] for f,n in ((a,7),(b,6))for k in range(n)]
    res = int(M(rows,p).det())
    assert res
    print(f"p={p} (s,u,v)=({s},{u},{v}): nonsingular value matrix, phi(B)={phi(B)}; third-site degrees 6,7; resultant determinant {res}.")

for sample in ((541,391,352,414),(571,324,328,292),(577,29,41,552)):
    third(*sample)
print("No third distinct proper site on the double-amplitude-equality branch. Combined with the full-trace obstruction: at most three in the covered endpoint-pilot chart.")
