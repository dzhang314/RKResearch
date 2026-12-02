"""Exact algebraic clock definition, verified isolators, and literal strict F11."""
from hashlib import sha256
import json
from os import environ
from pathlib import Path
import sympy as S
from sympy.polys.fields import field
from sympy.polys.rings import ring
from flint import arb, fmpq, ctx

P = Path(__file__).resolve().parent
RESEARCH = Path(environ.get("RK_RESEARCH_DIR", P.parent))
OPENING = RESEARCH / "erk11-fourteen-joint-positive-shifts" / "opening.json"
SOURCE = "cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
ctx.prec = 800
F, t = field("T", S.QQ)
R, X = ring("X", F)
T = S.Symbol("T")
q = X**2 * (X - 1)**2
g = [(q * X**i).diff(X) for i in range(3)]
vfactor = 12*t*t - 45*t + 40
a = vfactor/(15*(t-2)**2)
v, b = t*a, 2/t
omega = v**3 * (3*v*v - 15*v + 20)/16
L = lambda p: p.evaluate(X,a) - omega*p.evaluate(X,b)
P0 = X*(X-1)
l0, l1, l2 = map(L,g)
sigma = l1/l0
U = g[1] - sigma*g[0]
assert U == (q*(X-sigma)).diff(X)
assert U.evaluate(X,sigma) == sigma**2*(sigma-1)**2
C = L(P0)/l0
D = l2/l0
H0 = P0-C*g[0]
H1 = g[2]-D*g[0]
alpha = H0.evaluate(X,sigma)/U.evaluate(X,sigma)
beta = H1.evaluate(X,sigma)/U.evaluate(X,sigma)
HA, HB = H0-alpha*U, H1-beta*U
A = X/3-F(1)/2-(X-1)**2*(C+alpha*(X-sigma))
B = X**2-D-beta*(X-sigma)
assert (X**2*A).diff(X) == HA
assert (q*B).diff(X) == HB
for h in (HA,HB):
    assert L(h) == h.evaluate(X,sigma) == 0
d = A.rem(B)
d0, d1 = d.get((0,),F.zero), d.get((1,),F.zero)
assert d1 and B[(2,)] == 1
res = F(A.resultant(B))
assert res == d0**2-B[(1,)]*d0*d1+B[(0,)]*d1**2
Q = -d0/d1
numfac = S.factor_list(res.numer.as_expr(), T)[1]
assert len(numfac) == 2
assert (vfactor.numer.as_expr(),4) in numfac
f, = [p for p,k in numfac if S.degree(p,T)==56 and k==1]
ival = S.Poly(f,T).intervals(eps=S.Rational(1,10**145))
assert len(ival) == 2 and all(m==1 for _,m in ival)
assert all(S.Rational(lo)<aa<bb<S.Rational(hi)
           for ((aa,bb),_), (lo,hi) in zip(ival,[("1.848","1.849"),("2.075","2.076")]))

def rat(z):
    n,u = z.as_integer_ratio() if hasattr(z,"as_integer_ratio") else (z.numerator,z.denominator)
    return fmpq(int(n),int(u))

def div(x,y):
    assert 0 not in y
    z=x/y
    assert z.is_finite()
    return z

def interval(i):
    lo,hi = map(rat,i)
    return arb((lo+hi)/2,(hi-lo)/2)

def ev(p,x):
    y=arb(0)
    for z in reversed(p):
        y=y*x+z
    return y

def pol(p,x):
    return ev([rat(p.get((i,),0)) for i in range(max(-1,p.degree())+1)],x)

def rf(f,x):
    return div(pol(f.numer,x),pol(f.denom,x))

def rp(p,theta,width):
    return [rf(p.get((i,),F.zero),theta) for i in range(width)]

def prim(p,x):
    return x*ev([u/(i+1) for i,u in enumerate(p)],x)

def dot(a,b):
    return sum((x*y for x,y in zip(a,b,strict=True)),arb(0))

def checkzero(x):
    assert 0 in x and x.rad()<fmpq(1,10**78)

def birth(i, sign):
    assert sign in (-1,1)
    theta=interval(ival[i][0])
    ss,x = rf(sigma,theta),rf(Q,theta)
    assert all(0 not in z for z in
        (theta,theta-2,rf(v,theta),rf(v,theta)-2,ss,ss-1,x,x-1,x-ss,
         rf(l0,theta),rf(l1*l1-l0*l2,theta),rf(d1,theta),pol(res.denom,theta)))
    aa,bb=rp(A,theta,4),rp((X-1)**2*B,theta,5)
    checkzero(ev(aa,x));checkzero(ev(bb,x))
    ah,bh=rp(HA,theta,6),rp(HB,theta,6)
    ha,hb=ev(ah,x),ev(bh,x)
    assert 0 not in ha
    # J(h_B(x)h_A-h_A(x)h_B)/X² divided by (X-x)².
    w=[hb*u-ha*z for u,z in zip(aa+[arb(0)],bb,strict=True)]
    c2=w[4];c1=w[3]+2*x*c2;c0=w[2]+2*x*c1-x*x*c2
    checkzero(w[1]+2*x*c0-x*x*c1);checkzero(w[0]-x*x*c0)
    disc=c1*c1-4*c2*c0
    assert disc>0 and 0 not in c2
    y=div(-c1+sign*disc.sqrt(),2*c2)
    assert all(0 not in z for z in (y,y-1,y-ss,y-x))
    e00,e01,e10,e11=ha,hb,ev(ah,y),ev(bh,y)
    det=e00*e11-e01*e10
    assert 0 not in det
    return theta,ss,x,y,ah,bh,det

def build(i, sign):
    theta,ss,x,y,ah,bh,det=birth(i,sign)
    inp=OPENING.read_bytes()
    assert sha256(inp).hexdigest()==SOURCE
    old=json.loads(inp)
    def read(z):
        n,d=[ev([fmpq(u) for u in p],theta) for p in z]
        return div(n,d)
    assert all(0 not in read(z) for z in old["pivots"])
    rows=[[div(read(z),theta) for z in line] for line in old["A"]]
    d=[[theta**j*read(z) for z in line] for j,line in enumerate(old["Pi"])]
    def at(M,u):return [ev(p,u) for p in zip(*M,strict=True)]
    def ints(M,u):return [prim(p,u) for p in zip(*M,strict=True)]
    def add(M,h,z):
        return [[m+h[j]*a for m,a in zip(row,z,strict=True)] for j,row in enumerate(M)]
    def col(M):
        return [r+[arb(0)] for r in M]
    def contrast(M,u):
        return [-z for z in at(M,u)]+[arb(1)]
    C9=rp(U,theta,5)
    C9=[div(z,ev(C9,ss)) for z in C9]
    rows.append(ints(d,ss))
    d=add(col(d),C9,contrast(d,ss))+[[arb(0) for _ in range(9)]]
    hx=[div(a*ev(bh,y)-b*ev(ah,y),det) for a,b in zip(ah,bh,strict=True)]
    hy=[div(ev(ah,x)*b-ev(bh,x)*a,det) for a,b in zip(ah,bh,strict=True)]
    for v,u,w in ((hx,x,1),(hx,y,0),(hy,x,0),(hy,y,1)):
        checkzero(ev(v,u)-w)
    for v,u in ((hx,x),(hy,x),(hy,y)):checkzero(prim(v,u))
    qx=contrast(d,x)
    rows.append(ints(d,x))
    rows.append([v+prim(hx,y)*z for v,z in zip(ints(d,y)+[arb(0)],qx,strict=True)])
    d=add(add([r+[arb(0),arb(0)] for r in d],hx,qx+[arb(0)]),
          hy,[-z for z in at(d,y)]+[arb(0),arb(1)])
    c=list(map(sum,rows))
    checkzero(c[7]-1);checkzero(c[8]-ss);checkzero(c[9]-x);checkzero(c[10]-y)
    assert [len(row) for row in rows]==list(range(11))
    assert all(any(0 not in a-b for a,b in zip(rows[j]+[arb(0)]*(11-j),
                   rows[k]+[arb(0)]*(11-k),strict=True)) for j in range(11) for k in range(j))
    for j in (0,9,10):
        for k,z in enumerate(at(d,c[j])):checkzero(z-int(j==k))
        for z,w in zip(ints(d,c[j]),rows[j]+[arb(0)]*(11-j),strict=True):checkzero(z-w)
    for j in (7,8):
        for k,z in enumerate(at(d,c[j])):checkzero(z-int(j==k))
        assert any(0 not in z-w for z,w in zip(ints(d,c[j]),rows[j]+[arb(0)]*(11-j),strict=True))
    return rows,d,c

if __name__ == "__main__":
    print("Exact resultant: forbidden v numerator^4 times one square-free degree-56 factor")
    print("Two real degree-56 roots; exact common primitive root by monic quadratic remainder")
    for i in range(2):
        for sign in (-1,1):
            th,ss,x,y,_,_,det=birth(i,sign)
            rows,decoder,clocks=build(i,sign)
            print("Theta/x/y/sigma",i,sign,*[s.str(15) for s in (th,x,y,ss)])
            print("  live guards, 11 distinct strict rows, 3 original evaluation/primitive identities")
