"""Exact exceptional Boole scale, real scalar release, and physical order eight."""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import prod
from functools import cache
from pathlib import Path
import json

from flint import arb as Ball, arb_mat as Mat, arb_poly as P, ctx
import sympy as sp

ctx.dps = 125
Z, O = Ball(0), Ball(1)
KAP = Ball("1e-12")
SCALE = [6804, 81648, -1241730, -10221120, 30205980, 226405872,
         -238068061, -1649025840, 1064794500, 4804800000, -3096843750,
         -4954950000, 3834187500]
HERE = Path(__file__).resolve().parent


def b(x):
    return Ball(str(x))


def nz(x):
    assert 0 not in x, x
    return x


def dot(x, y):
    return sum((a*b for a,b in zip(x,y)), Z)


def sg(x):
    return 1 if x > 0 else -1 if x < 0 else 0


def I(p, k=0):
    return sum((p[j]/(j+k+1) for j in range(len(p))), Z)


def isolate(p, bounds, width):
    out = []
    for lo, hi in bounds:
        lo, hi = Fraction(lo), Fraction(hi)
        sl = sg(p(b(lo)))
        assert sl*sg(p(b(hi))) == -1, (lo,hi)
        while hi-lo > Fraction(width):
            m = (lo+hi)/2
            sm = sg(p(b(m)))
            assert sm
            if sm == sl:
                lo = m
            else:
                hi = m
        x = b((lo+hi)/2) + Ball(0,b((hi-lo)/2).upper())
        nz(p.derivative()(x))
        out.append(x)
    assert all(x<y for x,y in zip(out,out[1:]))
    return out


def exact_scale():
    a,X = sp.symbols("a X")
    B = sp.Poly((X-1)*(X-1+a)*(X-1-sp.Rational(5,3)*a),X)
    def moment(k):
        return sum(B.nth(j)/sp.Rational(j+k+1) for j in range(4))
    M = sp.Matrix([[moment(i+j) for j in range(6)] for i in range(6)])
    expected = sum(v*a**j for j,v in enumerate(SCALE))
    assert sp.expand(30796187788445401844121600000*M.det(method="domain-ge")-expected) == 0
    eq = sp.Poly(expected,a)
    assert eq.count_roots(sp.Rational(".088"),sp.Rational(".090")) == 1
    return isolate(P(SCALE), [(".088",".090")], "1e-74")[0]


def scalar():
    a = exact_scale()
    u, v = 1+b("5/3")*a, 1-a
    O2 = P.from_roots([O,u])
    B = P.from_roots([O,u,v])
    G = Mat([[I(O2,i+j) for j in range(6)] for i in range(6)])
    nz(G.det())
    R = P(list(G.solve(Mat([[-I(O2,i+6)] for i in range(6)])))+[O])
    zz = isolate(R,[(".0268",".0270"),(".1362",".1365"),(".3131",".3135"),
                    (".5266",".5270"),(".7391",".7394")],"1e-58")
    assert zz[-1] < v and b(".910") < v < b(".912")
    assert 0 in R(v)
    nz(R.derivative()(v))
    zeta, *tr = zz
    t = P.from_roots(tr)
    initial = [O,u,v,zeta,*tr]
    omega = P.from_roots(initial)
    bw = [nz(I(omega // P([-j,O]))/nz(omega.derivative()(j))) for j in initial]
    assert all(0 in dot(bw,[j**m for j in initial])-O/(m+1) for m in range(14))
    T = P(list(Mat([[j**k for k in range(4)] for j in tr]).solve(
        Mat([[-1/nz(w*t.derivative()(j))] for w,j in zip(bw[4:],tr)]))))
    P7 = P.from_roots([b(j) for j in ("-.2","-.1",".1",".4",".6",".8","1.2")])
    H = t*P7+KAP*T
    tail = isolate(H, [
        ("-.20002","-.19998"), ("-.10002","-.09997"), (".09994",".09999"),
        (".13635",".13638"), (".31332",".31335"), (".39996",".399999"),
        (".52678",".52682"), (".60002",".60006"), (".73925",".73928"),
        (".79998",".8"), ("1.2","1.20002"),
    ], "1e-50")
    for j in tail:
        for k in initial:
            nz(j-k)
    x = [zeta,*tail]
    neww = [bw[3]]+[nz(KAP/nz(t(j)*H.derivative()(j))) for j in tail]
    height = [Z]+[nz(t(j)) for j in tail]
    allx = [*initial[:3],*x]
    allw = [*bw[:3],*neww]
    alle = [Z,Z,Z,*height]
    assert all(0 in dot(allw,[v**k for v in allx])-O/(k+1) for k in range(14))
    for r, m in ((1,9),(2,5),(3,1)):
        assert all(0 in dot(allw,[e**r*v**k for v,e in zip(allx,alle)]) for k in range(m+1))
    print("Exact old Gram scale:", a.str(21), "live late silent Gauss node:", zeta.str(21))
    print("Eleven simple late replacement roots, no collisions; all fifteen scalar weights live.")
    print("Exact signed first, second and third grade-five moments through degrees 9, 5, 1.")
    return a,B,x,neww,height,[bw[0],bw[2],bw[1]]


def old_bank(a):
    doc = json.loads((HERE.parent/"dirk13-two-free-copy-eight-bank/generic-eight.json").read_text())
    q = Fraction(-5,3)
    def coeff(v):
        p,r=v
        ep = lambda l: sum(Fraction(k)*q**i for i,k in enumerate(l))
        return b(ep(p)/ep(r))
    A = [[a*coeff(v) for v in row]for row in doc["A"]]
    D = [[coeff(v)/a**i for v in row]for i,row in enumerate(doc["D"])]
    c = [a*coeff(v) for v in doc["c"]]
    return A,D,c


def literal():
    a,B,x,w,e,ow = scalar()
    A0,D,c0 = old_bank(a)
    c = [1-v for v in x]
    F = [B(v)**2 for v in x]
    sigma = [-(B*B).derivative()(v) for v in x]
    s = nz(sigma[0])
    N = [[Z]*12 for _ in range(12)]
    N[0][0] = F[0]/s
    for i in range(1,12):
        N[i][i] = x[i]
        N[i][0] = (F[i]-x[i]*sigma[i])/s
    assert all(0 in dot(row,sigma)-f for row,f in zip(N,F))
    assert all(0 in dot(w,[row[j] for row in N])-w[j]*x[j] for j in range(12))
    A = [row+[Z]*12 for row in A0]
    for i,xi in enumerate(c):
        taps = [xi**(j+1)/(j+1)-dot(N[i],[u**j for u in c])+(e[i] if j==3 else Z)
                for j in range(6)]
        A.append([dot(taps,col) for col in zip(*D)]+N[i])
    cc = c0+c
    bw = [Z]*8+w
    for i,k in zip((0,5,7),ow):
        bw[i]=k
    assert all(A[i][j].is_zero() for i in range(20) for j in range(i+1,20))
    assert all(0 in sum(row,Z)-ci for row,ci in zip(A,cc))
    assert all(0 in dot(row,[u**3 for u in cc])-ci**4/4-u
               for row,ci,u in zip(A[8:],c,e))
    assert all(0 in dot(bw,[row[j] for row in A])-bw[j]*(1-cc[j]) for j in range(20))
    prim6 = [dot(row,[u**6 for u in cc]) for row in A]
    bad = nz(63*dot(bw,[v*w for v,w in zip(cc,prim6)])-1)
    print("Causal literal A(c³) defect live at eleven late rows; ζ is a live-weight, zero-mark donor.")
    print("ζ sigma divisor:", s.str(18))
    print("Strict normalized size-nine one-leaf/bush defect:", bad.str(19))
    return A,bw


@cache
def parts(n,m=1):
    return [()] if not n else [(j,*v) for j in range(m,n+1) for v in parts(n-j,j)]


def trees(A,w):
    ids=[[] for _ in range(9)]
    primitives, size, ct = [], [], []
    for n in range(1,15):
        count=0
        for p in parts(n-1):
            if p and max(p)>(7 if n==8 else 6):
                continue
            for spl in product(*(combinations_with_replacement(ids[j],p.count(j))
                                 for j in sorted(set(p)))):
                children=[j for batch in spl for j in batch]
                f=[prod((primitives[j][i] for j in children),start=O) for i in range(20)]
                density=n*prod(size[j] for j in children)
                assert 0 in density*dot(w,f)-1,(n,children)
                if n<=7:
                    ids[n].append(len(size))
                    size.append(density)
                    primitives.append([dot(row,f)for row in A])
                count+=1
        ct.append(count)
    assert ct[:8] == [1, 1, 2, 4, 9, 20, 48, 115]
    assert sum(ct) == 4985
    print("Literal rooted enclosures through eight and then maximum child size six:", ct, sum(ct))


if __name__=="__main__":
    trees(*literal())
