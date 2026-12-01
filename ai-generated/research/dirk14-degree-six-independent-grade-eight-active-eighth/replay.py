"""An active eighth local row and a guarded exact root paying the original U read."""
from contextlib import redirect_stdout
from io import StringIO
from math import comb
from pathlib import Path
from runpy import run_path

from sympy import Poly, Rational as Q, interpolate
from sympy.polys.fields import field

with redirect_stdout(StringIO()):
    a = run_path(str(Path(__file__).resolve().parent.parent /
                     "dirk14-degree-six-independent-grade-eight-seventh/replay.py"))
t, w, s, F = (a[k] for k in ("t", "w", "s", "F"))
J, put, K5 = (a[k] for k in ("J", "put", "K5"))
x7, x8 = Q(5, 2), Q(7, 2)
assert x7 == F.to_sympy(a["X"][6])
assert x8 not in [F.to_sympy(x) for x in a["X"]]
K, d = field("d", F)
lift = lambda e: K(put(e))
unit = K(1)

def at8(p):
    return lift(p.subs(w, x8))

def det(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))

W = [lift(x8**j) for j in range(3)]
AA, C, LL = ([at8(p) for p in a[k]] for k in ("aa", "cc", "ell"))
BB = [lift(p) for p in a["bb"]]
z7 = [K(a["H"][6])*lift(x7**j) - lift(p.subs(w, x7))
      for j, p in enumerate(a["ell"])]
first = [a+d*x for a, x in zip(AA, W)]
donor_pivot = det(first, BB, z7)
assert donor_pivot.numer.degree() == 1
assert at8(a["D2"]) != 0
tap = -d*d*at8(a["D2"])/donor_pivot
last = [c-d*l+tap*z for c, l, z in zip(C, LL, z7)]
height_pivot = first[0]*BB[1]-first[1]*BB[0]
h8 = (-last[0]*BB[1]+last[1]*BB[0])/height_pivot
u8 = (-first[0]*last[1]+first[1]*last[0])/height_pivot
assert all(a*h8+b*u8+c == 0 for a, b, c in zip(first, BB, last))

row = [lift(J(p, x8)) + h8*lift(K5(p).subs(t, x8)) + u8*lift(Poly(p, t).nth(5))
       - tap*lift(p.subs(t, x7)) - d*lift(p.subs(t, x8)) for p in a["cards"]] + [tap, d]
A = [[K(v) for v in r] + [K(0)] for r in a["A"]] + [row]
assert all(v == 0 for n, r in enumerate(A) for v in r[n+1:])
X, H, U = [list(map(K, a[k]))+[u] for k, u in zip(("X", "H", "U"), (lift(x8), h8, u8))]
mu = K(a["mu"])

def read(inp):
    return [sum((v*y for v, y in zip(r, inp)), K(0)) for r in A]

def pe(p, x):
    u = K(0)
    for c in reversed(a["vec"](p)):
        u = u*x+K(c)
    return u

count = 0
for j, p in enumerate(a["T"]):
    rhs = [x**(j+1)/(j+1)+h*pe(p, x)+(u if j == 5 else K(0))
           for x, h, u in zip(X, H, U)]
    assert all(l-r == 0 for l,r in zip(read([x**j if j else unit for x in X]), rhs))
    count += len(X)
for j, p in enumerate(a["R"]):
    rhs = [h*pe(p, x)+(mu*u if j == 2 else K(0))
           for x, h, u in zip(X, H, U)]
    assert all(l-r == 0 for l,r in zip(read([(x**j if j else unit)*h for x, h in zip(X,H)]), rhs))
    count += len(X)
assert count == 72
print("Active eighth: all 72 original scalar/marked reads checked as exact rational functions of its actual self.")

Lu = interpolate([(F.to_sympy(x), F.to_sympy(u)) for x, u in zip(a["X"][:6], a["U"][:6])], t)
u7gap = U[6] - lift(Lu.subs(t, x7))
u8gap = U[7] - lift(Lu.subs(t, x8))
donor_rank = z7[0]*u8gap - (H[7]-LL[0])*u7gap
A_U = read(U)
new_U_read = A_U[-1]
assert new_U_read - (lift(J(Lu, x8)) + h8*lift(K5(Lu).subs(t, x8))
                     + u8*lift(Poly(Lu,t).nth(5)) + tap*u7gap + d*u8gap) == 0
cub = (d**3 + lift(-Q(23, 20)-7*s/120)*d**2
       + lift(-Q(1523,60)+49*s/30)*d + lift(Q(2387,300)-49*s/100))
root_factor = new_U_read/cub
assert root_factor.numer.degree() == 0 and root_factor.denom.degree() == 1

# Exact signs in the designated positive-square-root embedding.
def sig(q):
    z = F.to_sympy(q).expand()
    b = z.coeff(s)
    a = z-b*s
    assert a.is_Rational and b.is_Rational
    sa, sb = (int(bool(v > 0))-int(bool(v < 0)) for v in (a, b))
    if not sa or not sb or sa == sb:
        return sa or sb
    v = a*a-241*b*b
    return sa*(int(bool(v > 0))-int(bool(v < 0)))

lo, hi = Q(-1, 2), Q(-1, 3)
l, r = put(lo), put(hi)
width = r-l

def eval_at(p, x):
    return sum((c*x**k[0] for k, c in p.items()), F.zero)

def exact_interval_sign(p):
    # Change variables d=l+(r-l)y, then express in the Bernstein basis on [0,1].
    assert p
    n = p.degree()
    pw = [sum((c*comb(k[0],i)*l**(k[0]-i)*width**i
               for k,c in p.items() if k[0] >= i), F.zero) for i in range(n+1)]
    be = [sum((pw[i]*put(Q(comb(j,i),comb(n,i))) for i in range(j+1)), F.zero)
          for j in range(n+1)]
    signs = list(map(sig, be))
    assert signs[0] != 0 and len(set(signs)) == 1
    return signs[0]

def guarded_sign(p):
    return exact_interval_sign(p.numer)*exact_interval_sign(p.denom)

# All formulas, actual taps and actual donor rank stay live on the full closed bracket.
assert z7[2] != 0 and u7gap != 0
for expr in [d, donor_pivot, height_pivot, tap, h8, u8, donor_rank, root_factor, K(a["mu"])]:
    guarded_sign(expr)
for value in row:
    exact_interval_sign(value.denom)
assert A_U[:5] == [K(0)]*5
assert A_U[5]-K(a["A"][5][5])*U[5] == 0 and A_U[5] != 0
assert sig(eval_at(cub.numer, l)) == -1 and sig(eval_at(cub.numer, r)) == 1
assert exact_interval_sign(cub.numer.diff(0)) == 1
print("Both pivots, actual seventh tap, h8, U8 and eight-source rank are live on [−1/2,−1/3]; all row poles excluded by exact Bernstein signs.")
print("Unique exact real cubic root on (−1/2,−1/3): original eighth Ahat U=0, with Ahat U independent of h P3+R U on the literal prefix.")
