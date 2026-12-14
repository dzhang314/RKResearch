"""Good-place replay for constant, singular, and on-grid affine ERK12 divisors.

The existing norm artifact/irreducibility replay is a separate prerequisite.
Only genuine grade <= 7 primitive outputs occur in the rank matrices here.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import permutations
from math import isqrt
from pathlib import Path
import gzip
import json
import sys

P = 337
TAU = 268
SHA = "7384dba1d01cce8f68d5c7653ce6bea4c24d7d2f86364fe8477ba6a70102f410"


def div(a, b):
    return a * pow(b % P, -1, P) % P


def mod(a):
    a = Q(a)
    return div(a.numerator, a.denominator)


def value(poly, x):
    out = 0
    for a in reversed(poly):
        out = (out*x + a) % P
    return out


def product(xs):
    out = 1
    for x in xs:
        out = out*x % P
    return out


def hull(xs):
    c = [1]
    for x in xs:
        c = [(a-x*b) % P for a, b in zip([0]+c, c+[0])]
    return c


def integral(poly, x, mark=0):
    return sum(a*div(pow(x, k+mark+1, P), k+mark+1)
               for k, a in enumerate(poly)) % P


def monomial(k, x):
    return div(pow(x, k+1, P), k+1)


def cardinal(i, x, nodes):
    return product(div(x-j, i-j) for j in nodes if j != i)


J5 = list(map(mod, [Q(-1,77), Q(5,22), Q(-40,33), Q(30,11), Q(-30,11), 1]))
J6 = list(map(mod, [Q(7,1716), Q(-14,143), Q(105,143), Q(-350,143),
                   Q(105,26), Q(-42,13), 1]))
F = [0] + [(a+TAU*b) % P for a, b in zip(J6, J5+[0])]
ROOTS = [41, 96, 212, 243, 279, 290]


def chi(a):
    return a*value(J5, a) % P


def hermite(r, s, u):
    return div(u*(u-s)**2, r*(r-s)**2)*(1-(div(1,r)+div(2,r-s))*(u-r)) % P


def score_data(order):
    _, _, t, a3, a2, a1 = order
    r, s, u, b = [1-a for a in (a1, a2, a3, t)]
    return r, s, u, b, hull((r,s,u))


def norm_guard(order):
    """Unreduced, denominator-safe four-score determinant."""
    r, s, u, b, h = score_data(order)
    a = (div(hermite(r,s,u), cardinal(r,u,(r,s))),
         div(hermite(s,r,u), cardinal(s,u,(r,s))), 1)
    pb = -sum(z*integral(h,i)*cardinal(i,b,(r,s))
              for i,z in zip((r,s),a))
    qb = -sum(z*integral(h,i,1)*cardinal(i,b,(r,s,u))
              for i,z in zip((r,s,u),a))
    return (integral(h,b)*qb-integral(h,b,1)*pb) % P


def reverse(order, R):
    _, _, _, a3, a2, a1 = order
    r, s, u = [1-a for a in (a1,a2,a3)]
    return [R(a3)*hermite(r,s,u)-R(a1)*cardinal(r,u,(r,s))]


def lower(order, JP, B=None):
    """Two original-g rows, then two common lift rows if B=J f_j is given."""
    x, y, t, *_ = order
    out = [JP(1,x), chi(x)*(JP(2,y)-x*JP(1,y))-chi(y)*JP(2,x)]
    if B is not None:
        C = lambda a: B(3,a)-(x+y)*B(2,a)+x*y*B(1,a)
        out += [chi(x)*(B(3,y)-x*B(2,y))-chi(y)*(B(3,x)-x*B(2,x)),
                chi(x)*C(t)-chi(t)*C(x)]
    return out


def clean_cardinal(lam, normalize=True):
    h = hull(a for a in [0]+ROOTS if a != lam)
    den = value(h,lam)
    assert den
    return [div(c,den) for c in h] if normalize else h


def column(order, mode, k, lam=None):
    x, y, t, *_ = order
    if mode == "constant":
        JP = lambda j,a: monomial(k+j,a)
        B = lambda j,a: JP(j,a) - (j==3 and k==4)*integral(F,a)
        R = lambda a: div(pow(a,k,P), value(J5,a))
        return lower(order,JP,B)+reverse(order,R)

    if mode == "indicator":
        JP = lambda j,a: monomial(k+j,a)
        card = clean_cardinal(lam)
        JK = lambda a: integral(card,a)
        theta = -div(JP(2,x),chi(x))
        if lam == x:
            U = lambda a: JK(a)-div(JK(x),chi(x))*chi(a)
            px = x*pow(x,k,P)
            extra = [JP(1,y)-px*U(y),
                     JP(2,t)-y*JP(1,t)-px*(x-y)*U(t)+theta*chi(t)]
        else:
            assert lam == 0
            p0 = int(k==0)
            delta_p = div(JP(0,x)-p0*JK(x),chi(x))
            extra = [JP(1,y)-x*JP(0,y)+x*p0*JK(y)+x*delta_p*chi(y),
                     JP(2,t)-(x+y)*JP(1,t)+x*y*JP(0,t)-x*y*p0*JK(t)
                     +(theta-x*y*delta_p)*chi(t)]
        R = lambda a: div(pow(a,k,P), (a-lam)*value(J5,a))
        return lower(order,JP)+extra+reverse(order,R)

    assert mode == "on-grid" and lam in ROOTS
    # P=(X-lambda)G; columns are G=[1,X,X²,X³], then beta.
    h = clean_cardinal(lam,normalize=False)
    if k < 4:
        JP = lambda j,a: monomial(k+j+1,a)-lam*monomial(k+j,a)
        B = lambda j,a: monomial(k+j,a)
        R = lambda a: div(pow(a,k,P), value(J5,a))
    else:
        JP = lambda j,a: 0
        B = lambda j,a: -pow(lam,j,P)*integral(h,a)
        R = lambda a: -div(value(h,a), value(J5,a))
    extra = chi(x)*(B(2,y)-x*B(1,y))-chi(y)*(B(2,x)-x*B(1,x))
    return lower(order,JP,B)+[extra]+reverse(order,R)


def matrix(order, mode, lam=None):
    return [[v % P for v in row]
            for row in zip(*(column(order,mode,k,lam) for k in range(5)))]


def reduce_rows(rows):
    rows = [r[:] for r in rows]
    i, det = 0, 1
    for k in range(len(rows[0])):
        j = next((a for a in range(i,len(rows)) if rows[a][k] % P), None)
        if j is None:
            continue
        if i != j:
            rows[i],rows[j] = rows[j],rows[i]
            det = -det
        pivot = rows[i][k]
        det = det*pivot % P
        for j in range(i+1,len(rows)):
            q = div(rows[j][k],pivot)
            rows[j] = [(a-q*b) % P for a,b in zip(rows[j],rows[i])]
        i += 1
    return i, det % P


def run(norm_path):
    assert all(P%j for j in range(2,isqrt(P)+1))
    path = Path(norm_path)
    payload = path.read_bytes()
    if path.suffix == ".gz":
        payload = gzip.decompress(payload)
    assert sha256(payload).hexdigest() == SHA
    coeff = json.loads(payload)["primitive_coefficients_ascending"]
    T = div(26*TAU,7)
    assert (len(coeff)-1,T,coeff[-1]%P,value(coeff,T),
            value([i*c for i,c in enumerate(coeff)][1:],T)) == (330,177,72,0,244)
    assert [a for a in range(P) if value(F[1:],a)==0] == ROOTS
    assert all(a not in (0,1) and chi(a) for a in ROOTS)
    orders = [order for order in permutations(ROOTS) if norm_guard(order)==0]
    assert orders == [(212,290,243,41,96,279), (212,290,243,41,279,96),
                      (290,212,243,41,96,279), (290,212,243,41,279,96)]
    good = []
    for o in orders:
        x,y, *_ = o
        _,_,_,b,h = score_data(o)
        assert (integral(h,b),integral(h,b,1)) == (146,318)
        Ky = clean_cardinal(y)
        y_obstruction = (integral(Ky,x)*chi(y)-integral(Ky,y)*chi(x)) % P
        # Four forward rows and one reverse row suffice.
        ranks = [reduce_rows(matrix(o,mode,lam)) for mode,lam in
                 [("constant",None),("indicator",x),("indicator",0)]]
        assert all(r==5 for r,_ in ranks)
        for lam in ROOTS:
            A = matrix(o,"on-grid",lam)
            if lam==x:
                assert all(r[-1]==0 for r in A) and reduce_rows(A)[0]==4
            else:
                assert reduce_rows(A)[0]==5
        good.append([d for _,d in ranks]+[y_obstruction])
    assert good == [[234,1,44,314],[54,78,62,314],
                    [151,158,176,237],[320,192,248,237]]
    print("T=177: degree 330, leader 72, derivative 244 mod 337.")
    print("Four allowed orders; constant / singular-x / singular-0 minors; singular-y test:",good)
    print("Regular on-grid: rank 5 off x, rank 4 with beta-only kernel at x.")
    print("No off-grid affine claim.")


if __name__ == "__main__":
    run(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("q3-r2-norm330-coeffs.json.gz"))
