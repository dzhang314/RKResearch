"""Good-place replay for the ERK12 divisor and zero-pool exclusions.

The existing norm artifact/irreducibility replay is a separate prerequisite.
Only genuine grade <= 7 primitive outputs occur in the rank matrices here.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import permutations, zip_longest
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


def mod(a, modulus=P):
    a = Q(a)
    return (a.numerator * pow(a.denominator, -1, modulus)) % modulus


def value(poly, x, modulus=P):
    out = 0
    for a in reversed(poly):
        out = (out*x + a) % modulus
    return out


def product(xs, modulus=P):
    out = 1
    for x in xs:
        out = out*x % modulus
    return out


def hull(xs, modulus=P):
    c = [1]
    for x in xs:
        c = [(a-x*b) % modulus for a, b in zip([0]+c, c+[0])]
    return c


def integral(poly, x, mark=0, modulus=P):
    return sum(a*pow(x, k+mark+1, modulus)*pow(k+mark+1, -1, modulus)
               for k, a in enumerate(poly)) % modulus


def monomial(k, x):
    return div(pow(x, k+1, P), k+1)


def cardinal(i, x, nodes, modulus=P):
    return product(((x-j)*pow(i-j, -1, modulus) for j in nodes if j != i), modulus)


J5_RATIONAL = [Q(-1,77), Q(5,22), Q(-40,33), Q(30,11), Q(-30,11), 1]
J6_RATIONAL = [Q(7,1716), Q(-14,143), Q(105,143), Q(-350,143),
               Q(105,26), Q(-42,13), 1]
J5 = list(map(mod, J5_RATIONAL))
J6 = list(map(mod, J6_RATIONAL))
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


def regular_affine(order):
    import sympy as S
    from sympy.polys.matrices import DomainMatrix

    p = P
    x, y, t, a3, a2, a1 = order
    r, s, u, _, H = score_data(order)
    ratios = (div(hermite(r,s,u),cardinal(r,u,(r,s))),
              div(hermite(s,r,u),cardinal(s,u,(r,s))), 1)
    interp = lambda a,j,nodes: sum(
        v*integral(H,i,j)*cardinal(i,a,nodes)
        for i,v in zip(nodes,ratios)) % p
    p0, p1 = interp(0,0,(r,s)), (interp(1,0,(r,s))-interp(0,0,(r,s))) % p
    common_root = div(-p0,p1)
    assert (p0,p1,common_root,interp(common_root,1,(r,s,u))) == (294,282,85,148)

    lam = S.symbols("lam")
    ring = S.GF(p).poly_ring(lam)

    def column(k):
        # Columns p0,p1,p2,p3,p4,beta; D_lambda is polynomial divided difference.
        def D(i, a, read):
            return sum(lam**j * read(i-1-j,a) for j in range(i))

        def f(j, a, read):
            return (D(k+j,a,read) if k < 5 else
                    -lam**j * sum(c*D(i,a,read) for i,c in enumerate(F)))

        JP = lambda j,a: monomial(k+j,a) if k < 5 else 0
        B = lambda j,a: f(j,a,monomial)
        R = lambda a: f(0,a,lambda i,b: pow(b,i,p))*div(1,value(J5,a))
        rows = lower(order,JP,B)
        second = chi(x)*(B(2,y)-x*B(1,y)) - chi(y)*(B(2,x)-x*B(1,x))
        relation = lam**k if k < 5 else -sum(c*lam**i for i,c in enumerate(F))
        return rows[:2] + [second,rows[3]] + reverse(order,R) + [relation]

    rows = [[ring.from_sympy(S.sympify(v)) for v in row]
            for row in zip(*(column(k) for k in range(6)))]
    d = DomainMatrix(rows,(6,6),ring).det()
    d = S.Poly(ring.to_sympy(d),lam,modulus=p)
    ex, vector = {212:(137,(164,280,194,180,228,1)),
                  290:(27,(93,326,211,251,235,1))}[x]
    assert d.monic() == S.Poly(lam*(lam-x)*(lam-ex),lam,modulus=p)
    ev = [[int(ring.to_sympy(v).subs(lam,ex)) % p for v in row] for row in rows]
    assert reduce_rows(ev)[0] == 5
    assert all(sum(a*b for a,b in zip(row,vector))%p == 0 for row in ev)

    def divided(poly):
        return [sum(c*pow(ex,i-j-1,p) for i,c in enumerate(poly) if i > j)%p
                for j in range(len(poly)-1)]

    dF = divided(F)
    ff = [[(a-vector[-1]*pow(ex,j,p)*b)%p for a,b in
           zip_longest(divided([0]*j+list(vector[:-1])),dF,fillvalue=0)]
          for j in range(4)]
    assert all(value(ff[0],a) for a in ROOTS)
    JG = lambda a: integral(ff[3],a)-(x+y)*integral(ff[2],a)+x*y*integral(ff[1],a)
    clean = lambda a: (JG(a)-div(JG(x),chi(x))*chi(a)) % p
    assert all(not clean(a) for a in (x,y,t))
    dF0 = [i*c for i,c in enumerate(F)][1:]
    moment = sum(div(clean(a),value(dF0,a)*value(ff[0],a))
                 for a in ROOTS) % p
    assert moment == 70
    return int(d.LC()) % p, ex, moment


def forward_four(s, x, y, t, modulus):
    nodes = (s,x,y)
    g, h = [0]+hull(nodes[:2],modulus), [0]+hull(nodes,modulus)
    d = (x-y,y-s,s-x)
    def J(f,a,mark=0):
        return integral(f,a,mark,modulus)
    r, q = ([e*J(g,a,k) for a,e in zip(nodes,d)] for k in (0,1))
    u = [r[i-2]*q[i-1]-r[i-1]*q[i-2] for i in range(3)]
    def interpolation(mark, degree):
        return sum(u[i]*J(h,a,mark)*cardinal(a,t,nodes[:degree+1],modulus)
                   for i,a in enumerate(nodes[:degree+1]))
    return (interpolation(0,1)*J(h,t,1)-interpolation(1,2)*J(h,t)) % modulus


def zero_pool_checks(coeff):
    modulus = P**2
    def lift(poly,root):
        derivative = [i*c for i,c in enumerate(poly)][1:]
        assert value(poly,root)==0 and value(derivative,root)
        lift = (root-value(poly,root,modulus)*
                pow(value(derivative,root,modulus),-1,modulus)) % modulus
        assert lift%P==root and value(poly,lift,modulus)==0
        return lift
    T = lift(coeff,177)
    tau = 7*T*pow(26,-1,modulus)%modulus
    pencil = [mod(a+tau*b,modulus) for a,b in zip(J6_RATIONAL,J5_RATIONAL+[0])]
    roots = [lift(pencil,a) for a in ROOTS]
    assert T==76002 and tau==11726
    assert roots==[98445,47276,110074,32258,100705,27587]
    checks = [forward_four(*o,modulus) for o in permutations(roots,4) if o[0]%P<o[1]%P]
    assert len(checks)==180 and [a for a in checks if a%P==0]==[18535]
    assert product(checks,modulus)==14491
    modulus = 787
    lobatto = [-1,20,-120,300,-330,132]
    roots = [a for a in range(modulus) if value(lobatto,a,modulus)==0]
    assert roots==[21,253,394,535,767]
    checks = [forward_four(*o,modulus) for o in permutations(roots,4) if o[0]<o[1]]
    assert len(checks)==60 and all(checks) and product(checks,modulus)==9
    print("Zero-pool forward determinant: 180 nonzero checks mod 337² and 60 mod 787.")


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
    result = [regular_affine(o) for o in orders]
    assert result == [(234,137,70),(54,137,70),(151,27,70),(320,27,70)]
    print("Regular off-grid: determinant leaders, remaining residues, and nonzero E7 moments:",result)
    zero_pool_checks(coeff)


if __name__ == "__main__":
    run(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("q3-r2-norm330-coeffs.json.gz"))
