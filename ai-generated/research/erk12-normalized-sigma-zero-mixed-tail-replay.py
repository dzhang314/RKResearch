from itertools import permutations
from math import prod
import sympy as sp

p = 50033
Y, X = sp.symbols("Y X")
D = 132*Y**5 - 330*Y**4 + 300*Y**3 - 120*Y**2 + 20*Y - 1
D5 = sp.Poly(D, Y, modulus=p)
grid = [x for x in range(p) if D5.eval(x) == 0]
assert sp.isprime(p) and grid == [679, 25004, 25017, 25030, 49355]
assert all(x not in (0, 1) and D5.diff().eval(x) for x in grid)
L6 = sp.Poly(924*Y**6 - 2772*Y**5 + 3150*Y**4 - 1680*Y**3
             + 420*Y**2 - 42*Y + 1, Y, modulus=p)
inv = lambda x: pow(int(x) % p, -1, p)
pol = lambda f: sp.Poly(f, Y, modulus=p)
px = lambda f: sp.Poly(f, X, modulus=p)
beta = {x: x*inv(42*L6.eval(x)**2) % p for x in grid}

def I(f):
    return pol(sum(int(w)*inv(i+2)*Y**(i+1) for (i,),w in pol(f).terms()))

def integral(f):
    return sum(int(w)*inv(i+1) for (i,),w in pol(f).terms()) % p

def det(rows, zero=0, one=1):
    table = {0: one}
    for row in rows:
        nxt = {}
        for b, v in table.items():
            for j, e in enumerate(row):
                if b >> j & 1:
                    continue
                w = v*e
                if (b >> (j+1)).bit_count() % 2:
                    w = -w
                c = b | (1 << j)
                nxt[c] = nxt.get(c, zero) + w
        table = nxt
    return next(iter(table.values()))

receipt = []
for a,c,d in permutations(grid, 3):
    u,t = [z for z in grid if z not in (a,c,d)]
    D0 = (a-u)*(a-t)+u*t
    q = a*u*t*inv(D0) % p
    assert q not in [0,1,*grid]
    L = pol(Y*(Y-a)**2*inv(4))
    M = I(L.as_expr())
    IM = I(M.as_expr())
    IP = I((Y-c)*(Y-q)*(Y-a)*(Y-a*inv(2)))
    F = [M.as_expr(), Y*M.as_expr(), IM.as_expr(), IP.as_expr()]
    matrix = [[integral(Y**(i+1)*(Y-1)*f) for i in range(5)] for f in F]
    pf = pol(sum((-1)**i * det([[row[j] for j in range(5) if i != j]
                               for row in matrix]) * Y**i for i in range(5)))
    # Earlier d: the true fifth vanishes at d in the distinct-clock case.
    distinct = pf.eval(d)

    # Earlier d, equal actual raw 11/12: both genuine four-column minors.
    r0 = px(D0*X-a*u*t)
    T0 = 2*(a-2*u)*(a-2*t)
    nodes = [a,c,u,t]
    top = [[px(z-X)*f(z) for z in nodes] for f in
           [L.eval, lambda z: z*L.eval(z), M.eval]]
    A = det(top+[[px(IM.eval(z)) for z in nodes]], px(0), px(1))
    B = det(top+[[r0*IP.eval(z)-px((X-c)*(X-q))*T0*M.eval(z)
                 for z in nodes]], px(0), px(1))
    assert (A.degree(),B.degree()) == (3,4)
    equal = A.resultant(B)

    # Late d (11 or 12): one raw among 11/12, its clock fixed by the pair hull.
    den = (d-c)*(d-q)-d*(d-a)
    s = -(d-a)*c*q*inv(den) % p
    assert s not in [0,1,q,*grid]
    pi = pol((Y-c)*(Y-d)*(Y-u)*(Y-t))
    g1 = pol(Y-1)*pi
    g1 = g1.diff()
    def Z(z):
        return pf.eval(z)*beta[z]*z*(z-a)**2*(z-s)*g1.eval(z)
    lead = (int(Z(u))-int(Z(c))) % p
    b = (c*int(Z(u))-u*int(Z(c))) * inv(lead) % p
    def cubic(k):
        return (pf - int(pf.eval(k))*inv(pi.eval(k))*pi).exquo(pol(Y-k))
    def checks(C, labels):
        assert C.degree() == 3
        return [C.LC(), *(C.eval(2*z-1) for z in labels),
                C.resultant(pol(C.as_expr().subs(Y,2*Y-1)))]
    split = [lead, pi.eval(b), *checks(cubic(b), [a,s,q])]
    single = [pi.eval(q), *checks(cubic(q), [a,q])]
    line = [D0, den, distinct, equal, *split, *single]
    assert all(int(x) % p for x in line)
    receipt.append(line)

assert len(receipt) == 60
products = [prod(map(int, v)) % p for v in zip(*receipt)]
assert products == [44442, 3989, 11045, 24898, 14947, 25696, 23994, 29345,
                    25505, 45084, 4892, 6413, 9168, 16344, 22148, 18038]
print(p, len(receipt), products)
