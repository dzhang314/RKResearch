#!/usr/bin/env python3
"""Exact split-prime receipt for the N=9 both-nonmodel clock-family reduction."""
from itertools import permutations
from math import prod

P = 479
ROOTS = (64, 163, 240, 317, 416)
SITES = (0, *ROOTS, 1)
D = (-1, 20, -120, 300, -330, 132)


def fp(x):
    return x % P


def inv(x):
    return pow(fp(x), -1, P)


def coeff(a, j):
    return a[j] if j < len(a) else 0


def add(a, b):
    return [fp(coeff(a, j) + coeff(b, j)) for j in range(max(len(a), len(b)))]


def scale(z, a):
    return [fp(z*v) for v in a]


def mul(a, b):
    return [fp(sum(coeff(a, i)*coeff(b, j-i) for i in range(j+1)))
            for j in range(len(a)+len(b)-1)]


def factor(roots):
    a = [1]
    for r in roots:
        a = mul(a, [-r, 1])
    return a


def eval_poly(a, x):
    return fp(sum(v*pow(fp(x), i, P) for i, v in enumerate(a)))


def moment(a, x, mark=0):
    return fp(sum(v*inv(i+mark+1)*pow(fp(x), i+mark+1, P) for i, v in enumerate(a)))


def hull_prime(sites, z):
    return fp(prod(z-w for w in sites if w != z))


def determinant(a):
    a = [r[:] for r in a]
    d = 1
    for j in range(len(a)):
        pivot = next((r for r in range(j, len(a)) if fp(a[r][j])), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[pivot], a[j] = a[j], a[pivot]
            d = -d
        u = fp(a[j][j])
        d = fp(d*u)
        for r in range(j+1, len(a)):
            q = fp(a[r][j]*inv(u))
            a[r] = [fp(w-q*v) for w, v in zip(a[r], a[j])]
    return fp(d)


def sylvester(a, b):
    assert len(a) == len(b) == 5
    return determinant([[0]*j + c + [0]*(3-j) for c in (a,b) for j in range(4)])


def interpolate(xs, values):
    ans = [0]
    for x, value in zip(xs, values):
        ans = add(ans, scale(value*inv(hull_prime(xs, x)), factor([z for z in xs if z != x])))
    return ans


def case(xs, weights):
    x1,x2,x3,x4,x5 = xs
    late3 = (x3,x4,x5)
    late4 = (x2,x3,x4,x5)
    T = factor((0,0,x1,x1,x2,x2,x3))
    Tprime = [fp((j+1)*v) for j,v in enumerate(T[1:])]
    deriv = {x: eval_poly(Tprime, x) for x in late3}
    mu = {x: inv(deriv[x]*hull_prime(late3,x)) for x in late3}
    f = factor((0,1-x3,1-x4,1-x5))
    prim = lambda x: moment(f,1-x)
    affine = lambda x: fp(-weights[x]*prim(x)*inv(mu[x]))
    interp = fp(((x2-x4)*affine(x5)+(x5-x2)*affine(x4))*inv(x5-x4))
    mu[x2] = fp(-weights[x2]*prim(x2)*inv(interp))
    H4 = factor(late4)
    mark = lambda g: moment(g,x1,1)
    prim_hull = mark(H4)
    normalize = lambda g: add(g,scale(-mark(g)*inv(prim_hull),H4))
    mult = {x: fp(mu[x]*hull_prime((0,*ROOTS),x)) for x in late4}
    ga = normalize(interpolate(late4,[inv(mult[x]) for x in late4]))
    gb = normalize(interpolate(late4,[fp(x*inv(mult[x])) for x in late4]))

    def relation(g,z):
        return fp((x5-x4)*mult[z]*eval_poly(g,z) -
                  (x5-z)*mult[x4]*eval_poly(g,x4) -
                  (z-x4)*mult[x5]*eval_poly(g,x5))

    def tests(g):
        return [relation(g,x2),relation(g,x3),mark(g)]

    assert tests(ga) == tests(gb) == [0,0,0]
    # a=2 suffices to prove the a-polynomial is not identically zero.
    a = 2
    U = mul([-a,1],[-a*a*inv(2),0,1])
    V = mul([-a,1],[-2*a*inv(3),1])
    rows = list(zip(tests([0]+U),tests([0]+V),tests(U),tests(V)))
    minors = [(-1)**j*determinant([[r[k] for k in range(4) if k != j] for r in rows])
              for j in range(4)]
    E2 = fp(minors[0]*minors[3]-minors[1]*minors[2])
    return [fp(prod(deriv.values())),interp,prim(x2),prim_hull,
            ga[4],gb[4],sylvester(ga,gb),E2]


def main():
    assert all(P%d for d in range(2,22))  # sqrt(479)<22
    assert len(set(ROOTS)) == 5 and not set(ROOTS).intersection((0,1))
    assert fp(D[-1]) and all(eval_poly(D,x) == 0 for x in ROOTS)
    weights = {x: fp(moment(factor([w for w in SITES if w!=x]),1)*inv(hull_prime(SITES,x)))
               for x in SITES}
    assert list(weights.values()) == [422,33,96,336,96,33,422]
    gates = [case(xs,weights) for xs in permutations(ROOTS)]
    assert len(gates) == 120 and all(all(row) for row in gates)
    products = [fp(prod(values)) for values in zip(*gates)]
    assert products == EXPECTED, products
    print("EXACT: 120 chronological permutations; split-prime products", products, "mod 479")


EXPECTED = [322, 44, 147, 12, 405, 448, 97, 64]
if __name__ == "__main__":
    main()
