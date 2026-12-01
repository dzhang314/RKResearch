#!/usr/bin/env python3
"""Exact early-model-bad primitive and Sylvester receipt, all 120 orders."""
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


def sylvester32(a, b):
    assert len(a) == 4 and len(b) == 3
    return determinant([[0]*j+a+[0]*(1-j) for j in range(2)] +
                       [[0]*j+b+[0]*(2-j) for j in range(3)])


def case(xs):
    alpha,x1,x2,x3,x4 = xs
    late = (x2,x3,x4)
    T = factor((0,0,alpha,alpha,x1,x1,x2))
    Tprime = [fp((j+1)*v) for j,v in enumerate(T[1:])]
    deriv = {z: eval_poly(Tprime,z) for z in late}
    mu = {z: inv(deriv[z]*hull_prime(late,z)) for z in late}
    H5sites = (0,x1,x2,x3,x4)
    H4 = factor((alpha,*late))
    denom = moment(H4,x1,1)
    g = interpolate((alpha,*late),
                    [0]+[inv(mu[z]*hull_prime(H5sites,z)) for z in late])
    G = add(g,scale(-moment(g,x1,1)*inv(denom),H4))
    assert eval_poly(G,alpha)==0 and moment(G,x1,1)==0
    # Divide by X-alpha, retaining all four coefficients.
    L = [0]*4
    acc = 0
    for j in range(3,-1,-1):
        L[j] = acc = fp(G[j+1]+alpha*acc)
    assert mul([-alpha,1],L)==G
    l0,l1,l2,l3 = L
    U = [fp(l3*alpha*alpha*inv(4)+l2*alpha*inv(3)+l1*inv(2)),
         fp(l3*alpha*inv(3)+l2*inv(2)),fp(l3*inv(2))]
    V = [fp(l1*inv(2)),fp(l2*5*inv(6)),fp(l3*13*inv(12))]
    return [fp(prod(deriv.values())),denom,l3,sylvester32(L,U),sylvester32(L,V)]


def main():
    assert all(P%d for d in range(2,22))
    assert len(set(ROOTS))==5 and not set(ROOTS).intersection((0,1))
    assert fp(D[-1]) and all(eval_poly(D,x)==0 for x in ROOTS)
    gates = [case(xs) for xs in permutations(ROOTS)]
    assert len(gates)==120 and all(all(g) for g in gates)
    products = [fp(prod(v)) for v in zip(*gates)]
    assert products==[322,12,72,305,16],products
    print("EXACT: 120 model-bad assignments; degree-preserving products",products,"modulo 479")


if __name__ == "__main__":
    main()
