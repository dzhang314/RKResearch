"""Exact stationary paired fixed-a/q/P constraints; standard Python only."""

from itertools import permutations
from math import isqrt


def adjacent(t, v, T, divide):
    """rho at eta=0, its q-selector factor, and the P-target slope."""
    return divide(v*v*(4*v-5*t)*T(t), 32*T(v)), 1, 0


def replay(prime, expected, balances=adjacent, tag="adjacent"):
    assert all(prime % n for n in range(2, isqrt(prime)+1))
    assert prime > 13 and 132 % prime

    def divide(a, b):
        return a*pow(b % prime, -1, prime) % prime

    def multiply(f, g):
        out = [0]*(len(f)+len(g)-1)
        for i, a in enumerate(f):
            for j, b in enumerate(g):
                out[i+j] = (out[i+j]+a*b) % prime
        return out

    def product(sequence):
        value = 1
        for x in sequence:
            value = value*x % prime
        return value

    def primitive(f, x):
        return sum(divide(a, k+1)*pow(x, k+1, prime)
                   for k, a in enumerate(f)) % prime

    def cardinal(nodes, a):
        f = [1]
        for b in nodes:
            if b != a:
                f = multiply(f, [divide(-b, a-b), divide(1, a-b)])
        return f

    def cardinal_at(nodes, a, x):
        return product(divide(x-b, a-b) for b in nodes if b != a)

    def fixed(x):
        return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1

    roots = [x for x in range(prime) if fixed(x) % prime == 0]
    assert len(roots) == 5 and 0 not in roots and 1 not in roots
    nodes = [0]+roots+[1]
    cardinals = {x: cardinal(nodes, x) for x in nodes}
    weights = {x: primitive(cardinals[x], 1) for x in nodes}
    assert all(weights.values())
    F = [1]
    for x in [0]+roots:
        F = multiply(F, [-x, 1])
    G = {x: primitive(F, x) for x in roots}
    assert all(G.values())

    products = [1, 1]  # actual honest first, actual raw first
    count = 0
    for a, q, c, d, e in permutations(roots):
        t, v, y, x = 1-q, 1-c, 1-d, 1-e

        def T(u):
            return u*(u-y)*(u-x) % prime

        gamma = divide(weights[q]*t*t, 2)
        rho0, factor, target_slope = balances(t, v, T, divide)

        def equation(eta, first, raw_first):
            rho = rho0*(1+weights[c]*v*v*eta) % prime
            target_c = target_slope*eta % prime
            vals = {q: -divide(1, 2*gamma)-divide(16*rho*factor, gamma*t**3)}
            h_nodes = [0, y, x]+([v] if first else [])
            vals[d] = divide(cardinal_at(h_nodes, y, t), weights[d]*y*y)
            vals[e] = divide(cardinal_at(h_nodes, x, t), weights[e]*x*x)
            if first:
                vals[c] = -eta*cardinal_at(h_nodes, v, t)

            def JP(u):
                return sum(value*primitive(cardinals[z], u)
                           for z, value in vals.items()) % prime

            if first:
                return (JP(c)-divide(JP(a)*G[c], G[a])-target_c) % prime
            fit = (divide(JP(a), G[a])*divide(q-c, a-c) +
                   divide(JP(c)-target_c, G[c])*divide(q-a, c-a))
            target_q = -divide(4*rho, gamma*t*t) if raw_first else 0
            return (JP(q)-G[q]*fit-target_q) % prime

        first0, first1 = equation(0, True, False), equation(1, True, False)
        for raw_first in range(2):
            second0 = equation(0, False, raw_first)
            second1 = equation(1, False, raw_first)
            determinant = (first0*second1-first1*second0) % prime
            assert determinant
            products[raw_first] = products[raw_first]*determinant % prime
        count += 1
    assert count == 120 and tuple(products) == expected
    print(f"EXACT {tag} {prime}: {count} fixed orientations per actual order; {tuple(products)}")


if __name__ == "__main__":
    for prime, expected in ((479, (99, 154)), (653, (579, 109)),
                            (1373, (552, 1115)), (2029, (1302, 546))):
        replay(prime, expected)
