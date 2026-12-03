"""Fixed first-score tap at honest Q-sixteen, standard Python only."""

from itertools import permutations
from math import isqrt


def replay(prime, expected):
    assert prime > 13 and 132 % prime
    assert all(prime % n for n in range(2, isqrt(prime)+1))

    def div(a, b):
        return a*pow(b % prime, -1, prime) % prime

    def hull(nodes):
        f = [1]
        for u in nodes:
            g = [0]*(len(f)+1)
            for j, a in enumerate(f):
                g[j] -= u*a
                g[j+1] += a
            f = [a % prime for a in g]
        return f

    def value(f, x):
        return sum(a*pow(x,j,prime) for j,a in enumerate(f)) % prime

    def J(f, x):
        return sum(div(a,j+1)*pow(x,j+1,prime) for j,a in enumerate(f)) % prime

    roots = [x for x in range(prime)
             if (132*x**5-330*x**4+300*x**3-120*x*x+20*x-1) % prime == 0]
    assert len(roots) == 5 and all(x not in (0,1) for x in roots)
    nodes = [0,1]+roots
    F = hull([0]+roots)
    G = {x: J(F,x) for x in roots}
    assert all(G.values())
    b = {}
    for x in nodes:
        f = hull(u for u in nodes if u != x)
        b[x] = div(J(f,1),value(f,x))
    assert all(b.values())

    prod = 1
    count = 0
    for a,q,c,d,e in permutations(roots):
        x,y,v,t = 1-e,1-d,1-c,1-q
        Fa = hull(u for u in [0]+roots if u != a)

        def tap(u):
            return div(J(Fa,u)-div(G[u]*J(Fa,a),G[a]),value(Fa,a))

        Bd = div(b[d]*y*y*tap(d),2)
        Be = div(b[e]*x*x*tap(e),2)
        gate = (x*(3*y-2*t)*Bd*(y-v)*(y-t)
                +y*(3*x-2*t)*Be*(x-v)*(x-t)) % prime
        assert (3*y-2*t) % prime and (3*x-2*t) % prime
        assert Bd and Be and gate
        prod = prod*gate % prime
        count += 1
    assert count == 120 and prod == expected
    print(f"EXACT honest Q16 {prime}: {count} fixed tap orientations, {prod}")


for p, expected in ((479,373),(653,11),(1373,496),(2029,2004)):
    replay(p, expected)
