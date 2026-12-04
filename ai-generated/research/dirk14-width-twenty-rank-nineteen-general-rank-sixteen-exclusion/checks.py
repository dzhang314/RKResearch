from itertools import product
from math import prod
import sys


def symbolic_probe_maker(nodes):
    import sympy as s

    x = s.symbols("x")
    table = {}
    for j in (3,4):
        for a in (0,1,2):
            p = s.Poly(x**a*s.prod(x-z for z in nodes[:j]), x)
            jp = s.integrate(p.as_expr(),x)
            assert jp.subs(x,0) == 0
            h, u0 = s.symbols("h u0")
            assert s.solve(h*u0,u0) == [0]
            vals = {q:int(p.eval(q)) for q in (*nodes,0,37)}
            table[j,a] = lambda q, vals=vals: vals[q]
    return table


def direct_probe_maker(nodes):
    return {(j,a): (lambda q,j=j,a=a: q**a*prod(q-z for z in nodes[:j]))
            for j in (3,4) for a in (0,1,2)}


def cases(make_probes):
    nodes = (-7,2,-4,5,11)
    probes = make_probes(nodes)
    total = 0
    for scale in (0,2,-5):
        observed = set()
        for choices in product(range(3),repeat=6):
            rows, pivot = [], []
            for j,kind in enumerate(choices):
                # In chronological gap j, place no origin, one silent
                # zero, or three origins (two with arbitrary signed heads).
                if kind == 1:
                    rows.append((0,0,0))
                elif kind == 2:
                    rows.extend([(0,3*scale,3),(0,0,0),(0,-scale,-1)])
                if j < 5:
                    # Head-only row at the very coming weighted label,
                    # and another at a separate numerical head-only site.
                    rows.extend([(nodes[j],0,6),(37,0,-9)])
                    pivot.append(len(rows))
                    rows.append((nodes[j],-1 if j%2 else 2,4))

            def anchor(last):
                return int(any(x==0 and h for x,v,h in rows[:pivot[last-1]]))

            def verify(last, power, exponent, budget):
                prefix = rows[:pivot[last-1]]
                p = probes[last-1,power]
                assert all(v*p(x)==0 for x,v,h in prefix)
                # Explicit pivot: a zero strict input leaves zero output.
                assert 0*rows[pivot[last-1]][1]*p(nodes[last-1]) == 0
                d = last-1 + power
                raw = 1 if d<=4 else d-3
                if exponent:
                    origins = [(x,v,h) for x,v,h in prefix if x==0 and h]
                    assert origins and all(p(x)==0 for x,v,h in origins)
                    assert raw-1 == budget
                else:
                    assert all(v==h==0 for x,v,h in prefix if x==0)
                    assert raw == budget

            fourth, fifth = anchor(4), anchor(5)
            observed.add((fourth,fifth))
            if fourth == fifth:
                verify(4,fourth,fourth,1-fourth)
                verify(5,fifth,fifth,1)
                verify(5,fifth+1,fifth,2)
            else:
                assert (fourth,fifth)==(0,1)
                verify(4,0,0,1)
                verify(4,1,0,1)
                verify(5,1,1,1)
                verify(5,2,1,2)
            total += 1
        assert observed == {(0,0),(0,1),(1,1)}
    assert total == 3*3**6


if __name__ == "__main__":
    mode, = sys.argv[1:]
    assert mode in ("standard","direct")
    cases(symbolic_probe_maker if mode=="standard" else direct_probe_maker)
    print("2187 original prefix patterns: every same- and mixed-exponent read retains its error degree")
