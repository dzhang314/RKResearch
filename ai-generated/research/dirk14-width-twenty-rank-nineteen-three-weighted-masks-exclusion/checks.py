from fractions import Fraction as F
from itertools import combinations
from math import prod
import sys


def rational_rank(rows):
    rows = [list(map(F, row)) for row in rows]
    k = 0
    for j in range(len(rows[0]) if rows else 0):
        pivot = next((r for r in range(k, len(rows)) if rows[r][j]), None)
        if pivot is None:
            continue
        rows[k], rows[pivot] = rows[pivot], rows[k]
        v = rows[k][j]
        rows[k] = [x / v for x in rows[k]]
        for r in range(k + 1, len(rows)):
            q = rows[r][j]
            rows[r] = [x - q*y for x, y in zip(rows[r], rows[k])]
        k += 1
    return k


def local_count_and_charges(rank):
    # An exact local dimension fixture realizing t=r=7 in a 20-row ambient.
    blocks = [[[1,-1,0,0],[1,1,-2,0],[0,0,0,1]]]*3 + [
        [[1,-1],[1,1]]]*4
    assert sum(len(b[0]) for b in blocks) == 20
    assert sum(len(b[0])-rank(b) for b in blocks) == 3
    admissible = [(t, 14-t) for t in range(21) if 0 <= 14-t <= 7]
    assert min(t-3 for t, r in admissible) == 4
    for roots in ((0,-5,-1,4), (-8,-3,1,9)):
        assert rank([[z**j for j in range(4)] for z in roots]) == 4

    # Put zero head at the fourth actual proper witness. Check every charge
    # subset, allowing a different ratio on another row at any such clock.
    points, ratios = (-4, -1, 3, 7), (F(2,3), F(-1,2), F(4,7), F(0))
    for d in range(5):
        for chosen in combinations(range(4), d):
            charge_points = [points[i] for i in chosen]
            inputs = [[*(z**j for j in range(1,7)), -z*w,-z*z*w]
                      for z,w in zip(points, ratios)]
            inputs.extend([[0]*6+[1,z] for z in charge_points])
            assert 8-rank(inputs) >= 2+max(0,2-d)
            output_checks = [[1,z,z*z] for z in charge_points]
            assert 3-rank(output_checks) == max(0,3-d)
            assert 8-rank(inputs) > 3-rank(output_checks)
            # Distinct head-to-weight ratios at a charge imply equality of
            # two evaluations of the same primitive only for R(z)=0.
            for i in chosen:
                w, new = ratios[i], ratios[i]+F(1,3)
                assert rank([[1,-w],[1,-new]]) == 2
            assert rank([row[-2:] for row in inputs]) == 2


def symbolic():
    import sympy as s
    rank = lambda a: s.Matrix(a).rank() if a else 0
    local_count_and_charges(rank)
    x, p1, p2, p3, p4, p5 = s.symbols("x p1 p2 p3 p4 p5")
    points = [p1,p2,p3,p4,p5]
    v5 = s.prod(x-z for z in points)
    observed = s.diff(x*x*v5, x).subs(x,p4)
    predicted = p4*p4*s.prod(p4-z for z in points if z != p4)
    assert s.simplify(observed-predicted) == 0


def direct():
    local_count_and_charges(rational_rank)
    for points in ((-7,-2,1,3,11), (9,-1,8,-5,1), (-8,-3,-7,-2,-1)):
        p4 = points[3]
        poly = [0,0,1]
        for z in points:
            new = [0]*(len(poly)+1)
            for i,k in enumerate(poly):
                new[i] -= z*k
                new[i+1] += k
            poly = new
        derivative = sum(j*k*p4**(j-1) for j,k in enumerate(poly) if j)
        assert derivative == p4*p4*prod(p4-z for z in points if z != p4) != 0


if __name__ == "__main__":
    mode, = sys.argv[1:]
    assert mode in ("standard", "direct")
    (symbolic if mode == "standard" else direct)()
    print("local physical rank census: at least four effective labels off the masks")
    print("origin plus three heads refund the fifth diagonal; all 16 charge sets close")
    print("anchored strict fifth primitive has nonzero derivative at the fourth")
