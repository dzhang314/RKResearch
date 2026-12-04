from fractions import Fraction as F
from itertools import combinations
import sys


def direct_rank(rows):
    rows = [list(map(F, r)) for r in rows]
    rank = 0
    for j in range(len(rows[0]) if rows else 0):
        pivot = next((i for i in range(rank,len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        v = rows[rank][j]
        for i in range(rank+1,len(rows)):
            u = rows[i][j]
            rows[i] = [v*x-u*y for x,y in zip(rows[i],rows[rank])]
        rank += 1
    return rank


def actual_splitting(rank):
    # Two masks and an exterior origin use the same numerical clock, but
    # each class has its own actual stage-profile constraint.
    clock = (0,0,0,0,3,3,0,0,0,1,-4)
    groups = ((0,1),(2,3),(4,5),(6,7,8))
    w = (0,0,0,0,0,0,2,2,2,-1,3)
    profiles = [[1,clock[i],*(int(i in g) for g in groups[:3]),w[i]]
                for i in range(len(clock))]
    directions = []
    for g in groups:
        for i in g[:-1]:
            u = [0]*len(clock)
            u[i], u[g[-1]] = 1, -1
            assert all(sum(u[j]*row[j] for j in range(len(clock)))==0
                       for row in zip(*profiles))
            directions.append(u)
    ix = [i for i,x in enumerate(clock) if x == 0]
    local_dirs = [[u[i] for i in ix] for u in directions if any(u[i] for i in ix)]
    assert rank(local_dirs) == len(ix)-rank([profiles[i] for i in ix]) == 4
    # Project each entire same-clock class to its actual last coordinate.
    raw = (3,-3,0,0,0,0,-4,2,7,1,9)
    reduced_v = [sum(raw[i] for i in g) for g in groups]
    reduced_h = [sum(raw[i]*w[i] for i in g) for g in groups]
    assert reduced_v == [0,0,0,5] and reduced_h == [0,0,0,10]


def exact_charges(rank):
    for j in (4,5):
        proper = (-5,-2,1,4,7)[:j-1]
        ratios = (2, -3, 5, 0)[:j-1]
        # Some head-only rows precede even the first weighted occurrence at
        # their label; one label equals the *coming* weighted pivot 13.
        alternatives = (-11, proper[0], proper[-1], 13, 17, 31)
        for anchor in (0,1):
            for d in range(len(alternatives)+1):
                for charge in combinations(alternatives,d):
                    inputs = [
                        [*(z**(anchor+i) for i in range(j+1)),
                         *(-w*z**(anchor+i) for i in range(j-3))]
                        for z,w in zip(proper,ratios)
                    ]
                    inputs.extend([[0]*(j+1)+[z**i for i in range(j-3)]
                                   for z in charge])
                    output = [[z**i for i in range(j-2)] for z in charge]
                    assert j+1+j-3-rank(inputs) >= 2+max(0,j-3-d)
                    assert j-2-rank(output) == max(0,j-2-d)
                    assert j+1+j-3-rank(inputs) > j-2-rank(output)
                    for z in charge:
                        # For a head-only row, input and output readings
                        # are nonzero factors of q_*(z), R_*(z), respectively.
                        assert z**anchor != 0


if __name__ == "__main__":
    mode, = sys.argv[1:]
    if mode == "standard":
        import sympy as s
        rank = lambda rows: s.Matrix(rows).rank() if rows else 0
    else:
        assert mode == "direct"
        rank = direct_rank
    actual_splitting(rank)
    exact_charges(rank)
    print("actual mask and exterior-origin sums split even at one shared numerical clock")
    print("both grades and anchor choices: all 256 head-only charge assignments pass")
