"""Independently verify literal rooted-tree equations on the two CSVs."""
import csv
from functools import cache
from math import factorial, prod
from pathlib import Path

@cache
def trees(n):
    if n == 1:
        return ((),)
    pool = tuple((k, t) for k in range(1, n) for t in trees(k))
    def fill(rem, low):
        if rem == 0:
            yield ()
        for i in range(low, len(pool)):
            k, t = pool[i]
            if k > rem:
                break
            for rest in fill(rem-k, i):
                yield (t, *rest)
    return tuple(fill(n-1, 0))

@cache
def size(t):
    return 1+sum(map(size, t))

@cache
def tree_factorial(t):
    return size(t)*prod(map(tree_factorial, t))

def check(file, m, defect):
    root = Path(__file__).resolve().parent
    with (root / file).open(newline="") as f:
        records = list(csv.reader(f))
    assert records[0] == ["stage","b",*(f"a{i}" for i in range(1,21))]
    vals = [list(map(int,r)) for r in records[1:]]
    assert [r[0] for r in vals] == list(range(1,21))
    b, A = [r[1] for r in vals], [r[2:] for r in vals]
    assert all(len(a)==20 and not any(a[i:]) for i,a in enumerate(A))
    assert all(0<=v<m for r in vals for v in r[1:])
    @cache
    def extension(t):
        v = phi(t)
        return tuple(sum(a[j]*v[j] for j in range(i))%m for i,a in enumerate(A))
    def phi(t):
        branches = tuple(map(extension,t))
        return tuple(prod(v[i] for v in branches)%m for i in range(20))
    def weight(t):
        return sum(x*y for x,y in zip(b,phi(t)))%m
    all_t = [t for n in range(1,13) for t in trees(n)]
    assert len(all_t)==len(set(all_t))==7813
    assert all((tree_factorial(t)*weight(t)-1)%m==0 for t in all_t)
    t=()
    for _ in range(12):
        t=(t,)
    assert (factorial(13)*weight(t)-1)%m == defect
    print(f"mod {m}: 20 strict stages, {len(all_t)} exact rooted conditions, order-13 chain defect {defect}")
    return vals

a=check("tableau-F41.csv",41,11)
b=check("tableau-Z1681.csv",1681,52)
assert a == [[v%41 for v in row] for row in b]

# Check the reconstructed tableaus as well as the standalone CSVs when supplied.
if __name__ == "__main__":
    import json
    import sys
    if len(sys.argv) == 2:
        with open(sys.argv[1]) as stream:
            for line, vals, modulus in zip(stream, (a,b), (41,1681), strict=True):
                result = json.loads(line)
                assert result["modulus"] == modulus
                got = result["tableau"]
                for i,(row,weight) in enumerate(zip(got["A"],got["b"],strict=True)):
                    assert len(row)==i and vals[i]==[i+1,weight,*row,*([0]*(20-i))]
            print("Both reconstructed literal tableaux match their CSVs.")
