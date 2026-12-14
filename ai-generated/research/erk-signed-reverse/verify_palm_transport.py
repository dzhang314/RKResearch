"""Check the common next-order palms, not the other rooted order conditions."""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import factorial, gcd, lcm
from pathlib import Path
from subprocess import check_output
from sys import executable

import verify_projected_pair as source

BASE = Path(source.__file__).resolve().parent
WIDTHS = (22, 24, 29, 32, 38, 44, 50, 57, 64, 70)
# Optional single-tableau comparison. The other hashes are in source.PAIRS
# and source.UNIFORM; no additional tableau data are stored here.
FILES = {
    11: "eee67e7ed86087f763468b8d8cb5336e579e585d7f108124f7a6877ad613296a",
    12: "503b1b88467f56c01e905fb2067541208dd90f3e315606135b0c219f519da148",
    13: "3e2ff508c8b001f90e1a184424c091f6ca64a653255e2930888bc73db0785593",
    14: "46cf0d0385b89312d9770738070f47d6fdddd96ed8a039d80fbe51a60fae9fa8",
    15: "ae98a6595c71605d4c5c1d93f09f7fad5f83f152eae02dacf3badd311be2f10e",
    18: "2e6443820eea633d500b86f75d22935551d32f518289ed3f9a9cb244f07cd61d",
    19: "623b854408d3292b5229ce2adcf98114931aa0566d862e429ee732d9a4c10662",
    20: "172b4074ca84dc5546907eacc434780a980662b1bfaa51c99e6b43ecab2e5e44",
}


def bezout(a, b):
    g = gcd(a, b)
    if b:
        x = pow(a // g, -1, abs(b // g))
        y = (g - a*x) // b
    else:
        x, y = (1 if a >= 0 else -1), 0
    assert x*a + y*b == g
    return g, x, y


def check(p, s, grid, details):
    if not grid and p in FILES:
        tag = f"{p}-factorial-{s}"
        path = {11: BASE.parent / "erk11-twenty-two-shared-origin/tableau.json",
                12: BASE.parent / "erk12-twenty-four-forward-alias/tableau.json"
                }.get(p, BASE / f"order-{tag}/tableau-{tag}.json")
        data, expected, digest = path.read_bytes(), None, FILES[p]
    else:
        args = ["--grid", str(grid)] if grid else []
        data = check_output([executable, "-B", BASE / "projected_middle.py", str(p), *args])
        expected, digest = source.PAIRS[p, s][grid-1] if grid else source.UNIFORM[p]
    assert sha256(data).hexdigest() == digest
    literal = json.loads(data)
    rows = [[Fraction(x) for x in row] for row in literal["A"] + [literal["b"]]]
    assert len(rows) == s+1 and all(len(row) == i for i, row in enumerate(rows))
    D = lcm(*(x.denominator for row in rows for x in row))
    assert D == int(literal.get("coefficient_common_denominator", D))
    if expected is not None:
        assert D == expected
    if not grid:
        assert factorial(p)**7 % D == 0

    # u = Db^T (DA)^k. For a j-leaf bush under k unary extensions
    # the integer moment has scale D^(k+j+1) and tree factorial (k+j+1)!/j!.
    scaled = [[int(x*D) for x in row] for row in rows]
    u = scaled.pop()
    c = list(map(sum, scaled))
    powers = [[x**j for x in c] for j in range(p+1)]
    P = [None]*(p+1)
    for k in range(p+1):
        for j in range(p-k+1):
            n = k+j+1
            m = (factorial(n)//factorial(j)) * sum(a*b for a,b in zip(u, powers[j]))
            if n <= p:
                assert m == D**n
            else:
                P[j] = Fraction(m-D**n, D**n)
        u = [sum(u[i]*scaled[i][r] for i in range(r+1,s)) for r in range(s)]
    g, x, y = bezout(P[4].numerator, P[8].numerator)
    assert g == 1
    a, b = x * P[4].denominator, y * P[8].denominator
    assert a*P[4] + b*P[8] == 1
    g02 = gcd(P[0].numerator, P[2].numerator)
    assert g02 == {14: 7, 15: 572}.get(p, 13 if (p,grid) == (18,1) else 1)
    assert factorial(p) % g02 == 0
    if details:
        print(f"p={p} grid={grid} D={D}")
        print(" ".join(f"P{j}={P[j]}" for j in (0,2,4,6,8)))
        print(f"{a} P4 + ({b}) P8 = 1")
    return D, P


def common(P, Q, indices):
    """Least positive integer target common to both integer linear combinations."""
    L = lcm(*(row[j].denominator for row in (P,Q) for j in indices))
    a = [int(L*P[j]) for j in indices]
    d = [int(L*(P[j]-Q[j])) for j in indices]
    h = gcd(*d)
    size = len(a)
    G, v = 0, [0]*size
    # Generate ker(d) over Z, then compute a Bezout combination for its image.
    for i, j in (combinations(range(size), 2) if h else ((i,i) for i in range(size))):
        w = [0]*size
        if h:
            w[i], w[j] = d[j]//h, -d[i]//h
        else:
            w[i] = 1
        G, x, y = bezout(G, sum(r*s for r,s in zip(a,w)))
        v = [x*r+y*s for r,s in zip(v,w)]
    assert G > 0
    coeffs = [Fraction(L*r,G) for r in v]
    assert all(sum(c*row[j] for j,c in zip(indices,coeffs)) == 1 for row in (P,Q))
    return G//gcd(G,L), coeffs


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--uniform", action="store_true", help="also check ten single tableaux")
    parser.add_argument("--details", action="store_true", help="print all exact coefficients")
    args = parser.parse_args()
    assert set(source.PAIRS) == {(p,WIDTHS[p-11]-1) for p in range(13,21)}
    assert all(len(pair) == 2 for pair in source.PAIRS.values())
    for (p,s) in sorted(source.PAIRS):
        (D,P), (E,Q) = [check(p,s,i,args.details) for i in (1,2)]
        g,x,y = bezout(D,E)
        k = next(i for i in range(1,5) if factorial(p)**i % g == 0)
        bad = [next(q for q in range(p+1,200) if n % q == 0 and
                    all(q % t for t in range(2,q))) for n in (D,E)]
        assert bad[0] != bad[1]
        degree = 2 if p <= 15 else 6
        target, coeffs = common(P,Q,[0,2] if degree == 2 else [0,2,6])
        assert target == {14: 7, 15: 572, 18: 13}.get(p, 1)
        assert factorial(p) % target == 0
        assert all(factorial(p) % a.denominator == 0 for a in coeffs)
        obstruction, _ = common(P,Q,range(degree))
        while (d := gcd(obstruction, factorial(p))) > 1:
            obstruction //= d
        assert obstruction > 1
        print(f"p={p} s={s} gcd={g} k={k} primes={bad} degree={degree} unpaid={obstruction}")
        if args.details:
            print(f"{x} D1 + ({y}) D2 = {g}")
            print("common coefficients:", *coeffs)
    if args.uniform:
        for p,s in enumerate(WIDTHS, 11):
            check(p,s,0,args.details)
        print("Additional single-tableau checks passed for p=11..20.")


if __name__ == "__main__":
    main()
