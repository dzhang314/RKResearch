#!/usr/bin/env python3
"""Check one exact mixed completion of the released old bank in F13."""
from fractions import Fraction as Q
from pathlib import Path
import json
from runpy import run_path
import sys

here = Path(__file__).resolve().parent
F = run_path(str(here.parent / "dirk12-two-copy-eleven-scalar-control" / "construct-F13.py"))
old = json.loads((here / "changed-stencil-new-old.json").read_text())
p, scale = 13, 8

def residue(x):
    q = Q(x)
    return q.numerator * pow(q.denominator, -1, p) % p

rows = [[scale * residue(x) % p for x in row] for row in old["A"]]
c = [scale * residue(x) % p for x in old["c"]]
assert c == F["mm"](rows, [1] * 10)
z, u = c[8:10]
assert (z, u) == (5, 10)
ports = (0, 5, 6, 7, 8, 9)
C = F["card"](tuple(c[i] for i in ports))
residuals = []
for n, density, values, _ in F["co_trees"](rows, 7):
    scale_for_tree = n * pow(density, -1, p)
    if n < 7:
        assert all(values[i] == scale_for_tree * pow(c[i], n-1, p) % p
                   for i in ports)
    else:
        r = [-sum(values[i] * C[c[i]][j] for i in ports) % p for j in range(6)]
        r.append(scale_for_tree % p)
        assert F["val"](r, z) == F["val"](r, u) == 0
        residuals.append(r)
rref, pivots = F["rref_dims"](residuals, 7)
assert len(pivots) == 3
bank = rows, c, ports, C, rref[:3]

head = (4, 6, 9)
order = (7, 11, 3, 8)
body = (*order, u, z)
grid = (0, 1, *head, *body)
A, b = F["fit"](grid, body, head, order, z, u, bank)
assert len(A) == 18 and all(not any(row[i+1:]) for i, row in enumerate(A))
V = F["co_trees"](A, 12)
assert len(V) == 7813
assert all(density * F["dot"](b, value) % p == 1 for _, density, value, _ in V)
print("released old bank has residual rank 3 and true size-seven copy ports (5, 10)")
print("grid, chronological ordinary body and heads", grid, order, head)
print("exactly 18 stages after literal merge; all 7813 paid rooted equations pass")
assert (13 * F["dot"](b, [pow(x, 12, p) for x in F["mm"](A, [1]*18)])-1) % p == 12
print("the size-thirteen bush has normalized defect 12 mod 13")
if len(sys.argv) > 1:
    Path(sys.argv[1]).write_text(json.dumps(dict(p=13, order=12, A=A, b=b), separators=(",", ":"))+"\n")
