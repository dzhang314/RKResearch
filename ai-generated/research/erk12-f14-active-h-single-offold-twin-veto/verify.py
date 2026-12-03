"""Exact F14 twin guard, grade and barycentric-identity replay."""
from hashlib import sha256
from itertools import combinations
from os import environ
from pathlib import Path
from runpy import run_path

import sympy as S

here = Path(__file__).resolve().parent
name = "erk12-f14-active-h-safe-delay-singleton-veto"
dep = here.parent / name
if not dep.is_dir():
    dep = Path(environ["RK_RESEARCH_DIR"]) / name
manifest = dep / "MANIFEST.sha256"
assert sha256(manifest.read_bytes()).hexdigest() == (
    "d4b56b891b9b0bb9cb306a8d8fa0fdbd43c38a944f5e7e1547a16c9a9381c3a4"
)
for line in manifest.read_text().splitlines():
    digest, fn = line.split()
    assert sha256((dep / fn).read_bytes()).hexdigest() == digest
run_path(str(dep / "verify.py"))

x = S.symbols("x")
for n in (3, 4):
    nodes = S.symbols(f"z:{n}")
    W = [1 / S.prod(a - b for b in nodes if a != b) for a in nodes]
    for m in range(n):
        p = sum(
            a**m * w * S.prod(x - b for b in nodes if a != b)
            for a, w in zip(nodes, W)
        )
        assert all(
            S.cancel(S.expand(p).coeff(x, k) - int(k == m)) == 0
            for k in range(n)
        )
    affine = S.symbols("u") + S.symbols("v") * x
    for m in range(n - 2):
        assert S.cancel(sum(w * a**m * affine.subs(x, a) for a, w in zip(nodes, W))) == 0
    # Safe and true response budgets in each physical stencil.
    g = n + 6
    assert g - 9 == n - 3
    assert g - 7 == n - 1
    assert g - 8 == n - 2
    assert max((j - 2 for j in range(g - 7 + 1))) <= g - 9
    assert max((j - 1 for j in range(g - 8 + 1))) <= g - 9
    print(f"{n} generic labels: exact constant/affine cofactor, lower {n}, delayed {n-1}")
assert tuple(sum(j <= g - cost for j in range(8)) for g, cost in
             ((11, 9), (11, 7), (11, 8))) == (3, 5, 4)
chronologies = list(combinations(range(5), 2))
unit = [pair for pair in chronologies if pair[-1] == 4]
nonunit = [pair for pair in chronologies if pair[-1] != 4]
assert len(unit) == 4 and len(nonunit) == 6
for a, b in chronologies:
    classes = [a if i == b else i for i in range(5)]
    assert len(set(classes)) == 4
    assert len(classes[:b]) == len(set(classes[:b]))
    if b != 4:
        assert len(set(classes[:4])) == 3 and classes[4] == 4
print("all 10 chronologies: 4 terminal twin, 6 nonterminal twin, strict difference reads each class once")
