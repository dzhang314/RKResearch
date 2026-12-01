#!/usr/bin/env python3
"""Replay unchanged finite polynomial certificates and the new raw sample identities."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from os import environ, pathsep
from pathlib import Path
from subprocess import run
from sys import argv

assert len(argv) == 2 and argv[1] in ("fast", "direct")
mode = argv[1]
here = Path(__file__).resolve().parent
roots = tuple(Path(r).resolve() for r in environ.get("RK_M5_INPUT_ROOTS", str(here.parent)).split(pathsep))
rows = (here / "PINNED.tsv").read_text().splitlines()
for row in rows[1:]:
    name, expected = row.split("\t")
    folder = next(r / name for r in roots if (r / name / "SHA256SUMS").exists()
                  and sha256((r / name / "SHA256SUMS").read_bytes()).hexdigest() == expected)
    out = run(["bash", str(folder / "replay.sh"), mode], check=True, capture_output=True).stdout
    assert out == (folder / "replay.txt").read_bytes(), name
    print(name, "exact replay matched", sha256(out).hexdigest(), flush=True)

# These are only convenience checks for the new raw row calculation.
# The general identities are proved algebraically in the manuscript.
theta = nu = 0
for u, r, w, m, n in product((-3, -1, 2), (-4, 1, 5), (-2, 3, 4), (-2, 1), (-1, 3)):
    assert u * r * w * (u - r) * (u - w)
    d_r, d_p = F(m), F(n)
    D = (d_p * u + d_r * r) / w
    d_0 = D - d_p - d_r
    if not D:
        continue
    if mode == "fast":
        e_0, e_p, e_r = F(r - u), F(-r), F(u)
        ratio = d_0 - d_r * e_0 / e_r
    else:
        e_0, e_p, e_r = (F(1, (z-a)*(z-b)) for z, a, b in ((0, u, r), (u, 0, r), (r, 0, u)))
        ratio = (d_0 * e_r - d_r * e_0) / e_r
    assert e_0 + e_p + e_r == 0 and u * e_p + r * e_r == 0
    assert ratio == D * (1 - F(w, u)) and ratio
    theta += 1
    if mode == "fast":
        d_head = F(w, u) * D
        d_clean = D - d_head
    else:
        d_clean, d_head = (u * D - w * D) / u, (w * D) / u
    assert d_clean + d_head == D and u * d_head == w * D
    assert d_clean / D == ratio / D and d_clean
    nu += 1
print("Raw two-cut theta and nu sample identities", theta, nu)
