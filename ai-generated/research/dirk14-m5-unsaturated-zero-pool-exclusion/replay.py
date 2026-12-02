#!/usr/bin/env python3
"""Exact fixed-node census + byte-pinned preceding scalar leaves (stdlib only)."""
from hashlib import sha256
from itertools import combinations
from math import isqrt
from pathlib import Path
import subprocess
import sys

D = (1, -27, 225, -825, 1485, -1287, 429)
EXPECTED = {
    1361: ((228, 425, 610, 752, 937, 1134), 1342),
    1237: ((184, 435, 507, 731, 803, 1054), 1040),
}
SIBLINGS = (
    ("dirk14-m4-rank-three-fifth-ingress",
     "a7c482a359bf90d4b6b5319e69182263b02a69549e36042981e8ad58235e23e3"),
    ("dirk14-m4-zero-pool-clean-chronology",
     "c60f65400bea8d4de79df026319b8d6894ff123cb2a75f21307a18a26332cc6f"),
    ("dirk14-m4-rank-three-zero-pool-fifth-exclusion",
     "70274622ea28e102926d2557ab7af5d95f7d64b08805864f542d8b376ce396d6"),
)


def at(f, x, p):
    y = 0
    for a in reversed(f):
        y = (y*x+a) % p
    return y


def third_law_grid():
    for p, (known_roots, known_product) in EXPECTED.items():
        assert all(p % j for j in range(2, isqrt(p)+1))
        assert D[-1] % p and at(D, 0, p) and at(D, 1, p)
        roots = tuple(r for r in range(p) if at(D, r, p) == 0)
        assert roots == known_roots and len(roots) == 6
        labels = (1, *roots)
        n, total = 0, 1
        for a, b in combinations(labels, 2):
            for c in labels:
                if c in (a, b):
                    continue
                value = (c*(a*a+b*b-4*a*b)+a*b*(a+b)) % p
                assert value, (p, a, b, c)
                total = (total*value) % p
                n += 1
        assert n == 105 and total == known_product
        print(f"split {p}: {n} fixed third-gate triples; product {total}")


def scalar_leaves():
    here = Path(__file__).resolve().parent
    for name, digest in SIBLINGS:
        folder = here.parent / name
        script = folder / "replay.py"
        assert sha256(script.read_bytes()).hexdigest() == digest, name
        result = subprocess.run([sys.executable, "-B", str(script)], cwd=folder,
                                check=True, capture_output=True, text=True)
        assert result.stdout.strip() == (folder/"replay.log").read_text().strip(), name
        print(f"{name}: {digest}")
        print(result.stdout, end="")


if __name__ == "__main__":
    third_law_grid()
    scalar_leaves()
