#!/usr/bin/env python3
"""Replay fixed high-gate leaves and reflected exact no-doubling guards."""
import hashlib
from itertools import permutations
from math import isqrt, prod
from pathlib import Path
import subprocess
import sys

D = (1, -27, 225, -825, 1485, -1287, 429)
GUARDS = {202751: 95333, 202987: 166088}
LEAVES = (
    ("dirk14-m4-rank-three-corefree-anchored-quartic",
     "d3f7c483b73ba41bd71e8f0c77d386519c7b6cf033e654513b110ab36e87b2a2"),
    ("dirk14-m4-rank-three-corefree-omitted-clock",
     "95f3ce9c12e44666c346f849ccfd7d34bcdeed9a4c880a4af91dd6f32273f8cc"),
    ("dirk14-m4-rank-three-corefree-exactly-five-heads",
     "5fb8d97d6fe665173cc5ec89ac0d8ed43ef2233939ad04a5da766cf872a0cba7"),
    ("dirk14-m4-rank-three-corefree-two-core-exclusion",
     "c94bab2a10045165b2fe8e9ccdee052eaa2cd7e617013bd038cadb85a634d9da"),
    ("dirk14-m4-rank-three-corefree-active-pole-exclusion",
     "2f031580e4693d1d93a9f5c000d5011a35ceaa6b9f37bdfafe88cc5b551e9639"),
)


def at(f, x, p):
    y = 0
    for a in reversed(f):
        y = (y*x+a) % p
    return y


def reflected_guard():
    for p, expected in GUARDS.items():
        assert all(p % k for k in range(2, isqrt(p)+1))
        assert D[-1] % p
        roots = tuple(x for x in range(p) if at(D, x, p) == 0)
        assert len(roots) == 6 and set(roots) == {(1-x) % p for x in roots}
        assert 0 not in roots and 1 not in roots
        tests = [(a-2*b) % p for a,b in permutations((*roots,1),2)]
        assert len(tests) == 42 and all(tests)
        got = prod(tests) % p
        assert got == expected
        print(f"split {p}: 42 reflected no-doubling guards, product {got}")


def exact_leaves():
    here = Path(__file__).resolve().parent
    for name, digest in LEAVES:
        folder = here.parent / name
        script = folder / "replay.py"
        assert hashlib.sha256(script.read_bytes()).hexdigest() == digest, name
        m = subprocess.run([sys.executable, "-B", str(script)], cwd=folder,
                           check=True, text=True, capture_output=True)
        assert m.stdout.strip() == (folder/"replay.log").read_text().strip(), name
        print(f"{name}: {digest}")
        print(m.stdout, end="")


if __name__ == "__main__":
    reflected_guard()
    exact_leaves()
