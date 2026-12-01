#!/usr/bin/env python3
"""Pin the established unconditional all-tree bound used as an input."""
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path

here=Path(__file__).resolve().parent
roots=[Path(r).resolve().parent.parent for r in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
for line in (here/"FLOOR-SHA256SUMS").read_text().splitlines():
    expected, rel=line.split(maxsplit=1)
    valid=[root/rel for root in roots if (root/rel).is_file() and sha256((root/rel).read_bytes()).hexdigest()==expected]
    assert valid, (rel,expected)
    print(f"Unconditional native input bytes: {rel} {expected}")
