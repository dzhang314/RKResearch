#!/usr/bin/env python3
"""Run the checked identical literal early-row gate, not a stage quotient."""
import contextlib
from hashlib import sha256
import io
from pathlib import Path
from runpy import run_path

here=Path(__file__).resolve().parent.parent
head=here/"dirk14-degree-seven-two-off-repeated-exterior-nonflat-one-zero-cap"
m=sha256((head/"SHA256SUMS").read_bytes()).hexdigest()
assert m=="5b94bb56fbed51de191e690de5c4dd09861f0654119798967a7bc31c6acbbf50"
for line in (head/"SHA256SUMS").read_text().splitlines():
    wanted,name=line.split("  ")
    assert sha256((head/name).read_bytes()).hexdigest()==wanted
buf=io.StringIO()
with contextlib.redirect_stdout(buf):
    run_path(str(head/"replay.py"))
assert buf.getvalue()==(head/"expected.txt").read_text()
print("Identical literal column gate: 720 live original fourth-row pivots and failures.")
