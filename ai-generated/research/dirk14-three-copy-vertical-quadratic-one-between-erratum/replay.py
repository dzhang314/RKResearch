#!/usr/bin/env python3
"""Recheck the immutable one-between scalar-polar source with the actual Yh self."""
from hashlib import sha256
from pathlib import Path

pin = Path(__file__).resolve().parents[1] / "dirk14-three-copy-vertical-quadratic-one-between-cap"
manifest = pin / "SHA256SUMS"
source = pin / "polar.py"
assert sha256(manifest.read_bytes()).hexdigest() == (
    "ceed147b3b0d26c1faa54d2e95274a06f54643c5cc7971c3661635397925d200"
)
assert sha256(source.read_bytes()).hexdigest() == (
    "de87641a15e1dd7f9b99802a4f41430bb766128f72610b1b3d2a3db3bd8c78b3"
)
code = source.read_text()
for old, new in (
    ("def clear(p,out):", "def clear(p,out,clock):"),
    ("+(-JJ-p*FF)*(J0*FF-JJ*T0)", "+(-clock*JJ-p*FF)*(J0*FF-JJ*T0)"),
    ("gg=clear(p,Q).gcd(clear(p1,R2))", "gg=clear(p,Q,P(1)).gcd(clear(p1,R2,Z))"),
):
    assert code.count(old) == 1
    code = code.replace(old, new)
print("Canonical polar source pinned; the true Yh self is Z*k-p1(Z).")
exec(compile(code, str(source) + " [actual Yh]", "exec"), {"__name__": "__main__"})
