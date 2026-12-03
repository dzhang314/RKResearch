#!/usr/bin/env python3
"""Exact original-copy placement lift, with no use of a physical first-four hull."""
import sympy as S

from hashlib import sha256
from pathlib import Path

base = Path(__file__).resolve().parents[1]
pins = {
    "dirk14-three-copy-nonflat-late-original-six": "4842d9703c92ddfd992b82f15956ec001c672d705e71bc4fa0967e33c2a30236",
    "dirk14-three-copy-nonflat-late-original-seventh-cap": "9216be89c8d1f1897a0759ec47a8f902255fd1a87f45f6762f3edc0d2e96b95b",
}
for name, digest in pins.items():
    m = base / name / "SHA256SUMS"
    assert sha256(m.read_bytes()).hexdigest() == digest
    for line in m.read_text().splitlines():
        c, file = line.split(maxsplit=1)
        assert sha256((m.parent / file).read_bytes()).hexdigest() == c
print("Original first-return and seventh-debt certificates pinned.")


Y, s, t, alpha = S.symbols("Y s t alpha")
q = S.Rational
e = Y**2-Y+q(1, 5)
R = Y**3-s*Y**2+t*Y-(q(1, 5)-q(3, 10)*s+t/2)
F4 = Y*R
F5 = (Y-1)*F4
r = alpha*Y*e
J = lambda p: S.integrate(S.expand(p), Y)
A = 5*s-5*t-4
k = alpha/(6*A)
ell, rem = S.div(S.cancel(J(r)/(alpha*Y)-(k/alpha)*R), e, Y)
assert rem == 0 and S.degree(ell, Y) <= 1
assert S.cancel(J(r)-ell*r-k*F4) == 0
assert S.cancel(k-alpha*(q(1, 4)-S.diff(ell, Y))) == 0
assert S.cancel(S.rem(R, e, Y)+(2*Y-1)*A/10) == 0
assert S.cancel(S.rem(S.cancel(J(r)/(alpha*Y)), e, Y)+(2*Y-1)/60) == 0
assert J(F5).subs(Y, 1) == 0 and J(F5).subs(Y, 0) == 0
assert S.discriminant(e, Y) == q(1, 5)
assert e.subs(Y, 0) == e.subs(Y, 1) == q(1, 5)
print("True scalar contact recovers the affine primitive, independently of original-copy placement.")
print("The scalar pole forces two distinct exterior roots of e and hence two zero singleton heights.")
