from pathlib import Path
import runpy

from sympy import Poly, QQ, cancel, fraction, gcd, rem, sqrt

p = Path(__file__).resolve().parent.parent
if not (p / "erk12-nineteen-protected-two-five-nonfixed-pole-u-first-free-marker").is_dir():
    p = Path.cwd() / "ai-generated" / "research"
orig = runpy.run_path(str(
    p / "erk12-nineteen-protected-two-five-nonfixed-pole-u-first-free-marker" / "replay.py"
))
y, X, t, sig = [orig[s] for s in ("y", "X", "t", "sig")]
P, d5 = orig["P"], orig["D5"]
quad, rad = orig["quad"], orig["rad"]
_, _, projection = orig["exact_markers"]()
assert Poly(projection, y).degree() == 95
assert Poly(rad, y).degree() == 3 and gcd(projection, rad) == 1
print("free-scale and eleventh cubic: degrees 95, 3; exact gcd 1")

h = X**2-sig*X+(8*sig-20)/3
divided = cancel((16*d5(t*X)-X**3*P(X)*d5(2*t))/(X-2))
assert fraction(divided)[1] == 1
r = Poly(rem(divided, h, X), X)
assert r.degree() == 1
u = 1+sqrt(15)/3
K = QQ.algebraic_field(u)
assert quad.subs(y, u).expand() == 0
assert K.from_sympy((y*y+y-8).subs(y, u)) != K.zero
qs = [Poly(z.subs(y, u), t, domain=K) for z in r.all_coeffs()]
assert [v.degree() for v in qs] == [5, 5]
assert gcd(*qs).is_one
print("origin relay: two degree-five scale equations have gcd 1 over full Q(sqrt(15))")
