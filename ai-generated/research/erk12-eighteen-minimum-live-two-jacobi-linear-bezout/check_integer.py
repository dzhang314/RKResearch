"""Exact independent check of both integer Bézout identities."""
import json
from pathlib import Path

c = json.loads(Path(__file__).with_name("certificate.json").read_text())


def check(coeff, bezout):
    f, g = coeff
    a, b, k = (bezout[key] for key in ("a", "b", "constant"))
    result = [0] * max(len(f) + len(a) - 1, len(g) + len(b) - 1)
    for p, q in ((f, a), (g, b)):
        for i, x in enumerate(p):
            for j, y in enumerate(q):
                result[i+j] += x*y
    assert k != 0 and result == [k] + [0]*(len(result)-1)


check(c["jacobi"], c["jacobi_bezout"])
check(c["projected"], c["projected_bezout"])
assert [len(f)-1 for f in c["projected"]] == [30, 20]
print("Independent integer convolution: both Bézout constants nonzero, every nonconstant coefficient zero.")
