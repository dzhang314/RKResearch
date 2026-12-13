"""Held one oriented rank-two reparameterization of the pinned line selector."""
from hashlib import sha256
from pathlib import Path
import sys

PARENT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-plus-orbit-scale-envelope-selector"
MANIFEST = "0e8aefafd3bdb3bf3bd2aaed0a9217b3da8c87391a57d2add03c2b42fdd0dbee"
SOURCE = "95a6b9c1377f7a2110a63ffc46ee22736b5ea14ff850dd2855590f93eef510b0"
PROOF = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-two-oriented-line-orbits"
PROOF_SHA = "ed6c1e4c49460deb6ac9e0485f87af2203ef66ca44ec69c7729c0270980d7df9"
EDITS = [
    [
        "    # Only the orbit Z^2+8 Z+34 is enabled. No other marker or field input.\n",
        "    # Only the oriented intra-plus pair from Z^2+8 Z+34 is enabled.\n"
    ],
    [
        "    ell = quo(D,T-const(a))\n    assert ell.degree() == 4 and ell.is_monic()\n",
        "    b = -8-a\n    assert b != a and b*b+8*b+34 == K(0) and b == a**P\n    rho,y = 1-a,1-b\n    assert rho != K(0) and y != K(0) and rho != y\n    assert rho*y == K(43) and y*y == 10*a\n    s = y/rho\n    bracket = 6*y*y-15*rho*y+10*rho*rho\n    w = s**3*(6*s*s-15*s+10)\n    assert s == 21*a and s*s == 20*s-1\n    assert w == y**3*bracket/rho**5 == 43+31*a and w != K(0)\n    ell_a,ell_b = quo(D,T-const(a)),quo(D,T-const(b))\n    assert ell_a.degree() == ell_b.degree() == 4\n    assert ell_a.is_monic() and ell_b.is_monic()\n    g = quo(D,(T-const(a))*(T-const(b)))\n    assert g.degree() == 3 and g.is_monic()\n    ell = const(w)*ell_a-ell_b\n    assert not ell.is_zero() and ell.degree() <= 4\n\n    def at_marker(poly,t):\n        q = K(0)\n        for c in reversed(poly.coeffs()):\n            q = q*t+c\n        return q\n\n    pa,pb = at_marker(ell,a),at_marker(ell,b)\n    ga,gb = at_marker(g,a),at_marker(g,b)\n    assert all(z != K(0) for z in (pa,pb,ga,gb))\n    assert ga*y**3*bracket*pb == rho**5*gb*pa\n"
    ],
    [
        "    assert (aa,b1,b2,b3,b4) == (2*a+13,a+10,13*a+11,a+21,K(1))\n",
        "    assert (aa,b1,b2,b3,b4) == (42*a+5,12*a+32,39*a+24,24*a+24,31*a+42)\n"
    ],
    [
        "say(\"plus orbit five reads\"",
        "say(\"intra-plus oriented rank-two five reads\""
    ],
    [
        "EMPTY plus marker orbit by canonical scale envelope",
        "EMPTY intra-plus ordered orbit by canonical scale envelope"
    ],
    [
        "EMPTY plus marker orbit by exact scale and same-pair tests",
        "EMPTY intra-plus ordered orbit by exact scale and same-pair tests"
    ]
]

def checked(path,digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest,path
    return data

if __name__ == "__main__":
    assert __debug__ and len(sys.argv) <= 2
    base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    d = base/PARENT
    checked(d/"SHA256SUMS",MANIFEST)
    proof = base/PROOF
    for row in checked(proof/"SHA256SUMS",PROOF_SHA).decode().splitlines():
        h,name = row.split("  ",1)
        checked(proof/name,h)
    script = d/"replay.py"
    src = checked(script,SOURCE).decode("ascii")
    for old,new in EDITS:
        assert src.count(old) == 1
        src = src.replace(old,new,1)
    assert src.count("b = -8-a") == 1
    assert "EMPTY plus marker orbit" not in src
    # Keep the same field-space, small projection, same-pair and lifetime guards.
    exec(compile(src,str(script)+":rank-two-intra-plus-only","exec"),
         {"__file__":str(script),"__name__":"__main__"})
