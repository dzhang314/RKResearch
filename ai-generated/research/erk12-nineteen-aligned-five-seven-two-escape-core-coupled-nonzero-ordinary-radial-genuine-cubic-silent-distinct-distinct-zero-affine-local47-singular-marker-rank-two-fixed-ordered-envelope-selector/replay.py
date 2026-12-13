"""Held eight-ID wrapper; exactly one reviewed oriented representative per run."""
from hashlib import sha256
from pathlib import Path
import sys

PARENT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-plus-orbit-scale-envelope-selector"
MANIFEST = "0e8aefafd3bdb3bf3bd2aaed0a9217b3da8c87391a57d2add03c2b42fdd0dbee"
REPLAY = "95a6b9c1377f7a2110a63ffc46ee22736b5ea14ff850dd2855590f93eef510b0"
ORBIT_PROOF = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-two-oriented-line-orbits"
PROOF_SHA = "ed6c1e4c49460deb6ac9e0485f87af2203ef66ca44ec69c7729c0270980d7df9"
MARKER = {
    "mid": [
        24,
        0
    ],
    "a": [
        0,
        1
    ],
    "ac": [
        39,
        46
    ],
    "b": [
        1,
        46
    ],
    "bc": [
        9,
        1
    ]
}
SIGMA = {
    "mid": "mid",
    "a": "ac",
    "ac": "a",
    "b": "bc",
    "bc": "b"
}
PAID_PAIR_ORBITS = [
    [
        "a",
        "ac"
    ],
    [
        "b",
        "bc"
    ]
]
SELECTABLE = {
    "mid-plus": [
        "mid",
        "a"
    ],
    "plus-mid": [
        "a",
        "mid"
    ],
    "mid-minus": [
        "mid",
        "b"
    ],
    "minus-mid": [
        "b",
        "mid"
    ],
    "plus-minus": [
        "a",
        "b"
    ],
    "plus-minus-conjugate": [
        "a",
        "bc"
    ],
    "minus-plus": [
        "b",
        "a"
    ],
    "minus-conjugate-plus": [
        "bc",
        "a"
    ]
}
EDITS = [
    [
        "    # Only the orbit Z^2+8 Z+34 is enabled. No other marker or field input.\n",
        "    # Common fixed splitting field; the wrapper selects one enumerated ordered pair.\n"
    ],
    [
        "    ell = quo(D,T-const(a))\n    assert ell.degree() == 4 and ell.is_monic()\n",
        "    markers = {name:K(list(v)) for name,v in _MARKER.items()}\n    assert all(markers[i] != markers[j] for i,j in combinations(markers,2))\n    assert all(z0**P == markers[_SIGMA[id0]] for id0,z0 in markers.items())\n\n    def at_marker(p,t):\n        v0 = K(0)\n        for c in reversed(p.coeffs()):\n            v0 = v0*t+c\n        return v0\n\n    assert all(at_marker(D,x) == K(0) for x in markers.values())\n    alpha,beta = (markers[k] for k in _PAIR)\n    rho,y = 1-alpha,1-beta\n    assert rho != K(0) and y != K(0) and rho != y\n    s = y/rho\n    bracket = 6*y*y-15*rho*y+10*rho*rho\n    w = s**3*(6*s*s-15*s+10)\n    assert w == y**3*bracket/rho**5 and w != K(0)\n    si = rho/y\n    assert w*(si**3*(6*si*si-15*si+10)) != K(1)\n    qa,qb = quo(D,T-const(alpha)),quo(D,T-const(beta))\n    assert qa.degree() == qb.degree() == 4 and qa.is_monic() and qb.is_monic()\n    ell = const(w)*qa-qb\n    assert ell.degree() <= 4 and not ell.is_zero()\n    g = quo(D,(T-const(alpha))*(T-const(beta)))\n    assert g.degree() == 3 and g.is_monic()\n    vals = {k:at_marker(ell,x) for k,x in markers.items()}\n    assert {k for k,v in vals.items() if v != K(0)} == set(_PAIR)\n    pa,pb = (vals[k] for k in _PAIR)\n    ga,gb = at_marker(g,alpha),at_marker(g,beta)\n    assert ga != K(0) and gb != K(0)\n    assert ga*y**3*bracket*pb == rho**5*gb*pa\n\n    def from_root(a0):\n        w3 = a0+D[4]\n        w2 = a0*w3+D[3]\n        w1 = a0*w2+D[2]\n        return a0*w1,w1,w2,w3,K(1)\n\n    theory = tuple(w*x-y0 for x,y0 in zip(from_root(alpha),from_root(beta),strict=True))\n"
    ],
    [
        "    assert (aa,b1,b2,b3,b4) == (2*a+13,a+10,13*a+11,a+21,K(1))\n",
        "    assert (aa,b1,b2,b3,b4) == theory\n"
    ],
    [
        "say(\"plus orbit five reads\"",
        "say(\"selected ordered representative\",_REP_NAME,_PAIR,\"five reads\""
    ],
    [
        "EMPTY plus marker orbit by canonical scale envelope",
        "EMPTY selected ordered orbit by canonical scale envelope"
    ],
    [
        "EMPTY plus marker orbit by exact scale and same-pair tests",
        "EMPTY selected ordered orbit by exact scale and same-pair tests"
    ],
    [
        "chosen marker geometric scales/vertical/pairs before and after same-pair subtraction",
        "chosen ordered line scales/vertical/pairs before and after same-pair subtraction"
    ]
]

def checked(path,digest):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == digest,path
    return raw

def verify_enumeration():
    assert len(MARKER) == len(SIGMA) == 5
    assert set(MARKER) == set(SIGMA) == set(SIGMA.values())
    assert len(SELECTABLE) == 8 and len(PAID_PAIR_ORBITS) == 2
    assert all(SIGMA[SIGMA[x]] == x for x in SIGMA)
    seen = set()
    for a,b in PAID_PAIR_ORBITS+list(SELECTABLE.values()):
        assert a != b and a in MARKER and b in MARKER
        pair = {(a,b),(SIGMA[a],SIGMA[b])}
        assert len(pair) == 2 and not pair.intersection(seen)
        seen.update(pair)
    assert seen == {(a,b) for a in MARKER for b in MARKER if a != b}

if __name__ == "__main__":
    assert __debug__
    if len(sys.argv) not in (2,3) or sys.argv[1] not in SELECTABLE:
        raise SystemExit("choose one enumerated representative: "+", ".join(SELECTABLE))
    verify_enumeration()
    name = sys.argv[1]
    override = sys.argv[2] if len(sys.argv) == 3 else None
    base = Path(override) if override is not None else Path(__file__).resolve().parent.parent
    parent,proof = base/PARENT,base/ORBIT_PROOF
    checked(parent/"SHA256SUMS",MANIFEST)
    for row in checked(proof/"SHA256SUMS",PROOF_SHA).decode().splitlines():
        sha,path = row.split("  ",1)
        checked(proof/path,sha)
    script = parent/"replay.py"
    src = checked(script,REPLAY).decode("ascii")
    for old,new in EDITS:
        assert src.count(old) == 1
        src = src.replace(old,new,1)
    assert src.count("alpha,beta = (markers[k] for k in _PAIR)") == 1
    assert "EMPTY plus marker orbit" not in src
    sys.argv = [str(script)]+([str(base)] if override is not None else [])
    exec(compile(src,str(script)+":"+name,"exec"),
         {"__file__":str(script),"__name__":"__main__","_MARKER":MARKER,
          "_PAIR":tuple(SELECTABLE[name]),"_SIGMA":SIGMA,"_REP_NAME":name})
