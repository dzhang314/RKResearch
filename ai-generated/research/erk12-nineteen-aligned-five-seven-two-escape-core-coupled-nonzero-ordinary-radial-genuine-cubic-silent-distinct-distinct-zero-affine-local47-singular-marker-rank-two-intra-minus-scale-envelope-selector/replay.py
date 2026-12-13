"""Held rank-two selector with one enumerated representative."""
from hashlib import sha256
from pathlib import Path
import sys

PARENT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-plus-orbit-scale-envelope-selector"
MANIFEST = "0e8aefafd3bdb3bf3bd2aaed0a9217b3da8c87391a57d2add03c2b42fdd0dbee"
SOURCE = "95a6b9c1377f7a2110a63ffc46ee22736b5ea14ff850dd2855590f93eef510b0"
PROOF = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-two-oriented-line-orbits"
PROOF_SHA = "ed6c1e4c49460deb6ac9e0485f87af2203ef66ca44ec69c7729c0270980d7df9"
REP = {
    "name": "intra-minus",
    "alpha": [
        1,
        46
    ],
    "beta": [
        9,
        1
    ],
    "rho_y": [
        34,
        0
    ],
    "y2": [
        30,
        8
    ],
    "s": [
        23,
        3
    ],
    "w": [
        29,
        42
    ],
    "trace_s": 22,
    "reads": [
        [
            35,
            17
        ],
        [
            19,
            40
        ],
        [
            12,
            15
        ],
        [
            15,
            8
        ],
        [
            28,
            42
        ]
    ]
}
EDITS = [
    [
        "    # Only the orbit Z^2+8 Z+34 is enabled. No other marker or field input.\n",
        "    # The same fixed K is used, but only the enumerated intra-minus pair is enabled.\n"
    ],
    [
        "    ell = quo(D,T-const(a))\n    assert ell.degree() == 4 and ell.is_monic()\n",
        "    # The single selected spec lives in the existing fixed K = F_47[a].\n    alpha,beta = (K(list(_REP[k])) for k in (\"alpha\",\"beta\"))\n    assert alpha != beta and beta == alpha**P\n    assert alpha**2-10*alpha+43 == K(0) and beta**2-10*beta+43 == K(0)\n    rho,y = 1-alpha,1-beta\n    assert rho != K(0) and y != K(0) and rho != y\n    assert rho*y == K(list(_REP[\"rho_y\"])) and y*y == K(list(_REP[\"y2\"]))\n    s = y/rho\n    bracket = 6*y*y-15*rho*y+10*rho*rho\n    w = s**3*(6*s*s-15*s+10)\n    assert s == K(list(_REP[\"s\"])) and s*s == _REP[\"trace_s\"]*s-1\n    assert w == y**3*bracket/rho**5 == K(list(_REP[\"w\"])) and w != K(0)\n    ua,ub = quo(D,T-const(alpha)),quo(D,T-const(beta))\n    assert ua.is_monic() and ub.is_monic() and ua.degree() == ub.degree() == 4\n    g = quo(D,(T-const(alpha))*(T-const(beta)))\n    assert g.is_monic() and g.degree() == 3\n    ell = const(w)*ua-ub\n    assert not ell.is_zero() and ell.degree() <= 4\n\n    def at_marker(poly,x):\n        y = K(0)\n        for c in reversed(poly.coeffs()):\n            y = y*x+c\n        return y\n\n    pa,pb = at_marker(ell,alpha),at_marker(ell,beta)\n    ga,gb = at_marker(g,alpha),at_marker(g,beta)\n    assert all(z0 != K(0) for z0 in (pa,pb,ga,gb))\n    assert ga*y**3*bracket*pb == rho**5*gb*pa\n"
    ],
    [
        "    assert (aa,b1,b2,b3,b4) == (2*a+13,a+10,13*a+11,a+21,K(1))\n",
        "    assert (aa,b1,b2,b3,b4) == tuple(K(list(c)) for c in _REP[\"reads\"])\n"
    ],
    [
        "say(\"plus orbit five reads\"",
        "say(\"intra-minus oriented rank-two five reads\""
    ],
    [
        "EMPTY plus marker orbit by canonical scale envelope",
        "EMPTY intra-minus ordered orbit by canonical scale envelope"
    ],
    [
        "EMPTY plus marker orbit by exact scale and same-pair tests",
        "EMPTY intra-minus ordered orbit by exact scale and same-pair tests"
    ]
]

def checked(path,digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest,path
    return data

if __name__ == "__main__":
    assert __debug__ and len(sys.argv) <= 2
    assert REP["name"] == "intra-minus"
    assert set(REP) == {"name","alpha","beta","rho_y","y2","s","w","trace_s","reads"}
    assert len(REP["reads"]) == 5 and REP["trace_s"] == 22
    for coeffs in [REP[k] for k in ("alpha","beta","rho_y","y2","s","w")]+REP["reads"]:
        assert len(coeffs) == 2 and all(type(x) is int and 0 <= x < 47 for x in coeffs)
    base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    d = base/PARENT
    checked(d/"SHA256SUMS",MANIFEST)
    p = base/PROOF
    for row in checked(p/"SHA256SUMS",PROOF_SHA).decode().splitlines():
        sh,name = row.split("  ",1)
        checked(p/name,sh)
    script = d/"replay.py"
    src = checked(script,SOURCE).decode("ascii")
    for old,new in EDITS:
        assert src.count(old) == 1
        src = src.replace(old,new,1)
    assert src.count('alpha,beta = (K(list(_REP[k])) for k in ("alpha","beta"))') == 1
    assert "EMPTY plus marker orbit" not in src
    exec(compile(src,str(script)+":rank-two-intra-minus-only","exec"),
         {"__file__":str(script),"__name__":"__main__","_REP":REP})
