"""Held fixed rational inverse line for two finite reflected zero residues."""
from hashlib import sha256
from pathlib import Path
import sys

PARENT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-plus-orbit-scale-envelope-selector"
REPLAY = "95a6b9c1377f7a2110a63ffc46ee22736b5ea14ff850dd2855590f93eef510b0"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-plus-orbit-scale-envelope-selector",
        "0e8aefafd3bdb3bf3bd2aaed0a9217b3da8c87391a57d2add03c2b42fdd0dbee"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-two-sole-matched-pole-fixed-line",
        "8432fc5edbb8e37950c66ac337e084f1830511297c6dd073a3b298b2abe8cde9"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-zero-and-pole-double-boundaries",
        "bc62308225d9399939c7c68e21d6bd9fd3f2cd3514ba8e5c4fd37b479b338fd0"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-zero-coalescence-simple-square-singleton",
        "087e3dc454c106706f5ed50da3d17c50bf1e65048a12d5e2ae0db3cfeec12f0c"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-coalescent-nonzero-double-confluence",
        "5f93173c9a9c3cdc03bdeeaf7e58bd1c46e80c439293e0a16499b2c6e0f96a8b"
    ]
]
EDITS = [
    [
        "    # Only the orbit Z^2+8 Z+34 is enabled. No other marker or field input.\n",
        "    # This fixed extension is only a coefficient field; no selected marker orbit.\n"
    ],
    [
        "    ell = quo(D,T-const(a))\n    assert ell.degree() == 4 and ell.is_monic()\n",
        "    D1,dD1 = K(0),K(0)\n    for j,c0 in enumerate(D.coeffs()):\n        D1 = D1+c0\n        dD1 = dD1+j*c0\n    assert D1 == K(26) and dD1 == K(3)\n    one_factor = T-o\n    linv = quo(D-const(D1),one_factor)\n    assert linv.degree() == 4 and linv.is_monic()\n    pp = quo(linv-const(dD1),one_factor)\n    ell = linv*linv%D\n    assert ell == const(dD1)*linv-const(D1)*pp\n    assert ell.degree() <= 4 and not ell.is_zero()\n    assert (one_factor*one_factor*ell)%D == const(D1*D1) == const(18)\n"
    ],
    [
        "    assert (aa,b1,b2,b3,b4) == (2*a+13,a+10,13*a+11,a+21,K(1))\n",
        "    assert (aa,b1,b2,b3,b4) == tuple(K(i) for i in (11,16,26,40,3))\n"
    ],
    [
        "say(\"plus orbit five reads\"",
        "say(\"unit both finite zero five reads\""
    ],
    [
        "EMPTY plus marker orbit by canonical scale envelope",
        "EMPTY both finite zero fixed line by canonical scale envelope"
    ],
    [
        "EMPTY plus marker orbit by exact scale and same-pair tests",
        "EMPTY both finite zero fixed line by exact scale and same-pair tests"
    ],
    [
        "chosen marker geometric scales/vertical/pairs before and after same-pair subtraction",
        "both finite zero line scales/vertical/pairs before and after same-pair subtraction"
    ]
]

def checked(path,digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest,path
    return data

if __name__ == "__main__":
    assert __debug__ and len(sys.argv) <= 2
    base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    for slug,digest in PINS:
        d = base/slug
        for row in checked(d/"SHA256SUMS",digest).decode().splitlines():
            sha,n = row.split("  ",1)
            checked(d/n,sha)
    script = base/PARENT/"replay.py"
    src = checked(script,REPLAY).decode("ascii")
    for old,new in EDITS:
        assert src.count(old) == 1
        src = src.replace(old,new,1)
    assert src.count("ell = linv*linv%D") == 1
    assert "EMPTY plus marker orbit" not in src
    exec(compile(src,str(script)+":unit-both-finite-zero-only","exec"),
         {"__file__":str(script),"__name__":"__main__"})
