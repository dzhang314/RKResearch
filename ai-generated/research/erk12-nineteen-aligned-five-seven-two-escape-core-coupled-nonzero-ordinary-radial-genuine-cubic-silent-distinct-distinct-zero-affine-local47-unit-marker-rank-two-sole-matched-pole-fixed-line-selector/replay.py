"""Held fixed rational inverse-line selector for the sole matched pole."""
from hashlib import sha256
from pathlib import Path
import sys

PARENT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-plus-orbit-scale-envelope-selector"
MANIFEST = "0e8aefafd3bdb3bf3bd2aaed0a9217b3da8c87391a57d2add03c2b42fdd0dbee"
REPLAY = "95a6b9c1377f7a2110a63ffc46ee22736b5ea14ff850dd2855590f93eef510b0"
PROOF = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-two-sole-matched-pole-fixed-line"
PROOF_SHA = "8432fc5edbb8e37950c66ac337e084f1830511297c6dd073a3b298b2abe8cde9"
EDITS = [
    [
        "    # Only the orbit Z^2+8 Z+34 is enabled. No other marker or field input.\n",
        "    # K is just the same coefficient extension, not a selected physical marker.\n"
    ],
    [
        "    ell = quo(D,T-const(a))\n    assert ell.degree() == 4 and ell.is_monic()\n",
        "    D1 = K(0)\n    for co in D.coeffs():\n        D1 = D1+co\n    assert D1 == K(26) and D1 != K(0)\n    kernel = T-o\n    ell = quo(D-const(D1),kernel)\n    assert ell.degree() == 4 and ell.is_monic()\n    assert kernel*ell == D-const(D1)\n    assert (kernel*ell)%D == const(-D1)\n"
    ],
    [
        "    assert (aa,b1,b2,b3,b4) == (2*a+13,a+10,13*a+11,a+21,K(1))\n",
        "    assert (aa,b1,b2,b3,b4) == tuple(K(v) for v in (2,2,20,22,1))\n"
    ],
    [
        "say(\"plus orbit five reads\"",
        "say(\"unit sole matched pole five reads\""
    ],
    [
        "EMPTY plus marker orbit by canonical scale envelope",
        "EMPTY sole matched pole line by canonical scale envelope"
    ],
    [
        "EMPTY plus marker orbit by exact scale and same-pair tests",
        "EMPTY sole matched pole line by exact scale and same-pair tests"
    ],
    [
        "chosen marker geometric scales/vertical/pairs before and after same-pair subtraction",
        "fixed unit line scales/vertical/pairs before and after same-pair subtraction"
    ]
]

def checked(path,digest):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == digest,path
    return raw

if __name__ == "__main__":
    assert __debug__ and len(sys.argv) <= 2
    base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    parent,proof = base/PARENT,base/PROOF
    checked(parent/"SHA256SUMS",MANIFEST)
    for row in checked(proof/"SHA256SUMS",PROOF_SHA).decode().splitlines():
        sha,path = row.split("  ",1)
        checked(proof/path,sha)
    script = parent/"replay.py"
    src = checked(script,REPLAY).decode("ascii")
    for old,new in EDITS:
        assert src.count(old) == 1
        src = src.replace(old,new,1)
    assert src.count("kernel = T-o") == 1
    assert "EMPTY plus marker orbit" not in src
    exec(compile(src,str(script)+":unit-sole-matched-pole-only","exec"),
         {"__file__":str(script),"__name__":"__main__"})
