"""Held one-orbit reparameterization of the pinned exact line selector."""
from hashlib import sha256
from pathlib import Path
import sys

PARENT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-plus-orbit-scale-envelope-selector"
MANIFEST = "0e8aefafd3bdb3bf3bd2aaed0a9217b3da8c87391a57d2add03c2b42fdd0dbee"
SOURCE = "95a6b9c1377f7a2110a63ffc46ee22736b5ea14ff850dd2855590f93eef510b0"
EDITS = [
    [
        "    # Only the orbit Z^2+8 Z+34 is enabled. No other marker or field input.\n",
        "    # Only the orbit Z^2-10 Z+43 is enabled. No other marker or field input.\n"
    ],
    [
        "    Hmark = fmpz_mod_poly_ctx(P)([34,8,1])\n",
        "    Hmark = fmpz_mod_poly_ctx(P)([43,37,1])\n"
    ],
    [
        "    assert a*a+8*a+34 == K(0)\n",
        "    assert a*a-10*a+43 == K(0)\n"
    ],
    [
        "    assert (aa,b1,b2,b3,b4) == (2*a+13,a+10,13*a+11,a+21,K(1))\n",
        "    assert (aa,b1,b2,b3,b4) == (30*a+26,30*a+12,31*a+2,a+21,K(1))\n"
    ],
    [
        "say(\"plus orbit five reads\"",
        "say(\"minus orbit five reads\""
    ],
    [
        "EMPTY plus marker orbit by canonical scale envelope",
        "EMPTY minus marker orbit by canonical scale envelope"
    ],
    [
        "EMPTY plus marker orbit by exact scale and same-pair tests",
        "EMPTY minus marker orbit by exact scale and same-pair tests"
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
    script = d/"replay.py"
    src = checked(script,SOURCE).decode("ascii")
    for old,new in EDITS:
        assert src.count(old) == 1
        src = src.replace(old,new,1)
    assert "fmpz_mod_poly_ctx(P)([34,8,1])" not in src
    assert "fmpz_mod_poly_ctx(P)([43,37,1])" in src
    assert "EMPTY plus marker orbit" not in src
    # The full original guard, cap and successful-lifetime logic is unchanged.
    exec(compile(src,str(script)+":minus-only","exec"),
         {"__file__":str(script),"__name__":"__main__"})
