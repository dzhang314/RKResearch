"""Held three-ID unit nonzero coincidence engine, one representative per run."""
from hashlib import sha256
from pathlib import Path
import sys

PARENT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-plus-orbit-scale-envelope-selector"
SOURCE = "95a6b9c1377f7a2110a63ffc46ee22736b5ea14ff850dd2855590f93eef510b0"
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
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-coalescent-nonzero-double-confluence",
        "5f93173c9a9c3cdc03bdeeaf7e58bd1c46e80c439293e0a16499b2c6e0f96a8b"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-canonical-scale-envelope-and-rank-zero-from-receipts",
        "972d55e1d11b11959c32a2b692dabacb139350f4b341b8f4400d12c4945a0049"
    ]
]
POINTS = {
    "c19": {
        "c": [
            19,
            0
        ],
        "reads": [
            [
                5,
                0
            ],
            [
                26,
                0
            ],
            [
                32,
                0
            ],
            [
                1,
                0
            ],
            [
                0,
                0
            ]
        ]
    },
    "c29": {
        "c": [
            29,
            0
        ],
        "reads": [
            [
                30,
                0
            ],
            [
                46,
                0
            ],
            [
                12,
                0
            ],
            [
                1,
                0
            ],
            [
                0,
                0
            ]
        ]
    },
    "critical-quadratic": {
        "c": [
            4,
            42
        ],
        "reads": [
            [
                45,
                5
            ],
            [
                28,
                37
            ],
            [
                15,
                10
            ],
            [
                1,
                0
            ],
            [
                0,
                0
            ]
        ]
    }
}
EDITS = [
    ["    b1,b2,b3,b4 = tuple(ell[j] for j in range(1,5))\n","    b1,b2,b3,b4 = tuple(ell[j] if j <= ell.degree() else K(0) for j in range(1,5))\n"],
    [
        "    # Only the orbit Z^2+8 Z+34 is enabled. No other marker or field input.\n",
        "    # This fixed extension only hosts one selected nonzero critical residue.\n"
    ],
    [
        "    ell = quo(D,T-const(a))\n    assert ell.degree() == 4 and ell.is_monic()\n",
        "    # Fixed original derivative factors, not a new parameter search.\n    Dprime = D.derivative()\n    assert Dprime.degree() == 4 and Dprime.monic() == (\n        (T-const(19))*(T-const(29))*(T*T-T+const(39)))\n    c_quad = K([4,42])\n    assert c_quad*c_quad-c_quad+39 == K(0)\n    assert c_quad**P == 1-c_quad and c_quad != c_quad**P\n    c = K(list(_CRIT[\"c\"]))\n    assert c != K(0) and c in (K(19),K(29),c_quad)\n    z0 = 1-c\n\n    def at(p,x):\n        val = K(0)\n        for b in reversed(p.coeffs()):\n            val = val*x+b\n        return val\n\n    Dz = at(D,z0)\n    assert Dz != K(0) and Dz == -at(D,c)\n    assert at(Dprime,c) == at(Dprime,z0) == K(0)\n    kernel = (T-const(z0))**2\n    ell = quo(D-const(Dz),kernel)\n    assert ell.is_monic() and ell.degree() == 3\n    assert kernel*ell == D-const(Dz) and (kernel*ell)%D == const(-Dz)\n    bb2 = 21+2*z0\n    bb1 = 45+2*z0*bb2-z0*z0\n    a0 = 29+2*z0*bb1-z0*z0*bb2\n    independent = (a0,bb1,bb2,K(1),K(0))\n"
    ],
    [
        "    assert (aa,b1,b2,b3,b4) == (2*a+13,a+10,13*a+11,a+21,K(1))\n",
        "    assert (aa,b1,b2,b3,b4) == independent == tuple(K(list(x)) for x in _CRIT[\"reads\"])\n"
    ],
    [
        "say(\"plus orbit five reads\"",
        "say(\"nonzero coincidence\",_ID,\"five reads\""
    ],
    [
        "EMPTY plus marker orbit by canonical scale envelope",
        "EMPTY fixed critical coincidence line by canonical scale envelope"
    ],
    [
        "EMPTY plus marker orbit by exact scale and same-pair tests",
        "EMPTY fixed critical coincidence line by exact scale and same-pair tests"
    ],
    [
        "chosen marker geometric scales/vertical/pairs before and after same-pair subtraction",
        "critical line scales/vertical/pairs before and after same-pair subtraction"
    ]
]

def checked(path,digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest,path
    return data

if __name__ == "__main__":
    assert __debug__
    if len(sys.argv) not in (2,3) or sys.argv[1] not in POINTS:
        raise SystemExit("choose exactly one critical representative: "+", ".join(POINTS))
    ident = sys.argv[1]
    override = sys.argv[2] if len(sys.argv) == 3 else None
    base = Path(override) if override is not None else Path(__file__).resolve().parent.parent
    for slug,digest in PINS:
        d = base/slug
        for row in checked(d/"SHA256SUMS",digest).decode().splitlines():
            sha,n = row.split("  ",1)
            checked(d/n,sha)
    script = base/PARENT/"replay.py"
    src = checked(script,SOURCE).decode("ascii")
    for old,new in EDITS:
        assert src.count(old) == 1
        src = src.replace(old,new,1)
    assert src.count("ell = quo(D-const(Dz),kernel)") == 1
    assert "EMPTY plus marker orbit" not in src
    sys.argv = [str(script)]+([str(base)] if override is not None else [])
    exec(compile(src,str(script)+":"+ident,"exec"),
         {"__file__":str(script),"__name__":"__main__","_ID":ident,"_CRIT":POINTS[ident]})
