"""Held two-field opposite sole pole selector, one factor per invocation."""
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
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-canonical-scale-envelope-and-rank-zero-from-receipts",
        "972d55e1d11b11959c32a2b692dabacb139350f4b341b8f4400d12c4945a0049"
    ]
]
FACTORS = {
    "pole-quadratic": {
        "field": [
            17,
            44,
            1
        ],
        "reads": [
            [
                39,
                46
            ],
            [
                21,
                37
            ],
            [
                3,
                27
            ],
            [
                22,
                46
            ],
            [
                1,
                0
            ]
        ]
    },
    "pole-cubic": {
        "field": [
            33,
            37,
            0,
            1
        ],
        "reads": [
            [
                28,
                1,
                30
            ],
            [
                35,
                41,
                24
            ],
            [
                20,
                24,
                1
            ],
            [
                22,
                46,
                0
            ],
            [
                1,
                0,
                0
            ]
        ]
    }
}
EDITS = [
    [
        "    # Only the orbit Z^2+8 Z+34 is enabled. No other marker or field input.\n    Hmark = fmpz_mod_poly_ctx(P)([34,8,1])\n    assert Hmark.is_monic() and Hmark.is_irreducible()\n",
        "    # Exactly one factor of D5(rho)-22rho^5; no arbitrary field input.\n    S0 = fmpz_mod_poly_ctx(P)\n    f2,f3 = S0([17,44,1]),S0([33,37,0,1])\n    ppole = S0([-1,20,-120,300,-330,110]).monic()\n    assert f2.is_irreducible() and f3.is_irreducible() and f2.gcd(f3).is_one()\n    assert f2*f3 == ppole and ppole.gcd(ppole.derivative()).is_one()\n    Hmark = S0(list(_POLE[\"field\"]))\n    assert Hmark in (f2,f3)\n    extdeg = Hmark.degree()\n    assert extdeg in (2,3) and Hmark.is_monic() and Hmark.is_irreducible()\n"
    ],
    [
        "    assert a*a+8*a+34 == K(0)\n",
        "    acheck = K(0)\n    for x in reversed(_POLE[\"field\"]):\n        acheck = acheck*a+x\n    assert acheck == K(0)\n"
    ],
    [
        "        assert len(y) <= 2\n        return y.ljust(2,b\"\\x00\")\n",
        "        assert len(y) <= extdeg\n        return y.ljust(extdeg,b\"\\x00\")\n"
    ],
    [
        "            assert len(y) <= 2*width\n            y = y.ljust(2*width,b\"\\x00\")\n",
        "            assert len(y) <= extdeg*width\n            y = y.ljust(extdeg*width,b\"\\x00\")\n"
    ],
    [
        "    ell = quo(D,T-const(a))\n    assert ell.degree() == 4 and ell.is_monic()\n",
        "    rho = a  # generator of the selected factor field\n    z0 = 1-rho\n    assert rho != K(0)\n\n    def eval_const(poly,x):\n        v0 = K(0)\n        for c in reversed(poly.coeffs()):\n            v0 = v0*x+c\n        return v0\n\n    dr, dz = eval_const(D,rho),eval_const(D,z0)\n    assert 132*dr == 22*rho**5 and dz == -dr and dz != K(0)\n    kernel = T-const(z0)\n    ell = quo(D-const(dz),kernel)\n    assert ell.is_monic() and ell.degree() == 4 and (kernel*ell)%D == const(-dz)\n    bb3 = 21+z0\n    bb2 = 45+z0*bb3\n    bb1 = 29+z0*bb2\n    independent = (z0*bb1,bb1,bb2,bb3,K(1))\n"
    ],
    [
        "    assert (aa,b1,b2,b3,b4) == (2*a+13,a+10,13*a+11,a+21,K(1))\n",
        "    assert (aa,b1,b2,b3,b4) == independent == tuple(K(list(x)) for x in _POLE[\"reads\"])\n"
    ],
    [
        "        # Rabin test over K=F_(47^2), including n=1 and a zero root of T.\n",
        "        # Rabin test over K=F_(47^extdeg), including n=1.\n"
    ],
    [
        "            powers.append(power(powers[-1],P*P,f))\n",
        "            powers.append(power(powers[-1],P**extdeg,f))\n"
    ],
    [
        "say(\"plus orbit five reads\"",
        "say(\"opposite sole pole\",_ID,\"field degree\",extdeg,\"five reads\""
    ],
    [
        "EMPTY plus marker orbit by canonical scale envelope",
        "EMPTY fixed opposite sole pole line by canonical scale envelope"
    ],
    [
        "EMPTY plus marker orbit by exact scale and same-pair tests",
        "EMPTY fixed opposite sole pole line by exact scale and same-pair tests"
    ],
    [
        "chosen marker geometric scales/vertical/pairs before and after same-pair subtraction",
        "opposite pole line scales/vertical/pairs before and after same-pair subtraction"
    ]
]

def checked(path,digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest,path
    return data

if __name__ == "__main__":
    assert __debug__
    if len(sys.argv) not in (2,3) or sys.argv[1] not in FACTORS:
        raise SystemExit("choose one fixed opposite-pole factor: "+", ".join(FACTORS))
    ident = sys.argv[1]
    override = sys.argv[2] if len(sys.argv) == 3 else None
    base = Path(override) if override is not None else Path(__file__).resolve().parent.parent
    for slug,digest in PINS:
        d = base/slug
        for row in checked(d/"SHA256SUMS",digest).decode().splitlines():
            sha,name = row.split("  ",1)
            checked(d/name,sha)
    script = base/PARENT/"replay.py"
    src = checked(script,REPLAY).decode("ascii")
    for old,new in EDITS:
        assert src.count(old) == 1
        src = src.replace(old,new,1)
    assert src.count("P**extdeg") == 1
    assert "K=F_(47^2)" not in src
    sys.argv = [str(script)]+([str(base)] if override is not None else [])
    exec(compile(src,str(script)+":"+ident,"exec"),
         {"__file__":str(script),"__name__":"__main__","_ID":ident,"_POLE":FACTORS[ident]})
