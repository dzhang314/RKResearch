"""Held seven-ID finite distinct B4=0 engine, one actual factor representative."""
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
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-polynomial-inverse-projection",
        "4c35cb58a46b4552c31c7e0644dbc0f0689625ab63cfe8447f7312285962cb6d"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-canonical-scale-envelope-and-rank-zero-from-receipts",
        "972d55e1d11b11959c32a2b692dabacb139350f4b341b8f4400d12c4945a0049"
    ]
]
POINTS = {
    "s6-r31": {
        "s": 6,
        "rho": [
            31,
            0
        ]
    },
    "s6-r38": {
        "s": 6,
        "rho": [
            38,
            0
        ]
    },
    "s6-r43": {
        "s": 6,
        "rho": [
            43,
            0
        ]
    },
    "s6-r44": {
        "s": 6,
        "rho": [
            44,
            0
        ]
    },
    "s17-r9": {
        "s": 17,
        "rho": [
            9,
            0
        ]
    },
    "s17-r10": {
        "s": 17,
        "rho": [
            10,
            0
        ]
    },
    "s17-quadratic": {
        "s": 17,
        "rho": [
            21,
            28
        ]
    }
}
EDITS = [
    [
        "    # Only the orbit Z^2+8 Z+34 is enabled. No other marker or field input.\n",
        "    # This field hosts each of the seven fixed B4=0 representatives.\n"
    ],
    [
        "    ell = quo(D,T-const(a))\n    assert ell.degree() == 4 and ell.is_monic()\n",
        "    S0 = fmpz_mod_poly_ctx(P)\n    X0 = S0([0,1])\n    common = [3,29,45,21,1]  # nonconstant fixed monic D coefficients\n\n    def quartic(s):\n        total = 0\n        co = []\n        for j in range(5):\n            total = (total+s**j)%P\n            co.append(common[j]*total%P)\n        return S0(co)\n\n    raw6,raw17 = quartic(6),quartic(17)\n    assert raw6 == S0([3,15,8,34,4]) and raw17 == S0([3,5,44,16,5])\n    q17 = S0([21,41,1])\n    assert q17.is_irreducible()\n    f6 = (X0-31)*(X0-38)*(X0-43)*(X0-44)\n    f17 = (X0-9)*(X0-10)*q17\n    assert raw6 == 4*f6 and raw17 == 5*f17\n    assert f6.gcd(f6.derivative()).is_one() and f17.gcd(f17.derivative()).is_one()\n    rhoq = K([21,28])\n    assert rhoq*rhoq-6*rhoq+21 == K(0)\n    assert rhoq**P == 6-rhoq and rhoq != rhoq**P\n\n    rho,s0 = K(list(_BRANCH[\"rho\"])),K(_BRANCH[\"s\"])\n    y = s0*rho\n    assert rho != K(0) and y != K(0) and rho != y\n    assert s0 in (K(6),K(17)) and 6*s0*s0+3*s0+1 == K(0)\n    assert 6*s0**5-15*s0**4+10*s0**3 == K(1)\n    rpoly = raw6 if s0 == K(6) else raw17\n    val = K(0)\n    for c0 in reversed(rpoly.coeffs()):\n        val = val*rho+K(int(c0))\n    assert val == K(0)\n\n    def at(poly,t):\n        result = K(0)\n        for c0 in reversed(poly.coeffs()):\n            result = result*t+c0\n        return result\n\n    dr,dy = at(D,rho),at(D,y)\n    assert dr == dy and dr != K(0)\n    z1,z2 = 1-rho,1-y\n    assert z1 != z2 and at(D,z1) == at(D,z2) == -dr\n    q = (T-const(z1))*(T-const(z2))\n    assert q.degree() == 2 and q.is_monic() and q.gcd(D).is_one()\n    ell = quo(D-const(-dr),q)\n    assert ell.is_monic() and ell.degree() == 3 and (q*ell)%D == const(dr)\n    l1 = quo(D-const(-dr),T-const(z1))\n    l2 = quo(D-const(-dr),T-const(z2))\n    assert l1-l2 == const((s0-1)*rho)*ell\n    S0z,P0z = z1+z2,z1*z2\n    bb2 = 21+S0z\n    bb1 = 45+S0z*bb2-P0z\n    a0 = 29+S0z*bb1-P0z*bb2\n    independent = (a0,bb1,bb2,K(1),K(0))\n"
    ],
    [
        "    b1,b2,b3,b4 = tuple(ell[j] for j in range(1,5))\n",
        "    b1,b2,b3,b4 = tuple(ell[j] if j <= ell.degree() else K(0) for j in range(1,5))\n"
    ],
    [
        "    assert (aa,b1,b2,b3,b4) == (2*a+13,a+10,13*a+11,a+21,K(1))\n",
        "    assert (aa,b1,b2,b3,b4) == independent\n"
    ],
    [
        "say(\"plus orbit five reads\"",
        "say(\"finite distinct zero-B4\",_ID,\"five reads\""
    ],
    [
        "EMPTY plus marker orbit by canonical scale envelope",
        "EMPTY selected finite-distinct zero-B4 line by canonical scale envelope"
    ],
    [
        "EMPTY plus marker orbit by exact scale and same-pair tests",
        "EMPTY selected finite-distinct zero-B4 line by exact scale and same-pair tests"
    ],
    [
        "chosen marker geometric scales/vertical/pairs before and after same-pair subtraction",
        "selected zero-B4 line scales/vertical/pairs before and after same-pair subtraction"
    ]
]

def checked(path,digest):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == digest,path
    return raw

if __name__ == "__main__":
    assert __debug__
    if len(sys.argv) not in (2,3) or sys.argv[1] not in POINTS:
        raise SystemExit("choose one fixed zero-B4 representative: "+", ".join(POINTS))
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
    assert src.count("ell = quo(D-const(-dr),q)") == 1
    assert "EMPTY plus marker orbit" not in src
    sys.argv = [str(script)]+([str(base)] if override is not None else [])
    exec(compile(src,str(script)+":"+ident,"exec"),
         {"__file__":str(script),"__name__":"__main__","_ID":ident,"_BRANCH":POINTS[ident]})
