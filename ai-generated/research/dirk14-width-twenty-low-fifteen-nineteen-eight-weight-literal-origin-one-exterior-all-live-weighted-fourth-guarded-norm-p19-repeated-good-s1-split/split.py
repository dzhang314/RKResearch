#!/usr/bin/env python3
"""Ground-only singleton/multiple vanishing-role split on the good m=6 layer."""

import json
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import nmod_poly

P = 19
PREFIX = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-"
SCREEN, DIVIDED, BANK = (
    PREFIX + "crt-phase-b-screen-receipt",
    PREFIX + "discriminant70-division",
    PREFIX + "weighted-coordinate-reconstruction-receipt",
)
PINS = {
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-crt-phase-b-screen-receipt": "b7b8a23701a41df5f2b7fb20acbbdd184f542310ce55045830d2917225091e14",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-discriminant70-division": "cb62ed2663b8bd20ee1b921bac0e6fac339d4ff2f19ebf293156d3656c7b000a",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-weighted-coordinate-reconstruction-receipt": "7f5958a47b1e738ebd9bd252e3f403ca41137a2f9219e999b2831ce65541ea37",
}
DIVIDED_OUT = "5973be2514df584871ac50f40fd791e5c614be77eff3f17230c9b53ce83a750f"
DIVIDED_COEFF = "60b7dca6dae8e66b273d51c7ef19d1c3b04cc230189cdf72aad1d535477f6098"
OLD_MONIC = "77e706520a93a229a267d4202301bf811c579db7e86633954220388251fc9e9d"
OLD_COMPLEMENT = "96f618a087bf7da0a92b8cf24989e5556b76a205a48f090be4a405aff245bd49"
SIMPLE_GOOD = "38d4eb5c8f887ca234c4c5b63785666bb878a8f7e21f8176e19e34b98db72e7e"
S1_OUT = "c85933eabf007d854b15566991ca87baf156079e8311c270625096233d03e536"
S1_COEFF = "2385991de816c5cc7ee5dc49b4003ec28e4bff88b7edcde680405637dd26be51"
BANK_SHA = "06f8352b07688ee27507f257d64ddd3b0ba7fcf47aace3d2d362ca1231436c68"
ONE = nmod_poly([1], P)


def sha(b):
    return sha256(b).hexdigest()


def js(x):
    return json.dumps(x, ensure_ascii=True, separators=(",", ":"))


def hs(x):
    return sha(js(x).encode("ascii"))


def coeff(q):
    return [int(q[i]) for i in range(q.degree() + 1)]


def monic(q):
    assert q
    return q * pow(int(q[q.degree()]), -1, P)


def exact(a, b):
    q, r = divmod(a, b)
    assert not r and q * b == a, ("division remainder", coeff(r))
    return q


def lookup(lines, prefix):
    item, = [e[len(prefix):] for e in lines if e.startswith(prefix)]
    return json.loads(item)


def input_poly(values, degree, digest):
    assert type(values) is list and len(values) == degree + 1 and values[-1] != 0
    assert all(type(t) is int and 0 <= t < P for t in values) and hs(values) == digest
    return nmod_poly(values, P)


def load_inputs():
    here = Path(__file__).resolve().parent
    lines = (here / "PINNED.tsv").read_text().splitlines()
    assert lines[0] == "packet\tmanifest_sha256" and len(lines) == len(PINS) + 1
    assert dict(x.split("\t") for x in lines[1:]) == PINS
    roots = tuple(Path(s).resolve() for s in
                  environ.get("RK_M5_INPUT_ROOTS", str(here.parent)).split(pathsep))
    parents = {
        name: next(root / name for root in roots if (root / name / "SHA256SUMS").is_file()
                   and sha((root / name / "SHA256SUMS").read_bytes()) == digest)
        for name, digest in PINS.items()
    }
    for d in parents.values():
        assert (d / "expected.stderr").read_bytes() == b""

    out = (parents[DIVIDED] / "expected.txt").read_bytes()
    assert sha(out) == DIVIDED_OUT
    lines = out.decode("ascii").splitlines()
    q = lookup(lines, "exact remaining norm ")
    assert q == {"degree":5520, "leader":2, "constant":15, "coefficients_sha256":DIVIDED_COEFF,
                 "coalescent_gcd_degree":0, "unchanged_zero_clock_multiplicity":12}
    raw = input_poly(lookup(lines, "coefficients "), 5520, DIVIDED_COEFF)
    assert int(raw[5520]) == 2 and int(raw[0]) == 15

    s = json.loads((parents[SCREEN] / "SURVIVOR.json").read_bytes())
    assert s["coefficients"] == [1] and s["degree"] == 0
    assert s["eliminated_degree"] == 4788
    assert s["untouched_complement_degree"] == 1572 and s["full_retained_degree"] == 1572
    assert s["untouched_complement_sha256"] == OLD_COMPLEMENT == s["full_retained_sha256"]

    meta = json.loads((parents[BANK] / "BANK.json").read_bytes())
    assert meta["weights"] == ["S1", "Sr", "Su", "Ssum", "Sprod"]
    assert meta["degrees"] == [6360] * 5 and meta["coefficient_sha256"][0] == S1_COEFF
    assert meta["bank_sha256"] == BANK_SHA
    body = (parents[BANK] / "S1.stdout").read_bytes()
    assert sha(body) == S1_OUT
    s1 = lookup(body.decode("ascii").splitlines(), "polynomial ")
    assert s1["name"] == "S1" and s1["degree"] == 6360
    return monic(raw), input_poly(s1["coefficients"], 6360, S1_COEFF)


def report(name, h, multiplicity, *, print_poly=True):
    values = coeff(h)
    out = {"name":name, "degree":h.degree(), "multiplicity":multiplicity,
           "mass":h.degree() * multiplicity, "coefficients_sha256":hs(values)}
    if print_poly:
        out["coefficients"] = values
    print("factor "+js(out))


def main():
    assert len(argv) == 1
    n, s1 = load_inputs()
    # Raw C0 and monic-clock-hull discriminant, as parameter polynomials.
    # The bridge is to the OLD monic norm and the OLD monic untouched complement.
    c = monic(nmod_poly([5,17], P))
    d = monic(nmod_poly([7,10,5,4,17,3,0,0,17,3,2,4,6], P))
    assert c.degree() == 1 and d.degree() == 12
    assert c.gcd(d) == ONE and n.gcd(d) == ONE
    assert d.gcd(d.derivative()) == ONE
    c12, d70 = c**12, d**70
    assert n.gcd(c**13) == c12 and hs(coeff(n * d70)) == OLD_MONIC
    q = exact(n, c12)
    assert q.gcd(c) == ONE and q.degree() == 5508
    e = q.gcd(q.derivative())
    assert e.degree() == 600
    h = exact(e, e.gcd(e.derivative()))
    assert h.degree() == 120 and h.gcd(h.derivative()) == ONE and e == h**5
    h6 = h**6
    g = exact(q, h6)
    assert g.degree() == 4788 and hs(coeff(g)) == SIMPLE_GOOD
    assert g.gcd(g.derivative()) == ONE and g.gcd(h) == ONE
    assert n == c12 * g * h6
    retained = c12 * h6
    assert retained.degree() == 732
    assert hs(coeff(retained * d70)) == OLD_COMPLEMENT

    residue = s1 % h
    many = h.gcd(residue)
    one = exact(h, many)
    assert one.degree() + many.degree() == h.degree() and one.gcd(many) == ONE
    assert not (residue % many)
    if one != ONE:
        r = residue % one
        gg, a, b = r.xgcd(one)
        assert gg == ONE and a*r + b*one == ONE
    one6, many6 = one**6, many**6
    assert n == g * c12 * one6 * many6
    assert c12 * one6 * many6 == retained
    assert retained * g * d70 == n * d70
    report("previously screened simple-good", g, 1, print_poly=False)
    report("zero-clock kept separate", c, 12)
    report("repeated-good all", h, 6)
    report("repeated-good singleton role", one, 6)
    report("repeated-good multiple roles", many, 6)
    print("exact partition "+js({"retained_mass":732, "zero_clock_mass":12,
                                 "singleton_mass":6*one.degree(), "multiple_mass":6*many.degree(),
                                 "discarded_in_this_test":0, "unmodified_S1":S1_COEFF}))
    print("No role, field, diagonal guard, or projective fifth equation tested.")


if __name__ == "__main__":
    main()
