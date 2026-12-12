#!/usr/bin/env python3
"""Ground-field multiplicity and degree census only; do not split degree blocks."""

import json
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import nmod_poly

P = 19
DEGREE = 6360
BATCH = 16
SFD_LIMIT = 6711
DISCOVERY_LIMIT = 3180
CERTIFICATE_LIMIT = 6360
SOURCE = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division"
SOURCE_MANIFEST = "df0e84da9c6a6e03b70341f1a458eb0796fc92d81b97ef5201a1cbb7bfcd4485"
SOURCE_STDOUT = "6fa4f99abf84b3d2e4361b283dbb3f90f01560215abb8dfba24e65e97b67667a"
QUOTIENT = "823ab35700a7576bcf06a1a592d205d6461345856f8017750a0bd45d87059628"
MONIC_QUOTIENT = "77e706520a93a229a267d4202301bf811c579db7e86633954220388251fc9e9d"
CATEGORIES = ("good", "zero-clock-only", "coalescent-only", "zero-and-coalescent")
ONE = nmod_poly([1], P)
X = nmod_poly([0, 1], P)


def sha(x):
    return sha256(x).hexdigest()


def jtext(x):
    return json.dumps(x, ensure_ascii=True, separators=(",", ":"))


def source():
    here = Path(__file__).resolve().parent
    pins = (here / "PINNED.tsv").read_text().splitlines()
    assert pins == ["packet\tmanifest_sha256", SOURCE + "\t" + SOURCE_MANIFEST]
    roots = tuple(Path(x).resolve() for x in
                  environ.get("RK_M5_INPUT_ROOTS", str(here.parent)).split(pathsep))
    actual = next(root / SOURCE for root in roots
                  if (root / SOURCE / "SHA256SUMS").is_file()
                  and sha((root / SOURCE / "SHA256SUMS").read_bytes()) == SOURCE_MANIFEST)
    stream = (actual / "expected.txt").read_bytes()
    assert sha(stream) == SOURCE_STDOUT and (actual / "expected.stderr").read_bytes() == b""
    lines = stream.decode("ascii").splitlines()

    def line(prefix):
        s, = [line[len(prefix):] for line in lines if line.startswith(prefix)]
        return json.loads(s)

    n = line("coefficients ")
    c0, disc = line("C0 coefficients "), line("monic-hull discriminant coefficients ")
    assert c0 == [5, 17] and disc == [7,10,5,4,17,3,0,0,17,3,2,4,6]
    assert line("exact quotient ") == {
        "degree": DEGREE, "leader": 18, "constant": 10,
        "sha256": QUOTIENT, "monic_sha256": MONIC_QUOTIENT,
    }
    assert len(n) == DEGREE+1 and n[-1] == 18 and n[0] == 10
    assert all(type(a) is int and 0 <= a < P for a in n)
    assert sha(jtext(n).encode("ascii")) == QUOTIENT
    m = [a*pow(n[-1], -1, P)%P for a in n]
    assert m[-1] == 1 and sha(jtext(m).encode("ascii")) == MONIC_QUOTIENT
    return nmod_poly(m, P), nmod_poly(c0, P), nmod_poly(disc, P)


def exact_div(f, g):
    a,b = divmod(f,g)
    assert not b
    return a


def pth_root(f):
    assert f.degree() >= P and f.degree()%P == 0
    assert all(int(f[i]) == 0 for i in range(f.degree()+1) if i%P)
    r = nmod_poly([int(f[j]) for j in range(0, f.degree()+1, P)], P)
    assert r**P == f and r.degree()*P == f.degree()
    return r


def manual_layers(f, counts):
    ans = {}

    def rec(z, scale):
        assert z.degree() >= 1 and z.leading_coefficient() == 1
        assert scale in (1, P, P**2)
        c = z.gcd(z.derivative())
        w = exact_div(z,c)
        i = 1
        while w != ONE:
            counts["sfd_iterations"] += 1
            assert counts["sfd_iterations"] <= SFD_LIMIT and i <= z.degree()
            y = w.gcd(c)
            part = exact_div(w,y)
            if part != ONE:
                assert i%P != 0 and i*scale not in ans and part.leading_coefficient() == 1
                ans[i*scale] = part
            w = y
            c = exact_div(c,y)
            i += 1
        if c != ONE:
            rec(pth_root(c), scale*P)

    rec(f,1)
    return ans


def verify_layers(f, ours):
    unit, native = f.factor_squarefree()
    assert unit == 1 and len(native) == len(ours)
    assert all(g.leading_coefficient() == 1 for g,i in native)
    assert {i:g for g,i in native} == ours
    u = ONE
    used = ONE
    for i,h in sorted(ours.items()):
        assert i >= 1 and h.degree() >= 1
        assert h.gcd(h.derivative()) == ONE and used.gcd(h) == ONE
        used *= h
        u *= h**i
    assert u == f


def classify(layer, c0, disc):
    at_zero = layer.gcd(c0)
    collisions = layer.gcd(disc)
    both = at_zero.gcd(collisions)
    zero_only = exact_div(at_zero,both)
    collision_only = exact_div(collisions,both)
    bad = both * zero_only * collision_only
    good = exact_div(layer,bad)
    pieces = (good, zero_only, collision_only, both)
    assert good.gcd(c0*disc) == ONE
    assert zero_only.gcd(disc) == ONE and collision_only.gcd(c0) == ONE
    assert not (c0%at_zero) and not (disc%collisions)
    u = ONE
    for h in pieces:
        assert u.gcd(h) == ONE
        u *= h
    assert u == layer
    return pieces


def distinct_degree_blocks(f, counts):
    """Batched x^(19^d)-x gcd and exact ascending refinement."""
    r = f
    h = X % r
    d = 1
    blocks = {}
    while 2*d <= r.degree():
        last = min(d+BATCH-1, r.degree()//2)
        models = []
        product = ONE
        for j in range(d,last+1):
            counts["discovery_steps"] += 1
            assert counts["discovery_steps"] <= DISCOVERY_LIMIT
            h = pow(h,P,r)
            delta = (h-X)%r
            product = (product*delta)%r
            models.append((j,delta))
        assert 1 <= len(models) <= BATCH
        pooled = r.gcd(product)
        todo = pooled
        for j,delta in models:
            if todo == ONE:
                break
            block = todo.gcd(delta)
            if block != ONE:
                assert block.degree()%j == 0 and j not in blocks
                blocks[j] = block
                todo = exact_div(todo,block)
        assert todo == ONE
        r = exact_div(r,pooled)
        d = last+1
        if r == ONE:
            break
        h %= r
    if r != ONE:
        assert d <= r.degree() < 2*d and r.degree() not in blocks
        blocks[r.degree()] = r
    check = ONE
    for j,block in sorted(blocks.items()):
        assert block.leading_coefficient() == 1 and block.degree() >= j
        assert block.degree()%j == 0
        check *= block
    assert check == f
    return blocks


def prime_divisors(n):
    l = 2
    ans = []
    while l*l <= n:
        if n%l == 0:
            ans.append(l)
            while n%l == 0:
                n //= l
        l += 1
    if n > 1:
        ans.append(n)
    return ans


def certify_block(block, d, counts):
    # Independent of discovery/refinement: check exact degree-name predicates
    # on this recovered block, with its own unchanged modulus.
    checks = {d//l for l in prime_divisors(d)}
    z0 = X%block
    z = z0
    for j in range(1,d+1):
        counts["certification_steps"] += 1
        assert counts["certification_steps"] <= CERTIFICATE_LIMIT
        z = pow(z,P,block)
        if j in checks:
            assert (z-z0).gcd(block) == ONE
    assert z == z0


def main():
    f,c0,disc = source()
    counts = {"sfd_iterations": 0, "discovery_steps": 0, "certification_steps": 0}
    sq = manual_layers(f,counts)
    verify_layers(f,sq)
    rows = []
    distinct = weighted = 0
    by_class = {}
    for m,g in sorted(sq.items()):
        for name,h in zip(CATEGORIES,classify(g,c0,disc)):
            if h == ONE:
                continue
            blocks = distinct_degree_blocks(h,counts)
            for d,block in sorted(blocks.items()):
                certify_block(block,d,counts)
                num = block.degree()//d
                rows.append((name,m,d,num))
                distinct += d*num
                weighted += m*d*num
                cls = ("simple-good" if m == 1 else "repeated-good") if name=="good" else "clock-bad"
                by_class[cls] = by_class.get(cls,0) + m*d*num
    assert distinct == sum(g.degree() for g in sq.values())
    assert weighted == f.degree() == DEGREE
    assert sum(by_class.values()) == DEGREE
    print("Monic input coefficient sha256 " + MONIC_QUOTIENT)
    print("Columns: clock class, multiplicity, irreducible degree, number of factors")
    for rec in sorted(rows):
        print("degree census " + jtext(rec))
    print("Multiplicity-weighted degrees " + jtext(
        {s:by_class.get(s,0) for s in ("simple-good","repeated-good","clock-bad")}))
    print("Degree coverage " + jtext({"distinct":distinct,"weighted":weighted,"rows":len(rows)}))
    print("Exact operation counts " + jtext(counts))
    print("All repeated and clock-bad factors retained in their degree blocks.")
    print("No equal-degree factorization, field extension, root search, role scan or K test.")


if __name__ == "__main__":
    assert argv[1:] == []
    main()
