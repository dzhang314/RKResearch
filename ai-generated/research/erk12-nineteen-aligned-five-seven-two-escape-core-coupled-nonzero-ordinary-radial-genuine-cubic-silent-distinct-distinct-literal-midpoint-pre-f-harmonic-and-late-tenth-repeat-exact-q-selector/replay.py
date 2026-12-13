#!/usr/bin/env python3
"""One held exact Q[r] gate for the two old tenth-repeat types at t=1/2."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import zip_longest
from math import gcd as igcd, lcm
from pathlib import Path
import resource

if not __debug__:
    raise RuntimeError("checks must not be disabled")
resource.setrlimit(resource.RLIMIT_CPU, (4, 5))
resource.setrlimit(resource.RLIMIT_AS, (256 << 20, 256 << 20))

HELPER = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-literal-midpoint-pre-f-compatible-old-square-exact-q-gcd-selector"
HELPER_SHA = "7e116a57918f72554040fcd0d04e07421c6391b833d1c76fb68e860a554579f6"


def poly_kernel():
    path = Path(__file__).resolve().parent.parent / HELPER / "replay.py"
    with path.open("rb") as stream:
        data = stream.read(8193)
    assert len(data) <= 8192 and sha256(data).hexdigest() == HELPER_SHA
    code = data.decode("utf-8")
    begin, end = "\nclass P:\n", "\ndef common(a, b):"
    assert code.count(begin) == code.count(end) == 1
    block = code[code.index(begin)+1:code.index(end)]
    for a, b in (("len(a) <= 12", "len(a) <= 24"), ("<= 4096", "<= 16384")):
        assert block.count(a) == 1
        block = block.replace(a, b)
    env = dict(Q=Q, igcd=igcd, lcm=lcm, zip_longest=zip_longest)
    exec(compile(block, "pinned polynomial and qrem helper", "exec"), env)
    return env["P"], env["qrem"]


def d5(t):
    return 132*t**5-330*t**4+300*t**3-120*t*t+20*t-1


def old_columns(P):
    t = Q(1, 2)
    A, B = d5(2*t), d5(t)
    b1 = 3-40*t
    b2 = -2*(4752*t**5-5280*t**4+1800*t**3-240*t*t+1)
    b3 = -528*t**5
    w = 2+2*b1+4*b2+8*b3
    assert (A, B, b1, b2, b3, w) == (1, 0, -17, 31, Q(-33, 2), -40)

    r, bad = P((0, 1)), P()
    z, fr = 2-r, r*r*(2-r)
    h0 = 2+b1*r+b2*r*r+b3*r**3
    h = 2+b1*r+(b2+2*b3)*r*r
    k = 7*r-12
    jh, qh = -2*r*z, w*r*r
    eh = 2*h0-b2*fr-r*h
    gh = h+qh-jh/4
    Z = -(10+3*r+46*r*r)/2
    g = 4*(h-Z)-(3+4*b3)*fr
    ep = g+k*(2*Z-3*eh+jh*3/2+4*h)
    assert g == P((28, -62, 210, -63))
    assert ep == P((196, -532, 1651, -777)) and gh-2*Z == -z*k/2
    a = 2*z+w*r
    assert eh-2*h == -r*a/2
    qhX = (jh, -2*h+r*a/2, h)
    tgX = (jh*k, -2*g+r*k*a/2, g)

    def prod(a, b):
        assert len(a) == len(b) == 2
        return a[0]*b[0], a[0]*b[1]+a[1]*b[0], a[1]*b[1]

    def add(a, b):
        assert len(a) == len(b) == 3
        return tuple(x+y for x, y in zip(a, b))

    dz = -5*fr-4*h0, -3*fr+4*h0
    jz = -4*h*r, 4*h
    zh = gh-2*Z, Z
    chi = h*k-3*g/2
    l1 = 4*(k*Z-chi)
    lz = k*(4*gh+2*h-eh)-4*chi-2*l1, l1
    mz = -4*ep+10*k*qh, 4*ep-5*k*qh

    q0, q1, q2 = qhX
    actual_h = (2*fr,b1*fr,b2*fr-2*h0,b3*fr+h0)
    assert actual_h == (-r*q0,q0-r*q1,q1-r*q2,q2)
    assert tuple(h*x-y for x,y in zip((bad, *dz), prod(jz, zh))) == tuple(
        h*x for x in tgX
    )
    ig = add(tuple(15*fr*x for x in tgX), prod(dz, lz))
    cp0 = tuple(5*fr*(4*k*x+2*y) for x,y in zip((bad,*zh), tgX))
    cp = add(cp0, prod(dz, mz))
    E = add((bad,bad,20*h*k*fr), prod(jz, mz))
    assert all(x.degree <= 6 for x in (*ig, *cp, *E))
    assert all(x.degree <= 3 for x in lz)
    guards = (("r",r),("z",z),("h",h),("k",k),("g",g),("e_plus",ep))
    return qhX, tgX, ig, cp, lz, E, guards


def affine(B, A):
    b0, b1, b2 = B
    a0, a1, a2 = A
    assert b2
    u, v = b2*a0-a2*b0, b2*a1-a2*b1
    assert (b2*a0,b2*a1,b2*a2) == (u+a2*b0,v+a2*b1,a2*b2)
    return u, v


def gcdq(P, qrem, a, b):
    if not a and not b:
        return P()
    x, y = a, b
    for _ in range(24):
        if not y:
            d = x/x.a[-1]
            assert not qrem(a,d)[1] and not qrem(b,d)[1]
            return d
        _, r = qrem(x,y)
        x, y = y, P(r.primitive())
    raise AssertionError("bounded Euclidean descent did not finish")


def gate(P, qrem, B, u, v, guards, caps):
    b0, b1, b2 = B
    assert b2
    x,y = u
    a,b = v

    def norm(lin):
        c,d = lin
        return b2*c*c-b1*c*d+b0*d*d

    tests = (x*b-y*a, norm(u), norm(v))
    degrees = tuple(f.degree for f in tests)
    assert all(d <= cap for d,cap in zip(degrees,caps))
    digest = sha256(repr([f.primitive() for f in tests]).encode("ascii")).hexdigest()
    raw = P()
    for f in tests:
        raw = gcdq(P,qrem,raw,f)
    if not raw:
        return degrees, digest, [], [], [], "OPEN identically zero projection"
    rest, cuts = raw, []
    for label,f in guards:
        assert f
        while rest.degree > 0:
            d = gcdq(P,qrem,rest,f)
            if d.degree == 0:
                break
            new, rem = qrem(rest,d)
            assert not rem and new.a[-1] == 1 and new.degree < rest.degree
            rest = new
            cuts.append((label,d.primitive()))
            assert len(cuts) <= raw.degree

    assert all(not qrem(f,rest)[1] for f in tests)
    outcome = "EMPTY" if rest.degree == 0 else "OPEN positive necessary support"
    return degrees, digest, raw.primitive(), cuts, rest.primitive(), outcome


def main():
    P, qrem = poly_kernel()
    qh, tg, ig, cp, L, E, guards = old_columns(P)
    # Complete both scoped gates before emitting any certificate.
    harmonic = gate(P,qrem,qh,affine(qh,ig),affine(qh,cp),guards,(16,18,18))
    late = gate(P,qrem,tg,L,affine(tg,E),guards,(12,9,21))
    for label, result in (("harmonic Q",harmonic),("late T",late)):
        degrees, digest, raw, cuts, rest, outcome = result
        print(label, "degrees cross/norm/norm", degrees, "projection sha256", digest)
        print("raw gcd", raw, "paid cuts", cuts, "remaining", rest, outcome)


if __name__ == "__main__":
    main()
