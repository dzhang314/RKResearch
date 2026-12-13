from hashlib import sha256
from pathlib import Path
import signal
import sys

def stop(sig, frame):
    raise SystemExit("fixed ten-second late-only support cap")

signal.signal(signal.SIGALRM, stop)
signal.setitimer(signal.ITIMER_REAL, 10)
from flint import fmpz_mod_poly_ctx

assert len(sys.argv) <= 2
base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
parent = base / "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-late-only-marker-zero-scaled-square-projection"
manifest = (parent / "SHA256SUMS").read_bytes()
assert sha256(manifest).hexdigest() == "448127802658b37ceebe67155977df37650471e8e549fb5642fe6f769ff4db8f"
for line in manifest.decode().splitlines():
    digest, file = line.split("  ", 1)
    assert sha256((parent / file).read_bytes()).hexdigest() == digest, file

p = 47
R = fmpz_mod_poly_ctx(p)
t = R.gen()
zero = R(0)
iv4 = pow(4, -1, p)
markers = ((-8, (-5 * iv4) % p), (10, (31 * iv4) % p))

def D5(x):
    return 132*x**5 - 330*x**4 + 300*x**3 - 120*x**2 + 20*x - 1

A, B = D5(2*t), D5(t)
h1 = 3 - 40*t
h3 = -528*t**5
C = -10560*t**5 + 10560*t**4 - 3600*t**3 + 480*t**2 - 2

for sig in range(2):
    a, b = markers[sig]
    a2, b2 = markers[1-sig]
    xi = (a*t - 2*t**2) * pow(b, -1, p)
    d = 1 - 2*xi
    N = C + xi*(h1 + 2*xi)
    H = h1 + 2*xi + 2*C
    G = 2*N + (3 - 8*xi)*d

    # Coefficients of the two physical Z-columns modulo the other marker.
    m0 = b2*(a2 - 2*t)
    m1 = 2*a2*t - a2*a2 + b2
    j0 = -t**3 + xi*t*b2
    j1 = t**2 + xi*t**2 - xi*t*a2
    dk = -t*b2*(4*t**2 - 2*a2*t + b2)
    dj = m0*j1 - m1*j0
    projection, rem = divmod(N*dk + (2 - 4*xi)*dj, t)
    assert rem == zero and projection.degree() == 7
    assert int(projection.leading_coefficient()) == ((-10560)*(-4*b2)) % p

    D1 = 2*N*H - (4*h3 + 3*A)*d**2
    B2 = 4*h3 + 11*A - 16*B
    D2 = 2*N*H - B2*d**2
    secant = (4*t**2*D2 - b*H*B2*d - 2*b*d*D1
              - G*(4*d*t**2 + 2*a*H*t) - (3-8*xi)*b*H**2)
    uncut = (-2*b*d**2*D1 + (4*d*t**2 + b*H)*D2
             - G*(4*d**2*t**2 + 2*a*d*H*t + b*H**2))
    assert uncut == d*secant
    assert secant.degree() <= 12 and uncut.degree() <= 14

    g = projection.gcd(secant)
    assert 0 <= g.degree() <= 7 and g.leading_coefficient() == 1
    scale, factors = g.factor()
    rebuilt = R(int(scale))
    for f, m in factors:
        assert f.degree() >= 1 and f.leading_coefficient() == 1
        rebuilt *= f**m
    assert rebuilt == g

    print("orientation", sig, "G/E/gcd degrees",
          projection.degree(), secant.degree(), g.degree())
    factors = sorted(factors, key=lambda z: (z[0].degree(), tuple(map(int, z[0].coeffs()))))
    for f, mult in factors:
        bad = [name for name, P in (("t",t),("A",A),("d0",d),("H",H),("H+d0",H+d))
               if P % f == zero]
        if D1 % f == zero and (A-2*B) % f == zero:
            bad.append("zero D")
        for i, (av, bv) in enumerate(markers):
            c1 = (2*t-av)*N + 2*d*xi*t
            c2 = 2*d*t**2 - bv*N
            if c1 % f == zero and c2 % f == zero:
                bad.append("not late-only: harmonic marker " + str(i))
        if bad:
            status = ("removed by named guards", tuple(bad))
        elif f.degree() % 2 == 0:
            status = ("outside the odd residue field",)
        elif f.degree() == 1:
            status = ("rational affine pair already excluded",)
        else:
            status = ("only necessary support; no lifting claim",)
        print(tuple(map(int, f.coeffs())), mult, status)
