from hashlib import sha256
from pathlib import Path
import signal
import sys

def stop(sig, frame):
    raise SystemExit("fixed ten-second harmonic-only profile cap")

signal.signal(signal.SIGALRM, stop)
signal.setitimer(signal.ITIMER_REAL, 10)
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

assert len(sys.argv) <= 2
base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
parent = base / "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-harmonic-only-marker-zero-scaled-square-two-profiles"
manifest = (parent / "SHA256SUMS").read_bytes()
assert sha256(manifest).hexdigest() == "7e5ab5929592348ec4cc18f811e021dde01590743f56322e9e5f880382bcd60c"
for line in manifest.decode().splitlines():
    digest, file = line.split("  ", 1)
    assert sha256((parent / file).read_bytes()).hexdigest() == digest, file

p = 47
P0 = fmpz_mod_poly_ctx(p)
t0 = P0.gen()
iv4 = pow(4, -1, p)
marks = ((-8, (-5*iv4) % p), (10, (31*iv4) % p))

def d5(x, make):
    w = make(132)
    for n in (-330, 300, -120, 20, -1):
        w = w*x + make(n)
    return w

def harmonic_C(t, make):
    return (-make(10560)*t**5 + make(10560)*t**4 - make(3600)*t**3
            + make(480)*t**2 - make(2))

for sig in range(2):
    a, b = marks[sig]
    ao, bo = marks[1-sig]
    cf = 3 - 40*t0 + (2*a*pow(b, -1, p))*t0
    G = b*b*harmonic_C(t0, P0) - 2*b*t0**2 + b*(a-2*t0)*cf*t0
    assert G.degree() == 5 and int(G.leading_coefficient()) == (-10560*b*b) % p
    scale, factors = G.factor()
    rebuilt = P0(int(scale))
    for ft, mlt in factors:
        assert ft.degree() >= 1 and ft.leading_coefficient() == 1
        rebuilt *= ft**mlt
    assert rebuilt == G
    factors = sorted(factors, key=lambda z: (z[0].degree(), tuple(map(int, z[0].coeffs()))))
    print("orientation", sig, "degree", G.degree(), "factors",
          [(tuple(map(int, ft.coeffs())), n) for ft, n in factors])

    for ft, mult in factors:
        key = tuple(map(int, ft.coeffs()))
        n = ft.degree()
        if n == 1:
            print(key, "unit failure or already excluded rational affine pair")
            continue
        if n % 2 == 0:
            print(key, "outside odd residue field")
            continue
        F = fq_default_ctx(modulus=ft, var='b', fq_type='FQ_NMOD')
        P = fq_default_poly_ctx(F)
        X = P.gen()
        t = F.gen()
        z, one, two = F(0), F(1), F(2)
        cp = lambda c: P([c])
        zero = P(0)

        def value(ply, x):
            y = F(0)
            for u in reversed(ply.coeffs()):
                y = y*x + u
            return y

        if t == z:
            print(key, "removed zero t")
            continue
        A, B = d5(two*t, F), d5(t, F)
        if A == z:
            print(key, "removed filled-marker collision A=0")
            continue
        e, j = F(a)/t, F(b)/(t*t)
        c = F(3)-F(40)*t+two*e/j
        xi = (e-two)/j
        d = one-two*xi
        if c == z or d == z:
            print(key, "removed c or 1-2xi unit failure")
            continue
        r = -two/c
        if r == two:
            print(key, "removed residual r=2")
            continue
        K = c/j
        h3 = -F(528)*t**5
        kap = (K-h3)/(F(3)*A)
        aold = F(4)*K/A
        gamma = F(20)-F(8)*e+F(3)*j
        D0 = (F(16)*B-F(5)*A)/A-F(12)*kap
        D1 = -F(3)+F(12)*kap
        D2 = D0+two*D1
        zeta = -(D2+aold*gamma*(xi*r-one)/F(4))/(aold*r*d)
        beta = gamma/F(4)-two*zeta
        l = D1-aold*zeta
        D = P([D0,D1])
        J1 = P([-aold*r,aold])
        Z = P([beta,zeta])
        Lam = X*D-J1*Z
        assert Lam == P([aold*r*beta,-two*l-xi*aold*r*beta,l])
        if Lam == zero:
            print(key, "removed nonprimitive late factor")
            continue
        Qs = P([j,-e,one])
        Qt = P([F(bo)/(t*t),-F(ao)/t,one])
        if Lam.gcd(Qs*Qt).degree() != 0:
            print(key, "removed because not harmonic-only")
            continue
        d = Lam.degree()
        assert 0 <= d <= 2

        Pfull = d5(P([z,t]), lambda u: cp(F(u)))*cp(-F(4)/(F(3)*A))
        P1 = Pfull // Qs
        assert Qs*P1 == Pfull and P1.degree() == 3
        q1, q2 = value(Qt, one), value(Qt, two)
        assert q1 != z and q2 != z
        B1 = X-cp(one)
        v1 = Qt*((cp(two)-X)*cp(one/q1)-B1*cp(F(4)/q2))
        prof = [("q(2) nonzero", v1)]
        p11 = value(P1, one)
        if p11 != z:
            prof.append(("q(2) zero", P1*cp(one/p11)))
        else:
            print(key, "q(2) zero profile removed by P1(1)=0")
        f = X**2*(cp(two)-X)
        for label, v in prof:
            assert value(v,one) == one and v % Qt == zero
            J = (v-f) // B1
            assert B1*J == v-f and J.degree() <= 2
            Gd, Gz = D*J-J1*Qs, Z*J-X*Qs
            assert Gd.degree() <= 3 and Gz.degree() <= 3
            cap = (Gd.degree() <= d+1, Gz.degree() <= d+1)
            affine = (Gd % Lam == zero, Gz % Lam == zero)
            print(key, label, "late degree", d, "cap/affine", cap, affine,
                  "necessary profile survives" if all(cap+affine) else "fails original remainder")
