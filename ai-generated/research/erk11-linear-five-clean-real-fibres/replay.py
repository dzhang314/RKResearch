"""Exact replay of the two literal-prefix splits; Python FLINT 0.9.0."""
import argparse
from math import lcm
from pathlib import Path
import runpy

assert __debug__
parser = argparse.ArgumentParser()
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--carrier", action="store_true", help="only row-11 carrier")
mode.add_argument("--clean", action="store_true", help="only row-11 clean")
parser.add_argument("--emit", action="store_true",
                    help="emit Lean exact clean-fibre coefficients to stdout")
args = parser.parse_args()
assert not (args.emit and args.carrier)
prior = Path(__file__).resolve().parents[1] / "erk11-nonhalf-five-clean-linear-profile" / "replay.py"
g = runpy.run_path(str(prior))
R, UP, F, Z, O = (g[name] for name in ("R", "UP", "F", "Z", "O"))
r, s, th, D, sigma, tau = (g[name] for name in ("r", "s", "th", "D", "sigma", "tau"))
FF, FG, Rf, iv = (g[name] for name in ("FF", "FG", "Rf", "iv"))
plus, mul, mod, lin, integrate = (g[name] for name in ("plus", "mul", "mod", "lin", "integrate"))

def project(p, q):
    return g["one"](p.resultant(q, 1), 0)

def monic(p):
    return p / p[p.degree()]

E = project(FF.p, FG.p)
assert E.degree() == 828
print("Prior square/mixed r-projection degree 828.", flush=True)
if not args.clean:
    y = 1 - th

    # The coefficient list W is written in Y=1-X. Integrate 0..1-X.
    def back_primitive(W):
        out, power = [], [O]
        for j, w in enumerate(W, 1):
            power = mul(power, [O, -O])
            out = plus(out, [k*w/j for k in power])
        return out

    J1 = back_primitive(mul([Z, Z, O], [y*y, -2*y, O]))
    J2 = back_primitive(mul([Z, -y, O], [2*y, -3*O]))
    H5 = mul(mul(mul(lin(0), lin(r)), lin(s)), [tau, -sigma, O])
    assert len(H5) == 6 and H5[-1] == O and len(J1) == 6 and len(J2) == 5
    fbar = mod(mul(Rf, iv), H5)
    assert len(fbar) <= 5

    def read(a, b):
        return integrate(mul(a, b))

    det = read(J1, fbar)*read(J2, H5) - read(J2, fbar)*read(J1, H5)
    assert det.p.degrees() == (11, 3) and det.q.degrees() == (6, 2)
    Ea = project(FF.p, det.p)
    assert Ea.degree() == 216
    assert E.gcd(Ea) == UP([0, 1])**18
    print("Row 11 carrier: atom bidegree (11,3), projection degree 216; "
          "exact common projection gcd x^18. The root r=0 is forbidden.", flush=True)

if not args.carrier:
    v0 = 2*r-2
    clean = v0*v0 - sigma*v0 + tau
    assert clean.p.degrees() == (8, 2) and clean.q.degrees() == (6, 2)
    Ec = project(FF.p, clean.p)
    assert Ec.degree() == 164
    M = UP([-3, 4])*UP([447, -5577, 30682, -94542, 176792,
                       -205128, 144368, -56448, 9408])
    assert E.gcd(Ec) == monic(M)**6
    print("Row 11 clean: hull bidegree (8,2), projection degree 164; "
          "exact common projection gcd monic((4x-3)*P8)^6.", flush=True)

    # Work over Q[r] and use a literal small pivot instead of reconstructing
    # singular fibres. Coefficient j is the coefficient of s^j.
    def by_s(p):
        d = p.to_dict()
        return [UP([d.get((i, j), 0) for i in range(p.degrees()[0]+1)])
                for j in range(p.degrees()[1]+1)]

    assert D.q == R(1).q
    _, _, C2 = C = by_s(clean.p)
    _, _, D2 = Ds = by_s(D.p)
    assert C2.gcd(M) == UP([1])
    for j in (0, 1):
        assert (Ds[j]*C2 - C[j]*D2) % M == 0
    print("Clean singular fibres: C2 is a unit modulo (4x-3)*P8; "
          "both cleared coefficient remainders are zero. "
          "Every apparent fibre forces the forbidden actual pivot D=0.", flush=True)

    if args.emit:
        def integral_multiple(ps):
            den = lcm(*(int(c.denominator) for p in ps for c in p))
            return [p * den for p in ps]

        def lit(p):
            assert all(int(c.denominator) == 1 for c in p)
            return "[" + ", ".join(str(int(c.numerator)) for c in p) + "]"

        ci = integral_multiple(C)
        di = integral_multiple(Ds)
        q0, rem0 = divmod(di[0]*ci[2]-ci[0]*di[2], M)
        q1, rem1 = divmod(di[1]*ci[2]-ci[1]*di[2], M)
        assert not rem0 and not rem1
        gh, a, b = ci[2].xgcd(M)
        assert gh == UP([1])
        ai, bi, scale = integral_multiple([a, b, gh])
        assert ci[2]*ai + M*bi == scale != UP()
        print("LEAN COEFFICIENTS BEGIN")
        for nm, val in zip(("c0","c1","c2","d0","d1","d2","mesh","q0","q1","ba","bb","bn"),
                           [*ci, *di, M, q0, q1, ai, bi, scale]):
            print(f"def {nm} : List Int := {lit(val)}")
        print("LEAN COEFFICIENTS END")
