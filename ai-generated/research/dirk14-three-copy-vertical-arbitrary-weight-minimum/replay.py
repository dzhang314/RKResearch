#!/usr/bin/env python3
"""Exact replay for the physical single-pair erased-row extension."""
from hashlib import sha256
from pathlib import Path
import sys

import sympy as S

base = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else Path(__file__).resolve().parents[1]
prefix = "dirk14-three-copy-"
pins = {
    prefix + "live-vertical-minimum": "2ce471ef255b7c66d519a6275509813c2105d32863c76e3750f22502126b90d3",
    prefix + "forced-rank-four-flags": "64a74012402be18a360475fbdc6d322d340e520834025cfabdaa74740ed6d0e3",
    prefix + "actual-grade-eight-rank": "0feca6a6f196757cf3f54fb981ffec7de7ec81ed83e4a6b11647350e90dcc957",
    prefix + "forced-vertical-quadratic": "b6024b07457c878ac00b650873905dfda52e163484be9cfe96b1590267d38d83",
    prefix + "vertical-zero-pool-all-timing-cap": "ac3bb456c354c449b96770aa324cc058f56277e913bc172218c30bdda60432ef",
    prefix + "vertical-after-three-cap": "2d89a2714c22d8997bfc5e684415a7981f9aab65f66ee5cdc291455707cc3199",
    prefix + "vertical-after-two-cap": "4e882eb14117d11f08568c83d46ebc684052ef9d176cd77f15440365c8695b5f",
    prefix + "vertical-quadratic-one-between-cap": "ceed147b3b0d26c1faa54d2e95274a06f54643c5cc7971c3661635397925d200",
    prefix + "vertical-quadratic-one-between-erratum": "b5e48b3c76fc0ae48f4e2b9c4aa9308be6f891f14daa102284c33b1989dd222e",
    "dirk14-twenty-one-restored": "fcf11251870ceb8a671b4a538d0bf7669fc9ab550ba604cb55870913fb081ccf",
}
for name, want in pins.items():
    loc = base / name
    manifest = (loc / "SHA256SUMS").read_bytes()
    assert sha256(manifest).hexdigest() == want, name
    for line in manifest.decode().splitlines():
        h, fn = line.split(maxsplit=1)
        assert sha256((loc / fn).read_bytes()).hexdigest() == h, (name, fn)
print("Ten original dependencies byte-pinned.")

def leaf(name, fn, cut=None):
    src = base / (prefix + name) / fn
    source = src.read_text()
    if cut is not None:
        assert source.count(cut) == 1
        source = source.split(cut)[0]
    ns = {"print": lambda *a, **k: None}
    exec(compile(source, str(src), "exec"), ns)
    return ns

# An actual rational five-row fixture with distinct chronological copies:
# make the second copy unweighted by the inverse of the allowed pair change.
return_files = "vertical-after-two-cap"
ns = leaf(return_files, "return.py")
q = S.Rational
ys, ws, gs, hs = (ns[n] for n in ("ys", "ws", "gs", "hs"))
P0, Q0, C0, R0 = (ns[n] for n in ("P0", "Q0", "C2", "R2"))
Y, la = ns["Y"], ns["laq"]
M = S.Matrix(5, 5, lambda i, j: ws[i] * ns["M"][i][j] / ws[j] if j <= i else 0)
X = S.diag(*ys)
t = -q(1)
T = S.eye(5)
T[1, 1], T[4, 1] = 1-t, t
assert T * X == X * T and S.ones(1, 5) * T == S.ones(1, 5)
A = T * M * T.inv()
w = T * S.Matrix(ws)
G = T * S.Matrix([a*b for a, b in zip(ws, gs)])
H = T * S.Matrix([a*b for a, b in zip(ws, hs)])
assert w[4] == 0 and w[1] == 4 and G[1] == -G[4] != 0 and H[4] != 0
assert all(A[i,j] == 0 for i in range(5) for j in range(i+1, 5))
diag = lambda f: S.diag(*(f.subs(Y, y) for y in ys))
targets = [
    X*w, X**2*w/2, X**3*w/3+G, X**4*w/4+3*G/2+la*H,
    X**5*w/5+q(9,5)*G+diag(P0)*H, X**6*w/6+2*G+diag(C0)*H,
    G/2+H, diag(Q0)*H, diag(R0)*H,
]
for v, target in zip([X**k*w for k in range(6)] + [G,H,X*H], targets):
    assert A*v == target
print("An actual erased-return five-row fixture passes all 45 raw comparisons with a live vertical pair.")

# An erased fresh receiver after two extant exterior labels: F_4 and Y F_4.
Y, r, u = S.symbols("Y r u")
F = S.Poly(Y*(Y-1)*(Y-r)*(Y-u), Y)
assert [F.nth(k) for k in (3, 4, 5)] == [-1-r-u, 1, 0]
assert [F.nth(k-1) for k in (3, 4, 5)] == [r+u+r*u, -1-r-u, 1]
la = 3*(r-1)*(r-2)
assert S.expand(la-6*(1-r)*(1-u)-3*(r-1)*(r-2*u)) == 0

# One exterior before the nonflat return, one afterward.
m = leaf("vertical-quadratic-one-between-cap", "regular.py", "\nz=S.symbols('z')")
Y, r, u, P, C2, u0, d4, la = (m[k] for k in ("Y","r","u","P","C2","u0","d4","la"))
C = S.cancel
slope = S.Poly(P, Y).nth(1)
assert C(slope - q(18,5)*(r-1)**3/(2*r-1)) == 0
A4, K4 = r*r-4*r+1, 5*r*r-14*r+5
pole = r*r-3*r+1
guard = r*(r-1)*(r-2)*(r+1)*(2*r-1)*A4*K4
for a in S.Poly(P,Y).all_coeffs()+S.Poly(C2,Y).all_coeffs():
    d = S.fraction(C(a))[1]
    assert all(S.rem(guard, f, r) == 0 for f, _ in S.factor_list(d,r)[1])
e1, e2 = 1+r+u0, r+u0+r*u0
y = C((la*e1-P.subs(Y,0))/slope)
assert C(y+r*(r+1)*(3*r*r-7*r+3)/(2*(r-1)**2*A4)) == 0
assert C(C2.subs(Y,y)-la*(e1*e1-e2)
         -3*r*r*(r-2)*(r+1)**2*pole**2/(2*(r-1)*A4**2*K4)) == 0
n, d = S.fraction(C(d4.subs(u,u0)))
assert S.rem(n,pole,r) == 0 and S.gcd(d,pole) == 1
n, d = S.fraction(C(P.subs(Y,r+1)-la*(1+r+(r+1))))
assert S.rem(n,pole,r) == 0 and S.gcd(d,pole) == 1
assert S.gcd(S.fraction(C(slope))[0],pole) == S.gcd(S.fraction(C(slope))[1],pole) == 1
print("One-between erased exterior: regular debt factors; the whole first-polar field forces its old label u.")

# Two exterior labels before the nonflat return, including its scalar polar.
m = leaf(return_files, "regular.py", "\ndef T(f):")
r, u, la, P, Ct = (m[k] for k in ("r","u","la","P","Ct"))
s = S.Symbol("s")
L = s*s-4*s+1
K4 = 5*s*s-14*s+5
pole = s*s-3*s+1
live = s*(s-1)*(s+1)*(2*s-1)*(s-2)*L*K4
# Only previous clock and height guards are used when specializing the fits.
for a in P+Ct:
    d = S.fraction(C(a.as_expr()))[1]
    assert all(S.rem(live, f, s) == 0 for f, _ in S.factor_list(d,s)[1])
assert C(P[1].as_expr()--q(18,5)*(s-1)**3*(2*s-1)*L/(s*s*(s-2)*(s+1)**2)) == 0
e1, e2 = 1+r+u, r+u+r*u
y = (la*e1-P[0])/P[1]
assert C(y.as_expr()-(3*s*s-7*s+3)/(2*(s-1)**2)) == 0
debt = (m["Pvalue"](Ct,y) - la*(e1*e1-e2)).as_expr()
assert C(debt+3*(2*s-1)**2*L*pole**2/(2*s*s*(s-1)*(s+1)**2*K4)) == 0
assert C(y.as_expr()-1-pole/(2*(s-1)**2)) == 0
assert S.gcd(S.fraction(C(y.as_expr()))[1],pole) == 1
print("After-two erased exterior: complete debt factors; the only remaining factor forces the old pair label 1.")
