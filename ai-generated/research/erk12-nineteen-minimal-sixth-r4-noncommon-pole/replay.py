"""Exact lower-field and marked-upper receipts for the noncommon affine rank-one exit."""
from pathlib import Path
from runpy import run_path

import sympy as sp

lower = run_path(str(Path(__file__).resolve().parent.parent /
                      "erk12-nineteen-minimal-sixth-r4-common-pole" / "replay.py"))
p, Z = lower["p"], lower["Z"]
x0, a0, stop = (lower[k] for k in ("x0", "a0", "stop"))
Q, H = lower["Q"], lower["H"]
assert (p, x0, a0, stop) == (29, 22, 0, 4)
S = sp.Symbol("S")
G = sp.Poly((Z-S)*(Z-a0)*H.as_expr(), Z)
Phi = sum(c*pow(j+1, -1, p)*Z**(j+1) for (j,), c in G.terms())
V, rem = sp.div(Phi.subs(Z, stop)-Phi, Z-stop, Z)
assert rem == 0
V = sp.Poly(V, Z, S, modulus=p)
assert V.degree(Z) == 4 and V.degree(S) == 1
assert sp.expand(V.as_expr() - (-6*Z**4-(7*S+14)*Z**3+(7*S-2)*Z**2+(5*S-8)*Z-9*S-3)) == 0
assert Q.degree() == 3 and Q.LC() % p == 11
for j, residue in ((0,3),(1,22)):
    U = sp.Poly(V.as_expr().subs(S, j), Z, modulus=p)
    assert U.degree() == 4 and U.LC() % p == 23
    assert Q.resultant(U) % p == residue

QS = sp.Poly(Q.as_expr().subs(Z, S), S, modulus=p)
Qcut, rem = sp.div(Q.as_expr(), Z-S, Z)
assert sp.expand(rem-QS.as_expr()) == 0
assert sp.degree(Qcut, Z) == 2 and sp.Poly(Qcut,Z).LC() == 11
D = sp.Poly(sp.resultant(Qcut, V.as_expr(), Z), S, modulus=p)
assert D.degree() == 8
r = D.rem(QS)
assert r == sp.Poly(7*S*S+2*S+1, S, modulus=p)
assert QS.resultant(r) % p == 27
assert QS.resultant(D) % p == 11
A = sp.Poly(-10*S*S+7*S-5, S, modulus=p)
B = sp.Poly(9*S+3, S, modulus=p)
assert A*r+B*QS == sp.Poly(1, S, modulus=p)
print("marked upper at p=29: s=0 ⇒ 3, s=1 ⇒ 22, Q(s)=0 ⇒ reduced resultant 27 (unreduced 11)")
