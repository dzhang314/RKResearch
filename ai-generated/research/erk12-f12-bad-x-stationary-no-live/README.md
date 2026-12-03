# The two-zero true old driver cannot keep the five offsite raw masses live

This short guard applies to the
[earlier signed bad contact](../erk12-f12-bad-x-relaxed-nineteen-ten/)
with the actual two-dimensional low derivative donor frame.
Assume ordinary scalar exactness through degree eleven on the twelve
distinct scalar labels, including the old origin, a single old/raw
contact at \(x\), and the separate raw terminal \(1\). Suppose the
actual lower primitive plane contains \(XB_4=X(U_5-J_5)\), as it
would in the paid order-twelve quartic chart, and let \(P_*\) be its
actual normalized derivative source on that plane. This guard does
not require a polynomial degree for the raw adjoint.

If \(P_*(x/\rho)=P_*(y/\rho)=0\), the genuine two-donor inverse
forces \(P_*=0\). Since original derivative sources distinguish the
two true lower primitives, this implies \(XB_4=0\), hence
\(U_5=J_5\). The exact five nonorigin older labels are now all the
roots of the monic quintic \(J_5\) orthogonal for \(X(1-X)\).
They are distinct interior real points. This is a statement about
the genuine old clocks, not about a projected quadrature mesh.

There is a seven-node scalar rule exact through degree eleven on
these five physical interior sites and the two literal endpoints:
for any polynomial of degree at most eleven, subtract its affine
endpoint interpolant, leaving \(X(1-X)\) times degree at most nine;
divide the latter polynomial by \(J_5\) and use its orthogonality
against degree at most four. The remaining degree-four polynomial
is recovered by the five interior values. Thus the integral on
degree at most eleven is a linear combination of those seven
actual scalar evaluations. On the twelve distinct scalar labels
their twelve degree-at-most-eleven cardinals force the unique
weights of the real tableau's scalar rule. The five other
offsite nonterminal raw weights must therefore be **zero**.
This is incompatible with the live chart even though the two
individual weights at \(x\) may still split the same pooled mass.

Accordingly neither a degree-nine opening pole nor an
all-Jacobi stationary cancellation can certify the nonzero
zero-first-donor branch. In that branch the second actual donor
value must be nonzero. This is not a veto on nonstationary
points, other old/raw contacts, dark raw rows, or width 19
in general.

## Replay

Python 3 and SymPy independently check the quintic endpoints,
twelve scalar degree budget and exact positive-continuous
orthogonality used in the scalar uniqueness proof.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
