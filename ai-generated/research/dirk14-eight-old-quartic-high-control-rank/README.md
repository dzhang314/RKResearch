# Independent real control directions for the regular ninth of the moved quartic fold

This gives an outward **local Jacobian rank** for the two actual
regular ninth conditions on the
[certified moved eight-row scalar sheet](../dirk14-eight-old-quartic-moving-scalar-eight/README.md).
Both ninth conditions are still unpaid at the exhibited point.
No new ninth row, full order claim, or width improvement is made.
The zero-self continuation, already given a separate
[collision deflation](../dirk14-eight-old-quartic-zero-self-deflation/README.md),
is not the branch tested here.

## Lower sheet and truly independent controls

Retain the two parameters $r_{\rm old},r_{\rm late}$.
The first moves the literal symmetric Boole clock and hence the
double-null restore point
$a=1/2-\sqrt{1/8-(3/2)(1/2-r_{\rm old})^2}$, not merely a
dirty old clock with fixed receivers. The second moves the first
separated late proper row, using the original guarded moving
one-pair formulas. The remaining variables in the lower chart
are the physical old scale $s$, the late sixth clock $z$ in
normalized units, the scalar scale $\eta$, and the chosen
third quartic root $w$ in physical reflected units.

The four defining lower residuals are the true old Jacobi
identity, the remaining scalar moment after the exact quartic
Gram solve and choice of the live amplitude, the scalar quartic
equation at $w$, and the actual eighth marked cross determinant.
Thus the first four formal equations do not fit an invented
row or allow a change of its regular physical self. At the
certified exact moved point the replay only narrows the chosen
branch: the same unique negative old root is refined before
the nested scalar roots, the actual opposite eighth signs
are retained, and the inner tubes lie strictly inside the
previous ones. The independent outward Jacobian determinant
with respect to $(s,z,\eta,w)$ encloses
$1.34641764230\cdot10^{-10}$ strictly away from zero.
The implicit function theorem therefore gives a true local
two-control lower sheet. All previously certified strict
node, mass, and chronological row guards persist there.

## Actual regular ninth gates

Use the six paid proper normalized labels, and let $p$ on
them and $Y=0$ represent $h+\kappa g$, with the true pooled
height at their one proper repeat. Let $M$ be their hull
including zero and put
\[
 n=[Y^6]p,\quad m=( [Y^5]p-n[Y^6]M)/n,\quad
 d=Y-m,\quad f=nM-dp\in P_5,\quad \ell=[Y^5]f .
\]
The true adjusted cubic $C=R-mQ+\kappa(1-m)+\mathcal T f$
satisfies the quotient law
$fC-dJf=\ell[Y^3]C\,(Y-t)M$ on the paid sheet.
The shifted-quotient proof of the
[regular ninth gate](../dirk14-null-restore-projected-budget/README.md)
applies: the common actual receiver correction is the same
leading-coefficient correction for every high read, now with
the positive integral formula of the
[quartic receiver proof](../dirk14-eight-old-quartic-null-projected-ninth/README.md).
At nonzero-self regular ninth it requires the normalized clock
$t$ and actual height $h_*=-f(t)/(t-m)$, regardless of late
retargeting. The circuit guards the named leading coefficients,
separations, and divisions at the moved anchor. It does not
assert the remaining sufficiency coefficient at an unknown
future common zero.

Write $E_5$ for the five original proper-label hull in physical
units and $L_4$ for the scalar monic quartic. The remaining
three-label hull is $L_3=L_4/(X-w)$. Let $x_*=\eta t$ and
$U=\eta^3\alpha$ be the already determined scalar cofactor.
Test the two true regular mismatches
\[
 L_3(x_*),\qquad
 h_*\int_0^1 WE_5(X-w)
       \frac{L_3(X)-L_3(x_*)}{X-x_*}\,dX - x_*U .
\]
The displayed divided difference is polynomial even off the
ninth clock equation; it equals the physical cardinal
numerator after that equation is paid. Deflating $w$ prevents
a collision with the previous eighth from paying the clock
polynomial. These definitions are exact smooth extensions
off the lower equations, used only to take their derivatives
along the genuine lower sheet. Under the usual nonpolar
guards their vanishing is necessary for the real regular ninth;
ordinary higher rooted closure remains separate.

## Outward rank at the exact moved point

For the four lower residuals $F$ and the two high residuals $H$
the circuit obtains derivatives by outward forward-mode
arithmetic; a differentiated matrix solve uses
$A x'=b'-A'x$. The actual two-control Jacobian is
\[
 H_{\rm controls}-H_{\rm dependent}
        (F_{\rm dependent})^{-1}F_{\rm controls}.
\]
Its determinant is strictly positive near $0.0014$, showing
that both genuine lower controls really move the two regular
ninth errors independently. The exact anchor still has
strict residuals near $-0.01646434$ and $+0.0001508$.
Its required clock and height are near $0.3849963470$ and
$12.866092$, not an unused physical site and matching height.
Independence at an unpaid point is not a common-root existence
certificate.

## Replay

Requires SymPy and python-flint. Both the real exact input and
the interval derivative primitives are manifest-pinned.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
