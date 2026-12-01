# The asymmetric chart loses no order-twelve branch at the original scalar pivot

Completes the scalar-pivot scope of the
[regular scalar/five-row census](../dirk14-seven-old-asymmetric-regular-support-survivors/README.md)
and its separate
[true D3 penultimate cap](../dirk14-seven-old-asymmetric-d3-penultimate-cap/README.md).
The fold is the same literal 7+13 old bank, two initial raw
zero-mass helpers, all three exact size-six restores and their
live pivot, first reflected proper pair, early center, six
arbitrary distinct strict proper arms, later center and late
origin. Keep raw \(D_0=0\), actual \(D_1=(w_*/2)e_*\) local at
that last origin, the scalar precision-thirteen rule and the
max-child-seven family. Allow both center/origin mass splits.
No symmetry of the six arms, prescribed \(D_2\) tie, or assumed
full support rank is needed for this complementary argument.

## Universal support identities before any fourth pivot

Write \(U=2(1-c)-1\), \(Y=U^2\), \(a\in(0,1)\) for the first
pair square, and split the monic arms sextic as
\[
 P(U)=P_e(Y)+U P_o(Y),\qquad
 P_e(Y)=Y^3+sY^2+bY+v,\quad P_o\in P_2.
\]
Put \(A(Y)=Y(Y-1)(Y-a)\) and \(A_i=I(A Y^i)\).
The three actual scalar hull moments of
\(U(U^2-1)(U^2-a)P(U)\) are exactly
\(I(A P_e)=I(A P_o)=I(A YP_o)=0\).
The odd two-row moment matrix has rank two for every
\(a\); the three cofactor polynomials have gcd one. Thus
\(P_o\) is an arbitrary multiple of its exact cofactor
vector (including when its highest cofactor vanishes).
For the even moment there are two complementary coordinates:
solve for \(b\) using \(A_1\ne0\), or for \(v\) using
\(A_0\ne0\). These two linear pivot polynomials have gcd one.
This covers the entire scalar family and does not use a
particular coefficient of the monic \(Q_5\).

In each of these parameterizations the exact support quotient
calculates \(A_{01}=0\) and
\[
 10(a-1)^2 A_{11}=(429a^3-441a^2+155a-15)A_{02}.
\]
The normalized numerator of \(A_{02}\) has only factors of
the selected even pivot and \(a-1\), so \(A_{02}\ne0\).
Cofactor and common-factor cancellations remove only powers
or factors of the live scalar pivot and the multiplication
determinant of \(U\Theta\) modulo \(P\). The latter is live
because all arms are nonzero with live scalar cardinals.
This is an exact polynomial identity check in both coordinates.

The original homogeneous \(U\)-padded rows therefore
force \(\beta=0\) for both \(h\) and \(D_2\), regardless of
full support rank. If the early cubic is nonzero, both
constant densities vanish too, which contradicts the
original last-column equation (its right side is live
even at \(\ell=-2/3\)). Thus \(a\) is its unique real root
in \((15/100,16/100)\). At this square \(A_1\ne0\) so the
first even coordinate is now sufficient. No odd coordinate
has been divided by its leading coefficient.

## The genuine augmented incidences force the original pivot

The subsequent unpadded support compatibility
\(A_{00}\kappa_1-A_{10}\kappa_0=0\) is necessary even if the
full support matrix has rank one. Clear only the scalar
and trace denominator factors and \(P(0)\), all live.
Modulo the early cubic, its numerator becomes affine in
the two even controls \(s,v\), independent of the odd
amplitude, and its coefficient of \(v\) is nonzero.
Thus \(P\) has an exact affine description in \(s\) and
the original odd amplitude with neither fixed by a guess.

For the signed first arm \(r\), use **both original equations**:
\(P(r)=0\), and the true fourth contact applied to
\[
 Q_5=(P(U)-P(r))/(U-r).
\]
The last expression is polynomial and is the physical
quotient when \(P(r)=0\); no division by an unknown site
coefficient is performed. Together these give an augmented
two-by-three system in \(s\) and the odd amplitude. Its
coefficient determinant is identically zero, so the two
actual augmented two-by-two minors must vanish. Their gcd
is an irreducible polynomial of degree five over the early
cubic field.

Finally recompute the **original** four-by-four scalar
determinant for the four nonleading monic-\(Q_5\)
coefficients with its \(U^4\) coefficient free. Its gcd
with that degree-five polynomial is one. Thus at every
candidate of the full guarded topology the original
monic-\(Q_5\) scalar pivot is live. This closes its
singular-coordinate alternative, rather than treating
a vanished coordinate as a physical obstruction.

The linked regular census therefore applies to any putative
order-twelve solution of this topology. It forces full
support rank there, checks the separated \(\ell=-2/3\)
guard, and leaves exactly its eight guarded real scalar
points. The separate true \(D_3\) cap rules them out. This
joins the regular and singular scalar scopes only for
the stated topology; neither a general width-twenty
obstruction nor a new upper bound follows.

    python3 -B replay.py | diff -u expected.txt -
    sha256sum -c SHA256SUMS

The executable arithmetic is standalone with SymPy and python-flint.
