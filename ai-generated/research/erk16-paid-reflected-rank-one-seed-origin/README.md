# The rank-one small seed band with a seed-active origin

This written packet closes the **seed-active origin** subcase of the
[small reflected band](../erk16-paid-reflected-rank-small-band-jacobi/README.md)
over every field paid through ordinary order sixteen. Its hypotheses
are the full original width-24 frame in (1) of that proof, at most
fourteen numerical seed sites, reflected fit rank one, and nonzero
quadratic seed at the literal physical origin. In particular this is
not a conclusion for an origin on a contrast row. No field order
or assumption on signs is used.

## Both original endpoint reads

By the small-band rank count, there are eight distinct seed
labels on sixteen physical rows, four blind rows with
\(\mathcal H=F_5\cap\mathcal H\), and three genuine contrast rows.
The uniquely normalized first fit \(Q\) is the monic quintic
on the five seed-only nonzero signed \(yb\) pools. The other
three nonzero pooled labels are exactly the three contrasts.
The origin on the seed gives \(Q(1)=0\), so it is not on a
contrast row. The monic hull \(Z\) of all eight pooled labels is
\[
 Z(X)=\frac{(X-1)(2X-1)
   (715X^6-2145X^5+2431X^4-1287X^3+319X^2-33X+1)}{1430}.
\]
Indeed the original beta moments at grades zero through six
give the same orthogonal polynomial calculation as in §5
of the small-band proof. The exact rational beta Gram determinant
has numerator and denominator supported only on paid primes,
as checked here, so the calculation holds in every paid field.
The degree-seven factor is simple and avoids \(0,1\) in every
paid field by the exact discriminant and endpoint checks.

At the physically latest true contrast of reflected clock \(a\),
the genuine scalar reverse port gives \(\int_0^a X Q(X)\,dX=0\).
It is paid at cost sixteen, with \(\deg Q=5,\deg P\le4\).
At the physically earliest true contrast, of reflected clock
\(b\), the forward read gives the **different** condition
\(\int_b^1 Q(X)\,dX=0\). Here is its physical derivation. Take
an actual \(w\in F_5\) with this monic fit. Put
\(q(X)=Q(1-X)\) and use the blind carrier filler
\(g\in\mathcal H\subseteq F_5\) for the values of
\(q(c)-w\) on the blind rows. The actual grade-five column
\(\theta=q(c)-w-g\) vanishes on all seed and blind rows.
It is supported only on the three original contrast rows and
possibly the physical terminal. Genuine polynomial advance
makes \(A\theta-J(q)(c)\in F_6\), with \(J\) the anchored
primitive. For any \(f\in F_6\), its actual \(yb f\) annihilates
\(E_8\) by order \(8+6+2=16\). Consequently every \(F_6\)
column vanishes on the \(d=0,\ yb\ne0\) contrast rows by the
full original band. At the earliest contrast row strictness
makes \(A\theta=0\); the terminal cannot enter the read.
Thus \(J(q)(1-b)=0\), which is the asserted reflected integral
by literal polynomial substitution. Since the three contrast
clocks are distinct and \(1\) is a quintic root, the two
observed clocks \(a,b\) are distinct and neither is \(1\).

## A divided-difference norm for each orientation

Fix a prospective stopped clock \(z\), either \(1/2\) or one
of the sextic roots. Put \(F_z(X)=Z(X)/(X-z)\). The two other
excluded labels \(u,v\) are distinct roots of
\(F_z(X)/(X-1)\). Write \(L_z\) for the linear functional
\(\int_0^z X\,\cdot\) in the reverse orientation, or
\(\int_z^1\,\cdot\) in the forward orientation. Set
\[
 M_z(T)\coloneqq840\,L_z\left(\frac{F_z(X)-F_z(T)}{X-T}\right).
\]
The divided difference is a polynomial. The normalization
\(840\) is a unit at every paid prime and clears all relevant
scalar primitive denominators. At the other excluded roots,
\[
 M_z(u)-M_z(v)=840(u-v)L_z(Q)
\]
by subtracting the two actual monic divisions. A zero stopped
read therefore collides two values of \(M_z\) on the degree-six
root algebra. The characteristic polynomial of multiplication
by \(M_z\) on that algebra has a repeated root, because its
roots are the six values on the actual distinct labels. The
resultant with its derivative must vanish. Taking its norm
against \(z-1/2\) or the monic sextic is an exact integer
numerator obstruction after clearing paid denominators.

All these matrices and quotient polynomials are defined over
the integers with the paid primes inverted; the defining
quotient polynomials are monic. In the replay, the moment
traces and characteristic polynomial are reconstructed by
the Newton identities, with indices at most six. Exact
rational polynomial Euclidean division computes the same
fixed-degree resultant. Intermediate rational divisions do
not restrict specialization: its true determinant and its
reduced monic-quotient coefficients descend to the paid
integer localization, whose monic-quotient algebra is
torsion-free. A common finite root after reduction forces the
fixed-degree determinant to vanish even if a specialized
second polynomial drops degree. The replay checks the
rational norm denominators and all scalar guards explicitly.

The three possible ordered pairs of stop types are
half/sextic, sextic/half and sextic/sextic. Half/half is
impossible by distinctness. The gcds of their reverse and
forward numerator norms after removing paid primes are
respectively \(1,1,67^2\). In particular no characteristic-zero
solution occurs, and the only paid characteristic left is
\(67\).

## Exact remaining field

At \(67\) the seven Jacobi roots are the four sextic roots
\(18,19,49,50\), the midpoint \(34\), and the two roots of
\(X^2-X+32\). The latter polynomial has no root in
\(\mathbb F_{67}\), as the replay verifies, so the splitting
field is \(\mathbb F_{67^2}\). The proof tests the four
nonendpoint roots of \(Q\) among these seven, and every
ordered choice of two of the three remaining roots for
distinct first and last contrast. There are 210 ordered
tests. Four reverse and two forward tests vanish, with no
joint zero. This exhaustive calculation on the exact
geometric roots also applies in any coefficient field
of characteristic \(67\) carrying those roots.

For orientation only, the replay also prints two reverse
obstruction norms for the **different** case when the origin
itself lies on the contrast (one of \(u,v\) then equals \(1\)).
Those are necessary conditions only, not an exclusion of that
case.

Run \(\texttt{python3 replay.py}\) with python-flint and compare
the exact expected output. This is not a Lean proof or an
unrestricted width-24 floor.
