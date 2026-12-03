# The last two-seen chronology fails at the next literal row

**Result.** The protected real strict nineteen-stage ordinary ERK12
two/five zero-marker, two-layer, rank-two \(L_3\), three-dirty chart
cannot have exactly two fixed clean donor labels seen before
the first positive score.
The
[previous literal cut](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-twelfth-mate-exit/README.md)
puts its first scored interior at physical 9,
both unseen raw clean mates at physical 10/11,
and every later dirty peer after physical 11.
This packet excludes both possibilities at physical 12:
a dirty peer, or the second positive score.
No all-case zero-marker, other rank, or unrestricted
width-nineteen exclusion is claimed.

Use grade equal to rooted size minus one.
The true original weighted compensation rooms
are \(L_4=sP_3(Y)=\operatorname{Ann}(E_7)\) and
\(W=sP_4(Y)=\operatorname{Ann}(E_6)\).
Write \(a,b\) for the reflected clocks of the
actual unseen mates at 10/11, and \(c,d\) for the
other two reflected later scored interiors.
They are four distinct positive fixed labels,
and the first positive score has another one.
Every later scored interior has nonzero \(s\)
and nonzero ordinary score.
Let \(D_3\) here denote the monic hull of the three
**reflected** dirty labels, disjoint from \(a,b,c,d\).
Use \(J\) for the primitive from zero in the
reflected scalar variable.

## 1. The original order-eight density through physical 11

There is an actual weighted row
\[
                     \lambda_0=b\rho_0(Y)+sD_3(Y)
\]
supported through physical 11, where \(\rho_0\in YP_3\).
Indeed the \(sD_3\) term is zero at the three later
raw dirty peers, and the four remaining positive
score equations at \(a,b,c,d\) uniquely fix
\(\rho_0\) by ordinary interpolation on \(YP_3\).
The literal terminal has reflected clock zero
and \(s=0\).
The true order-eight payments follow from the
actual annihilator \(L_4\) and polynomial degree
at most four. This density is nonzero at
all four later scored labels since \(D_3\) is
nonzero there and those ordinary and \(s\) scores
are nonzero.

The actual advance \(\lambda_0 A\) has true
grade-six density \(J\rho_0\) by Fubini and is
supported only through physical 10.
Its \(sP_4\) correction to \(bJ\rho_0\)
has roots at the three later raw dirty
peers and at the zero-score clean mate
at physical 11, clock \(b\).
It is therefore \(sD_3(Y)(Y-b)\gamma\).
The coefficient \(\gamma\ne0\), since otherwise
\(J\rho_0\) would vanish at all four
later positive scored labels, and have
a double root zero in degree at most five.
In particular \(J\rho_0(b)=0\), and write
\[
                            J\rho_0(Y)=Y^2(Y-b)R(Y),
                                    \quad R\in P_2,\quad R\ne0 .
\]
Comparison of the original and advanced
rows at the later scores gives
\[
                    J\rho_0(y)=\gamma(y-b)\rho_0(y)
                         \qquad(y=a,b,c,d).
\]
At \(a,c,d\) cancel the actual nonzero
\(y(y-b)\). The three conditions are the cubic
matrix pencil on the coefficients of \(R\):
\[
             yR(y)=\gamma[(3y-2b)R(y)+y(y-b)R'(y)] .          \tag{1}
\]
In monomial basis \(1,Y,Y^2\) its entry in column
\(k=0,1,2\) is \(y^k[y-\gamma((k+3)y-(k+2)b)]\).
These equations use only the exact paid
weighted rows above.

## 2. If physical 12 is the first dirty later peer

Let \(\delta\) be its reflected clock, so the
other two later dirty peers still follow 12.
The full original order-eight row with correction
\[
                sP_1(Y),\qquad P_1(Y)=D_3(Y)/(Y-\delta)
\]
can be supported through 12: use the unique
\(\rho_1\in YP_3\) with
\[
                    \rho_1(y)=\rho_0(y)/(y-\delta)
                                 \quad(y=a,b,c,d).
\]
These denominators are nonzero at the four
clean scores. Its actual advance is zero at
all three later dirty peers, including at the
just-retained original raw 12, by strictness.
Thus its genuine \(sP_4\) correction has
form \(sD_3(Y)M(Y)\), \(M\in P_1\).
Comparing at the four scored labels with
\(b\rho_0+sD_3=0\) gives the additional
true affine requirement
\[
                         J\rho_1(y)=\rho_0(y)M(y)
                                      \quad(y=a,b,c,d).       \tag{2}
\]
This is independent of (1); it uses the
advance of an additional density on a
literal larger prefix.

The [dirty-row replay](dirty_replay.js) verifies
the incompatibility of (1) and (2) in the
actual algebraic candidate fields, as follows.
The exact earlier
[quadratic \(s/t\) cut](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-unseen/README.md)
gives the polynomial \(\mathcal P_{AB}(z)\)
in \(z=s_{\rm clock}/t\), with
\(A=(1-a)/t,\ B=(1-b)/t\), and
\(u_*=u/t\) given by its original Möbius
formula. Hence \(\delta=1-t,\ 1-tz,\)
or \(1-tu_*\).
In the new script the monic quadratic
leaders and the \(u_*\) denominator
norms are checked at both primes for every
fixed orientation. No choice of a root is
made.

The determinant of (1) gives the cubic
constraint on \(\gamma\).
After making it monic, select the cross
product of two rows of (1) for which a
component has nonzero multiplication norm
in the cubic quotient. That verified
component is a unit at every root of the
cubic after reduction. Thus the selected
cross product is nonzero at any actual
\(\gamma\); the true \(R\) is proportional
to it. All statements here and (2) are
homogeneous in the coefficients of \(R\).

In the joint algebra of the monic
quadratic in \(z\) and the monic cubic
in \(\gamma\), evaluate \(\rho_0\) from
that cross product.
For the inputs to the degree-four interpolation
of \(\rho_1\), clear the product of all four
\(y-\delta\) factors, using homogeneous
numerator and denominator of \(\delta\) if needed.
This is a common nonzero real scale; it does
not require any of those divisors to be units
in the reduced algebra.
Thus for each \(y\), the script uses
\(\rho_0(y)\) times the product of the other
three cleared factors as interpolation value.
The density lies in \(YP_3\), so its primitive
values are found by scalar Lagrange interpolation
there and exact integration.
For each triple of scored nodes, form the
determinant of the three columns
\(\rho_0(y),y\rho_0(y),J\rho_1(y)\).
Equation (2) requires all of these to vanish.

For each of the 360 ordered options the replay
finds a triple determinant of nonzero
multiplication norm in the six-dimensional
joint reduced algebra. The products of the
selected determinant norms are 1134 mod 1373
and 58 mod 653.
The separate cubic-leading products are 456
and 282, and cross-product component norm
products 1179 and 574; the \(u_*\)-denominator
norm products are 847 and 195.
In particular all degree and denominator
conditions used above hold at every ordered
specialization in either replay.

To justify the original-field implication,
choose a place above one of the split primes
in the coefficient field containing the
actual fixed roots and algebraic candidates.
The five integral fixed clocks reduce to
the five distinct checked roots; all orientations
are included. The monic equations with integral
coefficients make the actual \(z,\gamma\)
integral at that place. The computed unit norms
make the selected determinants nonzero under
the induced evaluation map from the finite
reduced algebra to any such residue extension.
An original zero triple determinant would
reduce to zero. This proves the contradiction
without inferring failure from a finite-field
point search, or assuming that either
polynomial is irreducible.

## 3. If physical 12 is the second scored interior

Let \(e\in\{a,b,c,d\}\) be its reflected clock.
Take the purely ordinary marked row
\[
                             b\rho_2(Y),\qquad
              \rho_2(Y)=Y\prod_{y\in\{a,b,c,d\}\setminus\{e\}}(Y-y).
\]
It is supported through literal 12, has
true order-eight weighted payments, and no
claim of ordinary order on that prefix is used.
Its actual advance clears physical 12
as well, and its \(sP_4\) correction
is divisible by \(D_3\), because all three
later dirty raw peers are after 12.
At the four positive scored labels including
the actual \(e\)-score it follows that
\(J\rho_2(y)=\rho_0(y)M_2(y)\) for some affine
\(M_2\), by the same \(b,s\) relation from \(\lambda_0\).
This exact condition is independent of the
dirty-label choices.

The [scored-row replay](score_replay.js) checks
the corresponding three-column triple
determinants in the monic cubic quotient alone.
It uses (1) and the same nonzero-component
cross product construction; the primitive of
\(\rho_2\) is now a fixed polynomial.
All eighty choices (twenty ordered first
score and last unseen clock, times four
possible second scores) fail.
The products of the selected determinant
norms are 127 mod 1373 and 548 mod 653,
with cubic leading and kernel-component
norm guards checked. The original-field
lift is the same as in the dirty-row test
but has no \(z\)-equation or \(u_*\) denominator.

These two alternatives exhaust the literal
physical row 12: after both genuine clean
raw mates, the only nonterminal possibilities
are a later dirty peer or the next scored
interior. This completes the two-seen exclusion.
Run both exact JavaScript replays for the
supporting arithmetic. There is no native
Lean theorem or unrestricted stage claim.
