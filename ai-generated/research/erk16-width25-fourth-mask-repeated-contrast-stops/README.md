# Width 25: three genuine repeated-contrast exits for the original fourth-grade mask

Work over a field where \(16!\ne0\). In the original strict
width-25 order-sixteen chart of the
[full-eighth, lower-seventh census](../erk16-width25-full-eighth-lower-middle-census/README.md),
assume \(f_8=10,\ f_7=7\) or \(8\), \(f_5=5,\ f_6=6\),
positive fifth-grade fit rank and blind rank three.
The census gives the original full quadratic band,
the true quartic/tertiary pair from a grade-four column,
and the literal grade-four compensated mask.
Assume this pair has **five distinct numerical contrast
clocks on exactly six physical contrast rows**. Consequently
there is one repeated numerical clock, not two.
The following three subcases of this repeated chart
are impossible over every paid field:

1. The four exposed forward/reverse clocks defined below
   are distinct and all nonzero.
2. The repeated nonorigin clock is both the first nonzero
   forward physical stop and the physically last reverse
   stop (the same abscissa, not the same physical row).
3. The repeated origin clock is physically last.

This does not exclude every repeat chronology or the
other full-eighth numerical partitions.

## Original stops without copying any stage

Use the forward clock \(X=c\) and the degree-at-most-four
forward fit \(q(X)=Q_\ast(1-X)\). The original grade-four
mask \(\theta\) equals \(q(c_i)\ne0\) on the true contrast
support and may additionally be supported at the actual
terminal. Its pure model correction and the true forward
advance pay every scalar multiplier of degree at most two
on these reads: the correction lies in \(F_7\), which
vanishes at the original live zero-seed contrast rows.

The original physical origin is in contrast by the
stopped cubic argument in the census. Its clock is 0.
All contrast clocks differ from 1 because their \(yb\)
weights are nonzero. Let \(u\) be the first physically
encountered nonzero contrast clock and \(a\) the first
one outside \(\{0,u\}\). Let \(z\) be the physically last
contrast clock and \(h\) the latest one different from \(z\).
These are all chronological choices; \(z\) or \(h\)
can in principle be a repeated zero clock. Strictness and
the actual multipliers \(X,X^2\) at \(u\), and
\(X(X-u)\) at \(a\), give
\[
  \int_0^u Xq=0,\qquad \int_0^u X^2q=0,\qquad
  \int_0^a X(X-u)q=0 .
\]
They kill **all** earlier physical repeats of the
already observed clocks. In reverse the original full
\(E_8^\perp\) quadratic cover pays the reverse
multipliers \(1,Y\) and \(Y-(1-z)\), with the two
separate costs \(8+4+1+3=16\) and \(8+3+1+4=16\).
After reflection the true stops are
\[
 \int_z^1(1-X)q=0,\qquad \int_z^1(1-X)^2q=0,\qquad
 \int_h^1(1-X)(z-X)q=0 .
\]
The last-different mask kills every later physical
repeat of \(z\), not only a single physical row.
All these are formal primitive evaluations.

Let \(Z\) be the monic degree-four hull of the **nonzero
numerical** contrast labels. The original true contrast
moments with \(XZ(X)X^j,\ 0\le j\le5\), give
\[
                  \int_0^1 X(1-X)q(X)Z(X)X^j\,dX=0.
\]
Each multiplier kills the physical contrast row by row,
including every repeat, and has degree at most ten.
The moment law therefore costs at most sixteen and
does not use pooling or equality of higher profiles.

In subcase 1 the four labels \(u,a,h,z\) are exactly
the four nonzero contrast labels. The scalar polynomial,
the two outer pairs, the two inner reads, and all six
moments are precisely the original scalar packet in §3
of the [fourth-grade mask exclusion](../erk16-paid-reflected-rank-two-fourth-mask/README.md).
Its all-paid exclusions apply unchanged. No selection
among same-clock higher profiles is made.

## Two univariate outer-cofactor exclusions

For subcase 2 the four unmasked equations above have
outer parameters \(u,z=u\). For subcase 3 they have
\(u,z=0\). In both \(u\ne0,1\).
Write \(q=\sum_{j=0}^4 q_jX^j\).
The four outer equations form a \(4\)-by-\(5\)
homogeneous matrix in this coefficient vector.
The first two rows divide by \(u^2,u^3\), respectively.
For \(z=u\) the latter two divide by \((1-u)^2,(1-u)^3\);
for \(z=0\) they are constant rows. These divisions
only normalize an already nonzero scalar factor, and
the normalized entries are rational polynomials
in \(u\) with paid denominators.

The actual null polynomial is therefore proportional
to its signed cofactor polynomial, after the indicated
nonzero common factor is removed. For \(z=u\), divide
the five cofactors by \(u(u-1)\); their top normalized
cofactor is \(1/259200\), a paid unit. For \(z=0\),
divide by \(u(u-1)^2\); two normalized cofactors have
a resultant whose numerator has **no** nonpaid factor.
Hence they cannot both vanish at any finite \(u\) in
a paid field. In both branches the outer system has
rank four at the actual \(u\). This argument is valid
even when a specialized cofactor drops degree, since
its fixed-degree Sylvester resultant vanishes at a
common finite root.

Now \(Z(X)=(X-u)Z_3(X)\) for an actual monic cubic \(Z_3\).
Let \(\widehat q(X;u)\) be the normalized cofactor polynomial.
For \(0\le k\le8\) form the exact polynomials
\[
        \mu_k(u)=\int_0^1 X(1-X)(X-u)\widehat q(X;u)X^k\,dX .
\]
The six global moments require the \(6\)-by-\(4\)
matrix with entry \(\mu_{i+j}\) to annihilate the
coefficient vector of \(Z_3\), which is nonzero.
Its original four-row minors must all vanish at \(u\).
The exact replay takes one reference minor and its
resultants with the successive original minors.
The gcd of the numerator resultants after stripping
paid primes is one in both cases. The denominators of
all matrices and certificates are paid. Thus no finite
\(u\) in any paid field permits this rank drop, including
characteristic zero. No inner repeated-clock stop is
used in these two arithmetic cases.

For clarity, the remaining repeated arrangements
are those in which the nonorigin repeat is shared
by exactly one forward and one reverse window but
not by both outer ends (the shared clock can be
\(u=h,\ a=z,\) or \(a=h\)), and the case of a repeated
origin taken as \(h=0\) but not as \(z=0\).
No universal repeated-label elimination is claimed.

Run with python-flint:

    python3 replay.py
