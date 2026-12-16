# Leading seed-clock rank and the first actual shared tuples

This separates a
width-twenty endpoint consequence valid without a dead-mask
hypothesis from its application in the twelve-dead shared
case. The new shared-clock conclusions hold at all actual
terminal parameters, not just outside the generic finite
exception set, for the first two and (by a small exact
calculation) first three receivers in the stated grade ranges.
It does not exclude later exceptional shared-clock cases.

## 1. A general leading two-seed-clock lemma

Let \(N\) be a lower triangular primitive on a leading block
of an oriented Runge–Kutta word flag, \(Y\) its diagonal clock,
and \(g\) its actual seed. Suppose the exact two primitive
identities
\[
                        Ng=Yg,\qquad N(Yg)=Y^2g/2
\]
hold on the block. If at most two distinct clock values occur
on rows with nonzero seed, every numerical word column on
that block is in \(\operatorname{span}(g,Yg)\). Indeed the
degree-two polynomial hull of the seed clocks gives
\(Y^2g\in\operatorname{span}(g,Yg)\), and both \(Y\) and \(N\)
then preserve this span. If there is only one seed clock,
the same argument yields the one-dimensional span of \(g\).
Extra rows with zero seed impose no extra scalar clock
condition. Restriction of the full operators and their words
to a leading block is legitimate by causality.

**Actual width twenty.** In the real order-fourteen DIRK
equality case, the two tight borders give the exact \(C(2)\)
and \(D(2)\) identities and full \(E_{11}^\pm\) (the **word**
spaces), by [the tight-border theorem](DIRK-EVEN-TIGHT-BORDERS.md). Apply the leading
lemma to the first three rows in either orientation: the
restriction of a full space to those three rows has rank
three, so those three rows must have nonzero seed entries
at three distinct numerical clocks. A clock itself can be
zero; it is the seed entry that must be nonzero.
Forward, the seed is \(\mathbf1\), so \(c_1,c_2,c_3\) are
distinct, with \(c_1=0\). Reflected, the seed is \(b\),
the clock is \(y=1-c\), and the order is reversed, so
physical rows 20, 19, 18 are all **live** (each has nonzero
output weight) and at pairwise distinct clocks.
Row 20 is the literal unit clock and has zero diagonal;
rows 19 and 18 are nonunit. “Live” in this assertion
never means a nonzero primitive diagonal. This endpoint
fact is independent of the number and distribution of
output weights or zero diagonals.

## 2. The genuine commutator-first tuple gate

Let \(u_1,\ldots,u_k=v\) be the first \(k\) distinct
nonzero reflected seed clocks, in **physical oriented
chronology**. Let the current row be its first nonzero
seed occurrence. With
\(p(y)=y\prod_{h<k}(y-u_h)\), the seed-marked input \(p(Y)g\)
is zero strictly before the current row, including
intervening dead seeds and any zero clock repeats.
Its current read is nonzero. If every \(F_{k+2}^-\)
pure has zero current read and \(k\ge2\), the paid actual
commutator on \(p(Y)g\) forces the current diagonal to
vanish: its diagonal is \(-N_{ii}^2\), and its input has
zero strict past. Therefore the true paid primitives
for \(p,yp\) (grades \(k+1,k+2\)) give
\[
                             Jp(v)=J(yp)(v)=0.
\]
Both equations here are paid and the diagonal is an
actual entry, not a fitted scalar. The earlier single
tuple integral was \(J((y-v)p)(v)=0\); insisting on this
extra real commutator test is essential at finite
terminal-parameter exceptions. The scalar-only example
in [the generic chronology note](DIRK14-GENERIC-SHARED-CLOCK-CHRONOLOGY.md#a-genuine-scalar-exception-to-the-shared-clock-tuple-guard) is unchanged.

For \(k=2\), with earlier label \(u\),
\(Jp(v)=v^2(2v-3u)/6\) and
\(J(yp)(v)=v^3(3v-4u)/12\), so no such current outside
read can occur. The scalar-only \(v=2u\) exception would
instead prescribe a true **nonzero** Simpson diagonal:
the first two exact moments and the cubic/quartic
primitives at that outside row give the live donor
weights \(v/6,2v/3,v/6\) on \(0,u,v\).
In the actual width-twenty last-three-live block this
also makes \(N d^-\) nonzero at the second read (its
tap on the prior nonzero reflected cubic is nonzero).
Thus it cannot be a clean grade-four row; the
commutator proof above remains the canonical gate.

A useful purely real sufficient budget for any \(k\ge2\):
if \(F_{2k}^-\) is zero at the current read, retain the
same commutator, and instead apply the degree-\((2k-1)\)
input \(y\prod_{h<k}(y-u_h)^2\). Its strictly earlier input
is zero, its diagonal is zero, and its exact integral
is nonzero for real \(v\ne0\) even when \(v<0\).
This gives a stronger grade-budget gate without any
scalar terminal-family arithmetic.

## 3. The terminal family cannot realize the actual third tuple

For the twelve-dead case use the proved live model family
in [the generic chronology proof](DIRK14-GENERIC-SHARED-CLOCK-CHRONOLOGY.md). In reflected
coordinates its seven nonzero live roots are the roots of
\[
 G_\sigma(y)=\sigma A(y)-L_7(y),\qquad
 A(y)=(1-y)D(y)+L_7(y),\quad D=L_7'/56 .
\]
If \(k=3\) and the actual tuple gate applies, normalize
the two preceding values by the current \(v\ne0\).
The two integrals assert that their monic quadratic hull
is orthogonal to \(1,x\) for weight \(x\,dx\) on
\([0,1]\), after nonzero scaling by \(v^4\), \(v^5\).
Thus the preceding ratios are the two different roots
of \(H_2(x)=x^2-6x/5+3/10\). This statement holds
unchanged for negative \(v\) and in either chronological
order of the two preceding labels; no numerical sort is
being assumed.

Write \(z\) for one such normalized ratio. Since \(v\)
and both \(vz\) values are actual live roots of \(G_\sigma\),
they must satisfy the cross-multiplied equation
\[
                L_7(vz)A(v)-L_7(v)A(vz)=0 .
\]
This uses no division by either value of \(A\) or \(L_7\).
Divide the polynomial by the exact factor \(v\) (its
constant at \(v=0\) is identically zero; the actual
\(v\) is nonzero), then reduce in \(z\) modulo the
monic \(H_2\). The remainder is \(a(v)+z b(v)\).
It must vanish at both distinct quadratic roots, so
both \(a(v),b(v)\) vanish. The [exact replay](dirk14-z12-actual-third-tuple-replay.py) performs
this small rational division using the recurrence
\(z^2=(6/5)z-3/10\); the two primitive integral
remainders have degree twelve, with leading
coefficients preserved modulo 101, and gcd one
there. By Gauss and degree preservation they are
coprime over the rationals. This rules out the
third outside tuple under the stated \(F_5^-\)
localization, for any terminal parameter \(\sigma\)
(pinned or unpinned).

## 4. Shared-mask scope

At twelve dead stages, if there are \(m\) numerical
dead labels and \(e\) of the seven nonunit live
labels are shared, the exact dual detector
localizes \(F_d^-\) to the dead labels for
\(d\le7+e-m\) (hull multiplication costs \(m\),
and the surviving live support has \(7-e\)
distinct sites; see the generic chronology note).
Hence:
* If \(e\ge m-4\), the reflected cubic localization
  forces the first nonunit live clock shared.
* If \(e\ge m-3\), \(F_4^-\) localization and the
  canonical commutator-first \(k=2\) gate force the
  first **two** nonunit live clocks shared. They
  are the actual physical rows 19 and 18.
* If \(e\ge m-2\), \(F_5^-\) localization gives the
  exact \(k=3\) gate and the terminal-family
  calculation just proved: the first **three**
  nonunit live clocks are shared. If instead one
  has the stronger \(F_6^-\) localization, the
  real square-hull detector already suffices for
  the third, with no modular arithmetic.

For five dead labels, the three thresholds are
\(e\ge1,2,3\). The scalar-only counterexample
does not realize the actual \(F_4^-\) localization
when \(e\ge2\). The next section treats the fourth receiver under \(F_6^-\) localization. Later receivers and the remaining masks are not excluded.

## The actual fourth shared receiver in the twelve-dead DIRK14 mask

The first four nonunit live
clocks in physical reflected chronology are shared whenever
\(e\ge m-1\), where \(m\) is the number of numerical dead labels and
\(e\) counts shared nonunit live labels. This holds at all actual
terminal parameters, not just outside a finite algebraic exceptional
set. In particular \(m=5,e=4\) has all four shared labels in its
initial reflected live block, with no parameter exceptions. This is
a chronology restriction, not an exclusion of that mask.

### 1. What the localization pays

The setting is real ordinary order fourteen at width twenty, with
exactly twelve zero output weights. A live stage has nonzero output
weight, irrespective of its diagonal. The eight live labels are
distinct, the literal terminal is live at \(c=1\), and the other
seven live reflected clocks \(y=1-c\) are precisely the nonzero
roots of
\[
 G_\sigma(y)=\sigma A(y)-L(y),\qquad
 A(y)=(1-y)D(y)+L(y),\qquad D=L'/56,
\]
where \(L(y)=P_7(2y-1)\) and \(\sigma=56b_{20}\).
These are the audited mask and terminal family in
DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md and
DIRK14-GENERIC-SHARED-CLOCK-CHRONOLOGY.md (main e4a8c8a7b).
They include the pinned case \(\sigma=1\).

Write \(\Lambda\) for the \(m\) numerical dead labels in reflected
coordinates. The literal reflected zero is not counted in \(e\),
even when a dead stage also has that clock. For a reflected model-zero
column \(f\in F_d^-\), multiply by the dead hull
\(Q_\Lambda(Y)=\prod_{\lambda\in\Lambda}(Y-\lambda I)\). The result
has grade at most \(d+m\) and can read nonzero only at the \(7-e\)
nonzero live labels outside \(\Lambda\); every reflected pure has
zero read at the literal reflected origin. Pairing with the forward
monomials of degrees \(0,\ldots,13-d-m\) gives \(14-d-m\)
Vandermonde moments. Thus \(d\le7+e-m\) localizes the entire
\(F_d^-\) to the labels \(\Lambda\); when the outside support is
empty no pairings are needed. In particular \(e\ge m-1\) pays
\(F_6^-\) localization.

Use actual reflected \(N,Y,g\), with \(N\) lower triangular in
physical reverse order, diagonal clock \(Y\), and seed \(g\) equal to \(b\) in that order.
Suppose the \(k\)-th nonzero live clock \(v\), \(k\le4\), is
outside \(\Lambda\), and let \(u_1,\ldots,u_{k-1}\) be the
preceding nonzero live clocks in that order. Put
\(p(y)=y\prod_{h<k}(y-u_h)\). Then \(p(Y)g\) has zero strict past
at the current row and nonzero current read. Its factors kill the
literal reflected origin and all earlier live clocks; every
intervening seed-dead row is killed by \(g\), whether or not its
clock repeats. The model of \([Y,N]-N^2\) is zero, since
\([y,J]=J^2\) for \(Jf(y)=\int_0^y f(t)\,dt\). The actual
commutator applied to \(p(Y)g\) belongs to \(F_{k+2}^-\).
Its diagonal is \(-N_{ii}^{\,2}\), so localization, causality
and the nonzero read force \(N_{ii}=0\). The model-zero
defects of the actual primitives of \(p\) and \(yp\) are in
\(F_{k+1}^-,F_{k+2}^-\), respectively. Hence
\[
                              Jp(v)=J(yp)(v)=0.                 \tag{1}
\]
These are actual triangular-row tests, not just scalar tuple
conditions. The proofs use two grades after the degree-\(k\)
input and no higher primitive defect. The current \(g_i\ne0\)
has been canceled.

For \(k\le3\), the same zero diagonal makes the actual primitive
of \(y\prod_{h<k}(y-u_h)^2\) vanish at the row. It has
grade \(2k\le6\), but its integral is nonzero. Substituting
\(y=vz\) gives a nonzero factor \(v^{2k}\) times the positive
integral of \(z\) times a squared monic polynomial on \([0,1]\).
This works for every real \(v\ne0\). It proves the first three
claims without arithmetic stronger than an exact integral,
given the \(F_6^-\) guard here. At \(k=4\) this particular
square test would cost grade eight; the next argument uses
only (1).

### 2. The fourth tuple cannot lie in the terminal family

Let \(k=4\). The three scaled earlier values
\(z_h=u_h/v\) have monic cubic hull \(H\). Equations (1), after
substitution \(y=vz\) and division by \(v^5,v^6\), say
\(\int_0^1 zH(z)\,dz=\int_0^1 z^2H(z)\,dz=0\).
No numerical sort or sign assumption is used. Consequently
\[
 H=H_3+\rho H_2,\qquad
 H_3=z^3-\frac{12}{7}z^2+\frac67z-\frac4{35},\qquad
 H_2=z^2-\frac65z+\frac3{10}.
\]
Here \(H_3\) and \(H_2\) are the monic degree-three and
degree-two orthogonal polynomials for \(z\,dz\);
the orthogonal degree-at-most-two corrections form exactly
the line spanned by \(H_2\).

Each of \(v,vz_1,vz_2,vz_3\) is a root of \(G_\sigma\).
The polynomial
\[
 B(v,z)=\frac{L(vz)A(v)-L(v)A(vz)}{v(z-1)}
\]
is formed by exact factor division: the numerator is identically
zero at \(v=0\) and at \(z=1\). Neither denominator vanishes
when \(z=z_h\), since the four live clocks are nonzero and
distinct. Eliminating \(\sigma\) by cross-multiplication gives
\(B(v,z_h)=0\) at all three different \(z_h\).
Therefore \(H_3+\rho H_2\) divides \(B(v,z)\) in \(z\).
Write the monic remainder as
\[
                    R_0(v,\rho)+zR_1(v,\rho)+z^2R_2(v,\rho).
\]
All three coefficients would vanish at the actual pair
\((v,\rho)\). In particular both
\(\operatorname{Res}_\rho(R_0,R_1)\) and
\(\operatorname{Res}_\rho(R_0,R_2)\) would vanish at \(v\).
This implication holds even if a leading coefficient in
\(\rho\) vanishes on specialization: a finite common root
makes the padded Sylvester matrix singular.

The sealed exact replay
dirk14-z12-actual-fourth-shared-tuple-replay.py constructs
both rational resultants. They have degree 96 in \(v\).
With \(Q(v)=8A(v)-7L(v)\), exact polynomial division gives
\[
          \operatorname{Res}_\rho(R_0,R_j)
                    =v^{24}Q(v)^4 S_j(v),\qquad j=1,2.
\]
Both \(S_j\) have degree 48. Their primitive integral parts
have leading residues 82 and 63, respectively, modulo
101, and gcd one there. Thus they are coprime over
\(\mathbb Q\); preserving both leading degrees prevents a
common integral primitive factor from disappearing on
reduction. This certificate checks polynomial identities,
not a sample of clocks, placements or parameters.

Neither removed factor can vanish for the actual clock
\(v\). It is nonzero, and \(Q(v)=(8-7\sigma)A(v)\).
The coefficient of \(y^7\) in \(G_\sigma\) is
\(429(7\sigma-8)\), nonzero because \(G_\sigma(0)=1\)
and \(G_\sigma\) has seven distinct roots. Also \(A(v)\ne0\):
otherwise \(L(v)=0\) by \(G_\sigma(v)=0\), but \(A,L\)
are coprime (either use \(A-L=(1-y)L'/56\) and simple
Legendre roots with \(L(1)=1\), or the replayed exact gcd).
In particular \(v=1\) is not removed. The two reduced
resultants would have a common real root, a contradiction.
This excludes the entire fourth outside tuple under the
actual \(F_6^-\) guard.

For \(m=5,e=4\), this accounts for all four shared live
labels, not just a generic initial segment. For \(e<m-1\),
the detector does not generally pay \(F_6^-\); for a
possible fifth outside read, the analogous commutator-first
gate needs \(F_7^-\) localization instead. The same detector
pays that grade only when \(e=m\). Even where that
extra grade is available, its two primitives leave a
two-parameter monic quartic hull, not the cubic checked
here. No fifth-tuple, stage-count or whole-mask exclusion
is claimed.
