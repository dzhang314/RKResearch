# Consecutive first two nonorigin clean rows are impossible before physical ten

**Real result.** In the maximal all-live rank-two nonhalf \(N=10\)
quadratic ERK11 chart with seven distinct active clean clocks,
with \(v\) at physical row 11 and \(u\) at any row at most 9,
the first two nonorigin clean rows \(r,s\) cannot be physically
consecutive. This excludes both \((5,6)\) and \((6,7)\), with
no scalar clock monotonicity assumption. Together with the prior
exact \(u=10\), \(s=8,u=9\), and \(u=7\) closures, it leaves only
\((r,s,u,v)=(5,7,8,11)\) or \((5,7,9,11)\) in the seven-distinct
quadratic chart. It does not change the overall real 17–18 interval.

## 1. A direct stage-chronology constraint independent of adjoints

Write \(I_j=\mathcal I(X^j Q)\), where \(\mathcal I\) integrates
from 0 to \(X\), and use the literal grade-two selector \(U\).
The pure grade-five vectors
\[
 f=A(C^2U)-I_2(C),\qquad
 G=A(C^2U)+A^2(CU)-C A(CU)
\]
have proportional classes in the one-dimensional \(F_5/W\).
Indeed \(A^2(CU)\) has model \(\mathcal I I_1=XI_1-I_2\),
so the model of \(G\) is zero. The subspace \(W=\delta P_3\)
vanishes at all actual clean rows; hence the literal two-by-two
determinant of these pure coordinates at \(r,s\) vanishes.

The actual \(CU\) is zero before \(r\) (including the origin).
Consequently \(A(CU)\) and \(A(C^2U)\) are zero through \(r\),
and \(A^2(CU)\) is zero at \(r\) and the physically next row \(s\).
The grade-four \(A(CU)\) has its exact model \(I_1\) at every
clean row, in particular \(I_1(r)=0\). At row \(s\) the only
prior nonzero candidate of \(CU\) or \(C^2U\) is the same
row \(r\), so \(A(C^2U)_s=r A(CU)_s\).
Thus \(f(r)=-I_2(r)\), \(G(r)=0\), and
\(G(s)=(r-s)I_1(s)\). The two-coordinate determinant gives
\[
 I_2(r) I_1(s)=0,
\]
using only the separated clean guard \(r\ne s\).
This identity does not assume that the specific forward class
is nonzero and is logically prior to the real computation.

The [first-read-zero closure](../erk11-quadratic-before-ten-first-read-zero/README.md)
now excludes \(I_2(r)=0\) in this whole width family. Therefore
\(I_1(s)=0\). If \(Q=q_2X^2+q_1X+q_0\), factor the quadratic
part of \(12I_1=X^2(3q_2X^2+4q_1X+6q_0)\) at its known root
\(r\). Since \(0,r,s\) are distinct and \(q_2\ne0\), the actual
ordered \(s\) is exactly \(N_s/D_s\), with
\[
       N_s=-4q_1-3q_2r,\qquad D_s=3q_2\ne0.
\]

## 2. Small exact projections on the ordered root

The prior [earliest and support packet](../erk11-quadratic-before-ten-earliest-closure/README.md)
provides the actual affine gates \(Z_1(s),Z_3(s)\) and the
additional unordered determinant \(B\) for adjacent \(r,s\).
Its literal disjoint-support proof uses only that \(s\) is the
next physical row after \(r\), so applies to \((5,6)\) as well
as \((6,7)\). The common earliest \(E=0\), and the common
\(t=3/4\) stratum, are already excluded independently.

Use the live profile scale \(E/y\) on \(Q\), and scale the
ordinary moment input \(X-v\) by \(E\). The ordered-root gate
is the ordinary pivot polynomial
\(F=DN_s^2-SN_s D_s+T D_s^2\), of bidegree \((12,14)\).
In the two affine equations replace \(s\) by \(N_s/D_s\) by
cross multiplication, not by assuming any mixed slope live.
Remove only the known live factor \(y^3\) from each cleared
affine numerator and from \(B\). Their respective bidegrees
are \((33,32),(35,34),(33,32)\).

The three exact padded resultants from \(F\) have degrees
598, 632, 612 on the \(r\) axis and 606, 640, 612 on the
\(y\) axis. The common gcd on each axis has degree 510:
\[
\begin{aligned}
 & (r-1)^2(r-3/4)^{78}(r^2-8r/3+2)^{22}R_{89}^2R_{208},\\
 & (y-1)^2(y-3/4)^{78}y^{44}Y_{89}^2Y_{104}^2 .
\end{aligned}
\]
The \(r\) quadratic is positive, and \(r=1\), \(y=0,1\) are
forbidden clean coincidences. Direct specialization at
\(r=3/4\) gives common gcd exactly \((y-3/4)^6\), forbidden
on \(E\ne0\). The \(y=3/4\) box at other \(r\) is retained.

## 3. Every real candidate is excluded

At 768 directed bits the residual r catalog has 41 real roots
(17 and 24), and the y catalog 32 (17 and 14 plus \(3/4\)).
Of the 1312 prescribed pairs, the four exact equations strictly
reject 1271. Among the 24 remaining degree-208/104 pairs, 16
violate the paid \(f,p_0,g\) determinant with a strict sign,
and eight have three negative effective weights, impossible by
the [nine-coordinate form](../erk11-quadratic-s-eight-u-nine-live-closure/README.md).
Both real \(y\) roots without a matching real \(r\) in the
large factor are included in the complete first sieve.

The other 17 pairs are exact ordinary-pivot guards. Recompute
both degree-238 projections of the independent auxiliary pair
\((D,a_0T-a_1S)\) as in the [u=9 guard proof](../erk11-quadratic-s-eight-u-nine-live-closure/README.md).
The \(r,y\) degree-89 factors divide the corresponding exact
guard projections, and both eliminated leading coefficients
are coprime to the \(r\) factor. Thus finite guard roots exist.
The same exact preserved-degree modular Sylvester minor
witness at \((p,r_0)=(37,21)\), producing gcd \(y+32\), shows
the common finite solution is unique and hence real. Matching
over the entire 31-box opposite guard catalog identifies each
of the 17 guard solutions with the **same** isolated physical
\(y\) factor/root, excluding all by \(D=0\). This is exact
finite guard matching, not equality guessed from nearby roots.

Run `python replay.py` with FLINT 0.9.0, SymPy 1.14.0 and
assertions active, with the support and live-width folders as
siblings. Full direct resultants, real sieve and guard replay
ran in 80.0 seconds at peak 106132 KiB. Stock Lean verifies the
cleared determinant factor and actual second-root algebra.
