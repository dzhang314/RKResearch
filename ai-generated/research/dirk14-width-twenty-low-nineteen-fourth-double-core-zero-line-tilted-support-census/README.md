# A rank-one zero core at fifth rank three has at most four physical raws

**Necessary support census.** Let a real ordinary lower triangular
twenty-stage Runge–Kutta tableau have order fourteen, genuine
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})
             =(12,14,15,16,18,19,20),\qquad f_5=3.
\]
Let \(U\) be the maximal clock-invariant subspace of \(M_4\),
of dimension three, whose reflected-zero component \(U_0\)
is one-dimensional. Use grade rooted size minus one,
\(M_j=\operatorname{Ann}E_{13-j}\).
No \(U_0\subset M_3\) hypothesis is made. For a nonzero
\(u\in U_0\), the actual physical support \(I\) satisfies
\(2\le |I|\le4\). If \(|I|\le3\), the true \(E_5\) trace
on \(I\) is constant. If \(|I|=4\), the true \(E_4\)
trace has rank two, \(F_3\) is clock invariant,
and \(E_6\) adds one trace direction over \(E_5\).
There is no chronological or stage-count exclusion here.

## 1. The clock-nine trace census is exact

Use forward \(C\) and reflected \(Y=I-C\); reversing indices
does not affect the following coordinate pairings. The
[true reverse bands](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md#1-pay-the-actual-quotient-bands)
are \(M_{4+d}=U+\xi\mathcal P_d(Y)\), \(d=0,1,2\),
with at least four distinct effective head labels in the
actual \(U\)-quotient. For \(d=1,2\) the kernel of the clock
exit from \(M_{4+d}\) is \(M_{3+d}\): if the degree-\(d\)
projected multiplier times \(x\) again agrees with a
degree-at-most-\(d\) multiplier, their difference has
degree at most \(d+1\le3\) and vanishes at at least four
distinct head labels. Thus it is the zero polynomial,
forcing original degree at most \(d-1\).
This uses no head division at a selected physical row.
Taking annihilators in the two kernel equalities gives
\[
                    E_8=E_7+CE_7,\qquad E_9=E_8+CE_8 .
\]
The
[shared true forward bands](../dirk14-width-twenty-full-twelfth-low-eighteen-support-reduction/README.md#1-two-exact-reverse-flags)
for full \(E_{12}\) and \((e_6,e_7)=(12,14)\) give
\(E_7=E_6+CE_6,\ f_3=1,\ f_6=5,\ f_7=6\). We use
only their forward part before any \(e_{11}=18\) assumption.
Since \(I\) is a single forward clock-one support, it follows
that \(E_9|_I=E_6|_I\).

Every covector supported on \(I\) that annihilates \(E_9\)
is in \(M_4\), and its line is clock-invariant. The maximal
invariant \(U\) therefore contains it, and its clock is the
reflected zero, so it is in \(U_0\). Conversely \(u\) is such
a covector. Thus
\[
                         \dim(E_6|_I)=\dim(E_9|_I)=|I|-1 .
\tag{1}
\]
This counts actual raw coordinates, including unweighted
ones, rather than ordinary numerical pools. Since \(u\)
is nonzero and kills the unit, \(|I|\ge2\).

## 2. The true fourth and sixth directions price every local dimension

For \(f\in E_3\), the physical product \(u\odot f\) kills
\(E_6\) by the true \(3+6=9\) pairing with \(u\in M_4\).
It kills \(CE_6\) too because it is at clock one.
Consequently \(u\odot f\in M_6\). A clock-one vector of
\(M_6\) lies in \(U_0\): its degree-two projected multiplier
vanishes at the at least three other effective head labels.
Therefore \(u\odot f\) is proportional to \(u\), and
\(E_3|_I\) is constant on the full nonzero physical support.

At \(f_5=3\), the true strict gains from \(f_3=1\) give
\(f_4=2\). The
[shared forward two-detector arguments](../dirk14-width-twenty-full-twelfth-low-eighteen-live-and-scalar-fifth/README.md#1-two-different-moving-repeats-are-impossible)
use just these forward facts and give
\[
 F_5=F_4+CF_4,\qquad
 S_5=F_5+CF_5,\quad \dim S_5=4,\qquad
 F_6=S_5+\mathbb Rw .
\]
Specifically, invariant \(F_4\) would leave only one
projected fifth error, and invariant \(F_5\) would give
none on the one condition that the omitted input belong
to \(F_4\); both conflict with the same two actual
primitives \(x(x-a)(x-b)\mathcal P_1\).
No cyclic reverse support or \(e_{11}=18\) result of that
source is used. On \(I\), scalar powers are constant,
\(F_4\) adds at most one trace direction over \(F_3\),
and clock multiplication does not add a trace direction.
So \(E_5|_I=E_4|_I\) has rank at most two, and \(E_6\)
adds at most one. By (1), \(|I|\le4\).

For \(|I|=2\) or \(3\), every \(f\in E_4\) has constant
trace on \(I\). Indeed the signed raw moments
\(u^{\mathsf T}\mathbf1=u^{\mathsf T}f
=u^{\mathsf T}f^{\odot2}=0\) have grades \(0,4,8\le9\).
If the amplitudes were distinct the two- or three-point
Vandermonde would force the nonzero \(u_i\) to vanish.
If three raws have two amplitudes, the same first two
moments force zero \(u\)-sum for each amplitude,
and one class is a singleton with \(u_i\ne0\).
Thus all \(E_5\) values are constant there as well.
No \(u\in M_3\) or sign condition on these weights is used.

For \(|I|=4\), (1) and the trace bounds force equality
in both increments. Noninvariant \(F_3\) would have
\(F_4=F_3+CF_3\) at its true unit gain, keeping the
constant trace contrary to the now earned rank two.
Therefore \(F_3\) is invariant. More explicitly for
any nonconstant fourth trace, its physical values
are either four distinct amplitudes or two classes
of size two, each with zero \(u\)-sum. Three amplitudes
would by the same three signed moments force every
class sum zero, including a singleton. With two
amplitudes any singleton is excluded in the same way.
This is a necessary four-raw census only; neither
allocation is excluded by this lemma.
