# The first proper live receiver has four or five ghost predecessors

Use the real strictly explicit 25-stage order-sixteen paired invisible chart of the [both-endpoint quartic reduction](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-both-endpoint-low-degree/README.md). Thus the original forward grade-eight pure rank is nine, the first reverse seed is zero, the reverse grade-six rank is seven, the quadratic reverse seed has three physical pairs, and the original weighted grade-four pure space is precisely their signed span. There are six physical seed sites \(Q\), nine distinct silent singleton ghost sites \(G\), and ten distinct live nonseed sites including the literal origin and terminal. Write \(a,b\) for the first two physical proper live nonseed clocks, distinct from zero and one. Let \(n_a,n_b\) count the actual physical \(G\)-sites before these receivers.

**Theorem.** The degree-four residual with six or more physical ghosts before the first proper live receiver is impossible: \(n_a\le5\). This is a chronological exclusion in the both-endpoint moving chart, not its full exclusion.

**Independent timing lemma.** In the same chart, \(n_a\ge4\) and \(5\le n_b\le7\). The bounds use neither the Gröbner calculation nor the exclusion \(n_a\le5\).

The live and ghost roles, exact actual forward primitive budgets, and rank-one grade-eight read proportional to \(\beta(x)=xL'_8(x)\) on proper receivers are those of the [moving-grid and stopped-read theorems](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-radau-moving-exclusion/README.md). These read and budget arguments apply to either moving grid, without using the Radau grid equation. In the remaining both-endpoint chart the exact ghost model is \(\mathbf g_i=R(c_i)\) on \(G\), with \(\deg R=4\) by the separate lower-degree exclusion. The [active-pool theorem](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-moving-zero-pool/README.md) gives \(R(0)R(a)R(b)\ne0\). The true pure flags have \(V\), the literal three seed-fibre indicators, in \(F_4\), and
\[
   F_j=V+\mathbf g\,\mathbb R[X]_{\le j-4}(\mathbf c),\qquad 4\le j\le7.
\]
They vanish on all proper live nonseed receivers in these grades. The forward clock and unary advances raise grade by one.

## 1. The upper bound on the number of predecessors of the first receiver

Form the node vector
\[
  \mathbf w=R(\mathbf c)-\mathbf g-
        \sum_{\alpha}R(\alpha)\mathbf1_{Q_\alpha},
\]
where \(Q_\alpha\) ranges over the three physical seed fibres. It is identically zero on \(Q\cup G\). For a polynomial \(J\) divisible by \(X\), the genuine input \(J(C)\mathbf w\) also vanishes at the literal origin. If \(J\) kills all proper live predecessors of a chosen receiver, the actual \(A\)-advance there is zero by strictness. With \(I_J(x)=\int_0^x J(X)R(X)\,dX\), the discrepancy \(A J(C)\mathbf w-I_J(\mathbf c)\) is pure of grade at most \(\deg J+5\): the paid primitive error for \(JR\) supplies the scalar part, and the actual removed ghost and seed terms advance from their stated pure grades.

At the first proper receiver \(a\), \(J=X,X^2\) therefore give \(I_X(a)=I_{X^2}(a)=0\). The same two inputs are stopped at every earlier ghost. The pure grade-six and grade-seven descriptions give polynomials \(P_2,P_3\) of degrees at most two and three with
\[
 I_X-RP_2=I_{X^2}-RP_3=0
\]
when evaluated at each earlier ghost clock. These two equalities are only on those actual clocks.

The polynomial \(I_X-RP_2\) is not identically zero. Otherwise \(R\mid I_X\). At each complex root \(r\) of \(R\) of multiplicity \(k\), one has \(r\ne0\) and \(I_X'=XR\), so divisibility forces \(I_X\) to have multiplicity \(k+1\) there. Thus \(I_X/R\) would vanish at each such root as well as doubly at zero, impossible in degree two. This argument requires only \(R(0)\ne0\) and the existence of a complex root of the quartic.

If at least six ghosts precede \(a\), the nonzero polynomial \(I_X-RP_2\) of degree at most six is a constant times the monic nodal polynomial on any six of them. Since \(I_{X^2}-RP_3\) has degree at most seven and vanishes on those same six clocks, it is a linear polynomial times \(I_X-RP_2\). Subtracting gives the exact necessary divisibility
\[
          R\mid I_{X^2}-(mX+n)I_X
\]
for real \(m,n\).

Scale \(X=aZ\) and make the new quartic \(r(Z)\) monic. The two stopped integrals say \(\int_0^1 Zr=\int_0^1 Z^2r=0\), with \(r(0)r(1)\ne0\). The divisibility now reads \(r\mid I_2-(m'Z+n')I_1\), where \(I_j(z)=\int_0^z Z^j r(Z)\,dZ\); no numerical order on the real clocks was used. The exact rational replay takes the four remainder coefficients of this divisibility, computes a Gröbner basis over \(\mathbb Q\), and verifies that their common zero set projects to just these six pairs of quartic coefficients \((r_2,r_3)\):
\[
 (5/3,-20/9),\ (15/7,-5/2),\ (20/7,-20/7),\
 (15/14,-15/8),\ (10/7,-15/7),\ (10/21,-10/7).
\]
The two stopped moments determine \(r_0,r_1\). Five pairs give \(r(0)r(1)=0\); up to scale the one left is
\[
           r(Z)=126Z^4-280Z^3+210Z^2-60Z+5 .
\]
In particular \(\int_0^1 Z^3r(Z)\,dZ=0\).

At the second proper receiver \(b\), the mask \(X(X-a)\) stops in grade seven. Let \(s=b/a\), distinct from zero and one. The corresponding normalized stop is \(\int_0^s Z(Z-1)r(Z)\,dZ=0\). The single mask \(X(X-a)(X-b)\) stops at both \(a\) and \(b\) in grade eight. The ratios of its integrals to the nonzero \(\beta\)-values agree. Its integral at \(a\) is zero by the three displayed unit-interval moments, so its integral at \(b\) is zero too. Equivalently \(\int_0^s Z(Z-1)(Z-s)r(Z)\,dZ=0\). The exact gcd of these two polynomial stops is \(s^2(s-1)^2\) up to a nonzero factor, checked in the replay. This contradicts the distinct nonzero proper clocks and proves \(n_a\le5\).

## 2. Remaining physical timing bounds

At a proper live receiver, every row restriction to its earlier ghosts annihilates the three sampled columns \(g_i c_i^j\), \(j=0,1,2\): \(A(C^j\mathbf g)\) is pure of grade at most seven. Every \(A\mathbf1_{Q_\alpha}\) also has zero read there by the same pure flag. Consequently scalar inputs vanishing at the relevant earlier live nonseed clocks can be tested directly against the row restriction to ghosts. At \(a\), the input \(X\) has integral \(a^2/2\ne0\), so the row restriction is nonzero. With three or fewer distinct ghost sites, Vandermonde and nonvanishing \(g_i\) would make it zero. Hence \(n_a\ge4\).

Extend both proper row restrictions at \(a,b\) to the common list of all ghosts before \(b\), padding zeros at sites later than \(a\) for its row. Both annihilate the same three independent \(g_i c_i^j\) columns. They are independent by their evaluations on the two scalar polynomials \(P=X(X-a)^2\) and \(XP\). Their degrees are at most four; they vanish at the origin and \(a\), and the seed indicators remove any seed contributions. The original primitive laws therefore give the two rows
\[
 \left(\int_0^q P(X)\,dX,\ \int_0^q XP(X)\,dX\right),\qquad q=a,b .
\]
The first integral is strictly positive for every \(q\ne0\), accounting for orientation if \(q<0\). The quotient of the second by the first is strictly increasing in \(q\): it is the mean of \(X\) against the strictly positive almost-everywhere weight \(|P(X)|\) on the interval between 0 and \(q\). On each side, extending the interval away from zero adds mass beyond its previous endpoint; across zero the means have opposite signs. Accordingly the two rows are independent and a kernel of dimension \(n_b-3\) contains both, so \(n_b\ge5\).

For the upper bound, use \(J=X(X-a)\). The same input stops at every ghost before \(b\); its pure grade-seven error gives a polynomial \(S\) of degree at most three such that \(I_J-RS\) vanishes on them. With at least eight ghosts it would vanish identically, since its degree is at most seven. But \(I_J\) has double zeros at 0 and \(a\): \(I_J(0)=0\), \(I_J(a)=I_{X^2}(a)-aI_X(a)=0\), and \(I_J'=JR\) vanishes at both. Since \(R(0)R(a)\ne0\), the asserted quotient \(S\) would have two distinct double roots, impossible in degree three unless zero. The primitive \(I_J\) is not zero. Thus \(n_b\le7\).

The Gröbner calculation and last gcd are exact rational arithmetic, not a Lean formalization.
