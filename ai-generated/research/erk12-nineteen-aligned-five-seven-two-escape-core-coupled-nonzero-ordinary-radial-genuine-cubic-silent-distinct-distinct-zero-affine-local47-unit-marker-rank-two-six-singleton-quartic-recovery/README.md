# Recover the true singleton quartic with six older singleton reads

**Proposition.** Retain the paid real regular nineteen-stage zero-affine \(F\) chart at a place over \(47\). Assume unit \(t\), integral \(r\), the unit marker remainder, and residue rank two of the common integer \(4\times3\) matrix \(M\). Given the actual integral old singleton data specified below, a unit \(4\times4\) minor of a six-row linear system recovers the original common-scaled \(H,I\) integrally without an old five-column calibration or any eleventh/twelfth construction. If the true ordinary square coefficients are integral and the resulting cleared numerator has nonzero reduction, this recovers the primitive **homogeneous** quartic of the four genuine new singletons, including possible poles. The six rows include two pairs of *remainder coefficients*, not four chosen roots. Failures of the listed tests are not exclusions unless an inconsistent test follows a unit recovery. Source only; no new residue calculation or stage bound is asserted.

## 1. What the common integer matrix determines exactly

Let \(K=\mathbb Q(t,r)\) at an actual point and \(\mathcal O\) its valuation ring, and put \(Z=tX\). Use the original Cramer pair \(H,I\) in the [whole-middle zero-affine theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-prefix-gate/README.md#2-the-zero-affine-branch-has-three-doubles-and-an-early-rank-test). The [exact paid matrix construction](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md#1-construct-the-integer-polynomial-tests-only-on-the-paid-subchart) and [common integer normalization](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-flat-jets/README.md#1-integer-normalization-and-its-limits) give a single nonzero scalar \(\omega\in K\) such that the columns of \(M\) are the nonconstant coefficients of \(L^*,ZL^*,Z^2L^*\), all taken modulo the same fixed monic \(D=D_5/132\), with
\[
 L^*=(Z-2t)\,\omega H(Z/t)T_0^{-1}\pmod D,\qquad
 T_0(Z)=(Z-1)\Psi(Z).
\]
Here the \(D_g\) last-column scale, the exact common entry clearing, the exact common polynomial factor, and integer normalization have already entered the same scalar. The matrices are in the original coefficient bases \(1,Z,Z^2\) and \(Z,Z^2,Z^3,Z^4\), with no separate scaling of rows or columns. The pair to recover is \((H^*,I^*)=(\omega H,\omega I)\), not an independently primitive \(I\).

Write \(D=Z^5+\sum_{j=0}^4d_j Z^j\) and \(L^*=\sum_{j=0}^4 l_j Z^j\), with row index \(j=1,\ldots,4\) and column indices \(0,1,2\). Then
\[
       l_j=M_{j,0}\quad(1\le j\le4),\qquad
       l_0=M_{1,1}+d_1 M_{4,0}.
\]
The last formula is the coefficient of \(Z\) in \(ZL^*\) after substituting \(Z^5=-\sum_{j=0}^4d_jZ^j\). Thus \(L^*\) is integral and is obtained directly from \(M\) with no evaluated old denominator. On the [unit-marker chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-finite-distinct-symmetric-reverse-gate/README.md#1-inverse-cubic-exact-filled-division-and-nonzero-reflected-residues), \(D(2t)\) is a unit: the actual integral inverse cubic contains the true filled factor and its reduction is a unit modulo \(\bar D\). It follows that
\[
       R_*(Z)=(L^*T_0)(Z-2t)^{-1}\pmod D
\]
is integral and is exactly the remainder of \(H^*(Z/t)\). For a direct inverse, take \(-[(D(Z)-D(2t))/(Z-2t)]/D(2t)\) in the monic quintic algebra. The fixed polynomial \(T_0\) and the given inverse of it modulo \(D\) are integral at \(47\). The extraction of \(L^*\) is injective, including after reduction, so rank two ensures \(R_*\) is primitive; no primitive rescaling of just \(R_*\) is used. Since the true \(\deg H\le5\), there is exactly one missing coefficient \(h\in K\):
\[
       H^*(X)=R_*(tX)+hD(tX),\qquad
       I^*(X)=i_0+i_1X+i_2X^2.
\]
Rank two by itself did not compute \(h\) or any coefficient of \(I^*\): adding a multiple of \(D(tX)\) to \(H^*\) and changing \(I^*\) does not change the matrix reads.

## 2. Six exact older reads and their valuation guards

The true zero-affine relation is \(IuV-Hu=0\) on the whole middle band. The six older singleton labels are the literal \(X=1\), the two roots of the true monic harmonic \(Q\), the two roots of the true monic old late \(\mathcal T\), and the actual tenth \(X_{10}\). They are all distinct and disjoint from the true double hull \(u\) by the pinned whole-middle proof. Therefore \(H^*(X)=V_X I^*(X)\) at each of those actual singleton rows. This is unchanged by the common \(\omega\); it is not a new fit of either Cramer polynomial.

Define the row and right side
\[
  \mathsf b(X,V)=(D(tX),-V,-XV,-X^2V),\qquad d(X)=-R_*(tX).
\]
For the literal at \(X=1\), use \(V=1\). For the tenth, insert the true \(X_{10}\) and its genuine \(V_{10}\). For each of \(Q,\mathcal T\), reduce every row entry **and** the right side modulo that monic quadratic after inserting its true head model. Take each pair of coefficient rows in the order \(1,X\). The two roots are genuinely distinct in characteristic zero, so a polynomial vanishes at both if and only if its remainder vanishes. Thus these are six exact linear equations in \((h,i_0,i_1,i_2)\). No inversion of a numerical difference of roots is used in the residue construction. Even if two old roots collide in residue, monic remainder and reduction commute with the coefficient read.

The following are sufficient ingress checks, not consequences of rank two. Each can instead be replaced by an independently proved integral evaluation of the **same true** quantity:
* \(Q,\mathcal T\) are monic with integral coefficients (their original coefficient formulas are in the [generic rational construction](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/README.md)). Their two true harmonic heads equal \(f=X^2(2-X)\).
* The late model uses the [true safe second secant](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection/README.md#1-work-over-the-curve-without-choosing-an-order-for-either-old-pair), \(V_{\mathcal T}=f+X(X-1)Q/(\zeta(X-2)+\gamma/4)\bmod \mathcal T\), with that linear denominator integral and a unit in the residue quotient. The check is a norm, or a gcd with the reduced monic \(\mathcal T\); it is not a check of the possibly vanishing original \(D\) at a late label. It suffices to evaluate the two coefficients of the true remainder integrally by this rule.
* Use the [paid original tenth reconstruction](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md#1-construct-the-integer-polynomial-tests-only-on-the-paid-subchart): the true \(X_{10}=-j_0/j_1\) and \(V_{10}=H_g(X_{10})/D_g(X_{10})\). A sufficient residue implementation checks that both affine remainder coefficients can be evaluated integrally, \(j_1\) is a unit, and the genuine old \(H_g,D_g\) can be evaluated integrally with \(D_g(X_{10})\) a unit. A nonzero exact denominator need not be a unit.

With these checks all entries of the six-row system are integral. If any four rows have unit determinant, the unique solution of those four equations over \(K\) is the actual tuple \((h,i_0,i_1,i_2)\) by existence of the original equations and invertibility. The inverse has integral entries, so this same tuple is integral and reduces to the solved residue system. In particular its scale is \(\omega\) for **both** polynomials: the constant \(R_*\) in the right side retained the original \(M\) scale before any row selection. The other two rows must then agree in residue. If there is no unit minor, the true tuple may contain poles; neither reduced consistency nor inconsistency alone from that singular system gives this recovery.

## 3. Exact old deflation and primitive projective output

Take the genuine ordinary square \(V^2=\mathcal S V+qP\), with \(\mathcal S=\mathcal R-qm\), in the original normalization. The canonical rational formulas are \(\mathcal R=\texttt{rr}\), \(q=\texttt{qq}\), and \(m\) in the pinned generic construction. For this check separately pay integral coefficients of \(\mathcal S,q\); \(P=-4D_5(tX)/(3D_5(2t))\) is already integral by the filled-unit guard. Form
\[
  N(X)=H^*(X)^2-\mathcal S(X)H^*(X)I^*(X)-q(X)P(X)I^*(X)^2,\qquad
  O(X)=(X-1)Q(X)\mathcal T(X)(X-X_{10}).
\]
The degree cap is \(10\): \(\deg H^*\le5,\deg I^*\le2,\deg\mathcal S\le3,\deg q\le1,\deg P=5\). At every old singleton the true head equation and true square give \(N=0\) without dividing by \(I^*\). The six distinct true clocks give exact monic division \(N=O U_s\), with \(U_s\) the scalar-normalized true four-singleton quartic by the original paid hull factorization, since using the same \(\omega\) for \(H^*,I^*\) multiplies the whole square by \(\omega^2\). The roots of \(U_s\) are simple and distinct in characteristic zero; a separator or a unit leading coefficient is not required in residue. Integral monic division gives \(U_s\) integral. Because \(\bar O\) is monic, \(\bar U_s\ne0\) exactly when \(\bar N\ne0\).

If \(\bar N\ne0\), the primitive homogeneous quartic in the reflected coordinate \(z=1-tX\) is represented, up to an integral unit, by
\[
          Q_{\mathrm{sing}}(A,B)=B^4 U_s((B-A)/(tB)).
\]
This is the degree-four homogeneous polynomial formed by clearing powers of \(B\) term by term. The linear homogeneous change of variables has unit determinant because \(t\) is a unit, so its reduction is nonzero. A reduced degree drop at \(B=1\) is allowed: it indicates one or more true roots above infinity and does not give a smaller true quartic. This is suitable for a projective singleton test without any actual pole reduction. If \(\bar N=0\) the actual quartic is not zero, but an additional true common scale is necessary to recover its primitive reduction; neither \(M\) nor this gate supplies that scale.

**Failure boundaries.** Off-filled unit-marker, rank two, the specified actual old integrality, a unit \(4\times4\) minor, integral true square coefficients, and a nonzero reduced numerator are separate requirements. Once they hold, all coefficients of the projective singleton quartic are available without choosing old roots, new roots, or a physical late order. Unpaid old inverses, no unit minor, or a zero reduced square remain open, not points to discard. A nonzero remainder or inconsistent extra row is contradictory only after its actual antecedents have been paid. No residue fibre has been run here; the unrestricted real interval is still **19–20**.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
