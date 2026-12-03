# A 19-stage order-eleven ERK method satisfying the order-twelve direct moment conditions of the earlier-contact construction

This is an actual real algebraic, strictly explicit 19-stage method of exact ordinary order **eleven**, not twelve. In contrast with simply changing the seven later stages on a fixed bank, the [twelve original earlier stages](../erk12-f12-bad-x-regular-moving-high-head/) already satisfy all five cubic shape equations needed here at order twelve. The new method satisfies the four direct marked conditions on each lower primitive, the three on the upper primitive, and the four on the original scalar polynomial \(K_6\). The order-eleven chronological equations also hold on its literal matrix. One specific reverse condition that would be required at order twelve fails. The construction does not improve a sharp stage bound.

## Six real clock nodes without a degree-six root solve

Retain the earlier bank's \(V,\mathcal D,T=1-X\) and \(x\). For \(U=(1-\beta)XV+\alpha V-5\beta\mathcal DV\), set \(\alpha=-3/10,\ \beta=5/12\). Because \(V\) is monic cubic and \(\mathcal DV\) has leading coefficient \(-1/5\), \(U\) is monic quartic. Both lower primitives divided by \(X\) annihilate \(U,V,TV\); \(U_5\) does too. The upper primitive divided by \(X\) annihilates \(V\).

Parameterize the raw nodal polynomial by
\[
 R_6(X)\coloneqq (X^2+mX+n)U(X)-(sX+t)V(X).
 \tag{1}
\]
Prescribe four roots: \(x,w_1,w_2,81/100\). These give four **linear** equations in \(m,n,s,t\). After their solution the remaining quotient is a monic quadratic, with strictly positive discriminant at the chosen point. Denote its two roots by \(r_-<r_+\). The later seven clocks in physical order are
\[
 (w_2,\ r_-,\ 81/100,\ r_+,\ x,\ w_1,\ 1).
 \tag{2}
\]
In particular the new stage at \(x\) is stage 17, not a fold of stage 10. The two free clocks are approximately \(w_1=0.5267710026810262,\ w_2=1.034939771642622\). The two other quadratic roots are approximately \(0.238250047454,1.13551948715\). Negative ordinary weights and clocks outside the unit interval are allowed.

With \(a=t/s,\ k=n+a(a-m)\), write
\[
 Q_5\coloneqq (X+m-a)U-sV,\qquad R_6=(X+a)Q_5+kU .
 \tag{3}
\]
The original first-adjoint shape at the raw clocks is \(TQ_5\); it is nonzero at each of the six nonterminal clocks. Normalize it to a vector \(\mathbf e\) by imposing \(e_5=-T_5^2/2\) (raw indices start at zero). Its normalization is not assumed to be a free physical coefficient.

## The direct marked conditions are exact to the indicated degree

Use the degree-eleven cardinal quadrature at the twelve distinct scalar sites. Split the common weight at \(x\) into raw weight \(-1\) and the corresponding pooled weight plus one at the original stage; all twelve scalar weights are nonzero and the original part is positive. All seven actual raw weights \(\lambda_i\) are nonzero. The normalized degree-twelve quadrature error is \(\epsilon=r_x(R_6)\), where \(r_x(F)=\langle U_5/(X-x),F\rangle\). This follows by applying the integral to the actual degree-twelve nodal polynomial; it uses the contact at \(x\), not the last old clock \(h\).

The old equation \((\mathcal DV)(x)r_x(V)=V(x)r_x(\mathcal DV)\), together with \(\langle U_5,V\rangle=0\), implies the same relation for \(U,V\) in place of \(\mathcal DV,V\). Since \(\langle U_5,U\rangle=0\), (3) gives \(Q_5(x)r_x(U)=U(x)r_x(Q_5)\). Here \(U(x)\ne0\) and \(R_6(x)=0\). Thus
\[
           \epsilon=r_x(R_6)=\langle U_5,Q_5\rangle .
 \tag{4}
\]
All four original scalar equations \(\sum_i\lambda_i e_i c_i^j K_6(c_i)=0\), \(0\le j\le3\), follow by reducing \(X^jQ_5\) modulo \(R_6\): after removing the degree-five coefficient, the three remaining polynomials span \(U,V,XV\). This last reduction uses (3) and \(s,k\ne0\), not an assumed higher moment.

For each of the two original lower primitives \(L\) and the one upper primitive \(L\), let \(W_i(L)\) denote its actual actuator value. With \(R_7=(X-1)R_6\) and \(\kappa_i\) the seven cardinal polynomials, define them by
\[
 \lambda_i W_i(L)\coloneqq
     \int_0^1\kappa_i(X)L(X)\,dX+
                \frac{A_L+B_Lc_i}{R_7'(c_i)} .
 \tag{5}
\]
For a lower primitive take \(B_L=0\); for the upper take \(B_L=\langle L/X,U\rangle\). In all three cases take \(A_L=\langle L/X,Q_5\rangle+(1-\sum_i c_i-[X^4]Q_5)B_L\). The cardinal top-coefficient identity in (5) preserves the individual primitive moments through degree five for the lower and through four for the upper. After multiplying (5) by \(e_i c_i^j\) and summing over the seven actual coordinates, the same reductions as in (4) leave the three lower tests \(U,V,XV\); for the upper one, removal of degrees five and four leaves \(V\). Hence the first four direct sums vanish for both lower primitives and the first three vanish for the upper one. The replay tests each of these original sums again without polynomial reduction.

## Restoring the chronological equations and checking actual order

Let \(M_{ji}=\lambda_j N_{ji}/\lambda_i\) be the normalized strictly lower triangular block for the seven raw stages. The [order-eleven marked-root argument](../erk12-f12-bad-x-order11-cubic-gate/) only needs the direct marks through the third lower and the second upper. Its chronological conditions, however, do not follow from (1)–(5). To impose them, solve the actual equations
\[
  TM=T^2/2+\mathbf e^\mathsf T,\quad
  T^2 M=T^3/3+\mathbf e^\mathsf T A_1,\quad
  \mathbf e^\mathsf T M=\mathbf e^\mathsf T B_1 .
 \tag{6}
\]
Here \(T^j\) in a row position denotes the row of clock powers and \(A_1,B_1\) act by pointwise multiplication by affine polynomials in \(T\). The final two nonterminal columns determine these affine functions. At column 3 there are only two off-terminal receivers. Use the first two equations of (6) and retain the third equation as the first unscaled residual. Column 2 uses three receivers and satisfies all three equations.

The two conditions each on the original scalar and lower primitive vectors, namely that \(d_3\) and the clock-marked first adjoint followed by \(N\) annihilate them, specify their first two column values. Column 1 has four off-terminal receivers: solve four equations and retain the fifth (the second unscaled residual). Column 0 solves all five. Finally the terminal taps make the column sums equal \(T_i\), i.e. \(d_0=0\). All pivots and the rank-two scalar/primitive minor are checked to be nonzero. The second lower primitive is covered because on the nonterminal sites the weighted \(X B_4\) correction and the weighted \(K_6\) column agree: the six rows \(T,\ldots,T^5,\mathbf e^\mathsf T\) are independent by the true sixth adjoint degree, and both columns have identical evaluations on these six rows.

**raw_bound.py** proves the two residuals vanish for an actual \((w_1,w_2)\). It treats the previously certified old-bank box as interval input to an independent fixed-preconditioner contraction at radius \(10^{-56}\); the center displacement is less than \(5.08\cdot10^{-69}\), and the derivative norm is less than \(9.88\cdot10^{-32}\). The raw square root, true chronological solves, and all relevant denominators are enclosed on this box. Thus this is an actual real algebraic continuation of the certified old bank, not a mesh for a single rounded sample.

**tableau.py** appends the literal rows
\[
 A_{12+i,j}=\int_0^{c_i}D_j
       -\sum_{k<i}N_{ik}D_j(c_k)
       +\sum_{\alpha}\bigl(W_i(L_\alpha)-L_\alpha(c_i)\bigr)
                                (\mathbf q_\alpha)_j
 \tag{7}
\]
in old columns (raw bookkeeping here uses zero-based row indices); the raw columns are \(N_{ik}\), \(k<i\). The results are nineteen distinct strictly explicit rows with their stated abscissae, including nonzero incoming and outgoing coefficients on the raw copy of \(x\). Equation (6), the two row conditions at size seven, the original lower and upper moment budgets, and the actual direct marked sums above give order eleven by the cited argument; no equality is inferred solely from an interval containing zero. As an independent original-equation check, **trees.py** enumerates by leaf grafting and by child multisets. Both methods agree on the 3,047 trees through eleven and separate 2,551 of the 4,766 order-twelve conditions from zero. The size-twelve chain already fails, with defect about \(9.37708985053\cdot10^{-8}\).

The physical obstruction is visible before that final enumeration: let \((d_3)_i=\sum_j\lambda_j T_j^3 N_{ji}-\lambda_i T_i^4/4\). Its ratio to \(\lambda_i e_i\) on the first four raw sites has third divided difference in \((1.17,1.19)\). The [original order-twelve reverse conditions](../erk12-f12-cubic-adjoint-reverse-band-cap/) require this ratio to be quadratic. This test concerns this witness alone; the remaining free raw and old parameters have not been excluded.

## Replay

With Python 3, python-flint, and RK_RESEARCH_DIR pointing to the canonical research directory:

    set -euo pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B raw_bound.py | cmp - bounds.log
    python3 -B tableau.py | cmp - physical.log
    python3 -B trees.py | cmp - trees.log
