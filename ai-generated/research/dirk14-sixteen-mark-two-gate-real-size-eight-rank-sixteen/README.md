# Two compatibility conditions simultaneously attained on sixteen individually marked sites

There is an actual real twenty-stage DIRK tableau of order exactly twelve with the following added properties: its through-eight weight-vector space has dimension sixteen, all four rows \(\mathbf b^\top\operatorname{diag}(\mathbf f)C^j\) for \(0\le j\le3\) vanish on that space, and both order-thirteen adjoint identities on the last four coordinates are realized by quadratic rather than cubic marked rows. These properties were not available on the previous fixed scalar geometry. The table is given by `realization.tableau()`; its first five objects are \(\mathbf c,\mathbf b,\mathbf f,\mathbf h,A\). It does **not** improve an unrestricted stage bound.

## Preserve the small trees while changing the quadrature

Use the [sixteen-mark inlet and quadrature](../dirk14-single-defect-sixteen-mark-real-order-twelve/README.md), retaining its first six normalized rows, stage-seven clock and mark, stage-eight clock and choice of the square root, stage-nine clock, overall scale, and measured sites. Vary \(\kappa\) and \([x^4]L\). The seven prescribed marks still determine \(F,L,S,G\) by the same quadrature identities, including a changed mark at nine and at the terminal point 1. The nine free roots of \(G\), in increasing order, are numbered 0 through 8. Insert them after stage nine in the order 3,8,0,1,4,7, **measured**,5,6,2; the terminal stage remains at 1. This ordering is fixed, not selected from an interval after solving.

For all admissible values of the two controls the same partial-fractions computation gives scalar quadrature through thirteen, and cancellation of \(\sum b_i f_i^k c_i^j\) up to \(j=10,7,2\) for \(k=1,2,3\). The earlier six-, seven-, eight- and nine-input causal fits are retained. In particular the actual spaces through sizes six and seven are still \(P_5+fP_1+\langle h\rangle\) and \(P_6+fP_3+\langle h\rangle\), where \(P_k\) is evaluation of scalar polynomials of degree at most \(k\) at the physical clocks.

## The forward condition: fit three actual extensions simultaneously

At size seven there are three independent inputs that vanish on the first nine coordinates. Denote their polynomial and marked parts by
\[
 Q_j(x)\coloneqq(x-s)x^j,\qquad
 P_j(x)\coloneqq x(x-s)V_j(x),\qquad
 E_j\coloneqq P_j(\mathbf c)+\mathbf f\odot Q_j(\mathbf c)+a_j\mathbf h,\qquad 0\le j\le2 .
 \tag{1}
\]
Interpolate \(V_j\in P_4\) at the five old marked clocks \(t\ne s\) by \(V_j(t)=-f(t)t^j/t\); \(a_j\) fits the dead second stage. The six old marks and both other old measured stages then vanish identically in (1). The final twelve-by-twelve prefix input minor is nonzero, so these are the three missing directions after the first nine.

Put \(Jp(x)=\int_0^xp(t)\,dt\). For each \(W_j=AE_j\) require
\[
 \sum_i b_i c_i^k (W_j)_i = \int_0^1 x^k JP_j(x)\,dx\quad(0\le k\le5),
 \qquad
 \sum_i b_if_i c_i^k (W_j)_i=0\quad(0\le k\le3).
 \tag{2}
\]
Set \((W_j)_{10}=0\) in addition to the nine old zeros. The ten moment rows in (2) on stages 11–20 give a nonsingular square system, so there is a unique \(W_j\) of this form. Stage eleven, however, has only two allowed input triples, \(E^{(10)}\) and \(E^{(11)}\), where \(E^{(i)}=((E_j)_i)_j\). For causality the three outputs \(((W_j)_{11})_j\) must lie in their span.

To impose precisely this condition, find \(L_p\) monic of degree five and \(L_q\) of degree at most three such that \(L_p(c_i)+f_iL_q(c_i)=0\) on stages 12–20. The nine-by-nine interpolation is nonsingular. Applying (2) to these polynomials shows that the desired output triple at 11 is a nonzero common multiple of \((\int L_p JP_j)_j\). The common scalar divisor \(b_{11}(L_p(c_{11})+f_{11}L_q(c_{11}))\) is nonzero by the corresponding ten-row minor. Thus the first compatibility equation is
\[
 \det\big(E^{(10)},E^{(11)},(\textstyle\int_0^1L_p JP_j)_j\big)=0 .
 \tag{3}
\]
The first two rows are independent (the row-fit minor at stage eleven is nonsingular). After stage eleven all three input triples are available. Lower-triangular solves using 10,11,12 inputs now realize (1)–(2) by actual physical rows.

## The backward condition: shorten the two complete adjoint rows

Write \(Y=I-C,\ \ell^\top=\mathbf b^\top\mathrm{diag}(\mathbf f)\), and \(d_j=\mathbf b^\top Y^j A-\mathbf b^\top Y^{j+1}/(j+1)\). As before, solve the scalar adjoints \(d_0=d_1=0\) and \(d_2=\gamma\ell^\top Y\) on the last two and last three rows. For order-thirteen work, require now
\[
       d_3,\quad \ell^\top YA\ \in\operatorname{span}\{\ell^\top Y,\ell^\top Y^2\}.
 \tag{4}
\]
Quadratic fits are determined at stages 18 and 19; stage twenty has \(Y_{20}=0\). Causality at stage 17 leaves a fifth scalar equation on four upper-triangular coefficients. Here are its inputs explicitly. Use backward abscissae \(y_i=1-c_i\) and marks \(z_i=f_i\) on the final four physical sites; the index below runs from 1 through 4 with \(y_4=0\). From column three \(\gamma=y_3^2/(6z_3)\). For columns two and three the scalar adjoint equations fix the causal weights on that column and all later rows: their first three targets are \(y,y^2/2,y^3/3+\gamma zy\), using only the first two targets at column three. Write the two residuals on \(y^3,zy\), respectively, in the forms \(zy(a+by),zy(c+dy)\) at those two columns. The five required evaluations at the first column are therefore
\[
 y,\ y^2/2,\ y^3/3+\gamma zy,\ y^4/4+zy(a+by),\ zy(c+dy).
 \tag{5}
\]
The second compatibility equation says that this five-vector belongs to the span of the four terminal evaluations of \(1,y,y^2,y^3,zy\). Its four-by-four scalar Vandermonde minor is invertible. This is the literal physical constraint; no unspecialized order-thirteen claim is assumed. Once (5) holds the two fitted rows can be imposed globally by the five-by-five terminal solve while preserving the preceding three scalar rows.

## Prove real existence and ordinary order

The eleven unknowns are \(1000\kappa,\ [x^4]L/10000\) and the nine free marked roots. The equations are the nine normalized degree-nine cofactor evaluations, (3), and the Schur-complement form of (5). The explicit real center and the differentiable formulas are in `new_geometry.py`. On the closed product interval of radius \(10^{-110}\), the preconditioned fixed-point map has center displacement \(<7.33\cdot10^{-241}\) and infinity-norm derivative \(<8.71\cdot10^{-69}\); every division and square root is checked on that box. Its Newton preconditioner is represented by a nonsingular real matrix (the center Jacobian determinant is between \(1.94\cdot10^{-16}\) and \(1.95\cdot10^{-16}\)). The contraction theorem gives an exact real zero, not just small numerical residuals. The seven prescribed and nine free roots are distinct, hence account for all sixteen simple roots. The controls at this solution are \(\kappa\in(.00187180,.00187182)\) and \([x^4]L\in(5024.46,5024.47)\). There are thirteen positive and six negative weights; all sixteen individual marked weights are nonzero.

The low action \(A|_{V_7}\) is unchanged by the three sets of terminal adjoint corrections. For \(E_j\) this is (2), after expanding powers of \(Y\) and integrating by parts: the target for \(d_i\) on \(E_j\) is zero, and the marked rows applied to \(E_j\) and \(AE_j\) vanish. For the nine older inputs the scalar part of the primitive is again fixed and the error has the form \(fP_3+h\); the same assertion follows from the scalar and marked moments above. Consequently each right-hand side of the correction annihilates the twelve inputs. Invertibility of the corresponding terminal solves preserves their complete images. In particular \(d_4,d_5,\ell^\top A,\ell^\top Y^2A,\ell^\top Y^3A\) all annihilate \(V_7\), without a further correction. The hypotheses of the predecessor's ordinary-order-twelve product/extension induction are therefore all established, with the two shorter rows (4) replacing two cubics. That proof gives equality of all order conditions; enclosure of zero alone is not the argument.

The through-eight space contains \(P_7+fP_4+\langle h,W_0,W_1\rangle\). The first-sixteen-coordinate determinant for these 16 columns is nonzero. Conversely \(\ell^\top C^j\), \(0\le j\le3\), annihilate \(V_8\): for extensions of \(V_7\) this follows from (2) and the known nine actions; all other products at this grade are scalar polynomials through degree seven, plus \(fP_4+h\). The four rows are independent by distinct marked clocks. Thus \(\dim V_8=16\) exactly.

Run `python -B replay.py` with python-flint, alongside the hash-pinned predecessor (or set `RK_RESEARCH_DIR` to their common parent). All 7,813 literal original trees through twelve have absolute defect enclosures below \(2.41\cdot10^{-53}\). A tree of size thirteen, with children the three-leaf and seven-leaf stars, has positive defect in \((.0000283101,.0000283102)\). As a diagnostic, the last eight rows and first sixteen columns give nonsingular minors for the simultaneous next correction to \(d_4,\ell^\top A,\ell^\top Y^2 A\) on \(V_8\) preserving the five complete previous rows. Six forbidden upper-triangular entries in this *particular* linear correction are separated from zero. This does not exclude other tableaux or establish order thirteen. No Lean-native claim is made.
