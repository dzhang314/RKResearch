# Eleven physical primitive stages and the entire size-eight space of dimension fourteen

There is a real twenty-stage DIRK tableau of ordinary order exactly twelve for which **all three required size-seven inputs have the simple prescribed size-eight images on every physical stage**. Its full space of stage weight vectors through size eight has dimension fourteen, rather than sixteen in the [previous two-gate construction](../dirk14-sixteen-mark-two-gate-real-size-eight-rank-sixteen/README.md). The additional annihilator from the earlier [fixed-geometry argument](../dirk14-sixteen-mark-thirteenth-order-fixed-geometry-exclusion/README.md) now genuinely annihilates this whole size-eight space. We do not assert that it annihilates the whole size-nine space. There is no improved order-fourteen stage bound here.

## Fit the two physical rows on which causality limits the primitive

Use the five marked clocks distinct from \(s\) and the three scalar/marked input pairs of the [tenth-stage construction](../dirk14-spectral-real-tenth-primitive-stage/README.md). Write \(\mathbf E_j\) for the input with scalar polynomial \(P_j=X(X-s)V_j\), marked coefficient \((X-s)X^j\), and a multiple of the singleton \(\mathbf h\) to cancel the second coordinate, for \(j=0,1,2\). They vanish on the first nine physical stages. Their desired extensions are
\[
 (\mathbf W_j)_i\coloneqq \widehat P_j(c_i)+f_i B_j(c_i)+a_j h_i,\qquad
 \widehat P_j\coloneqq JP_j-\chi JP_j(s),                       \tag{1}
\]
where \(B_j\) cancels the values at all six early measured nonzero marks, and \(a_j\) cancels coordinate two. The five-site spectral identity \(\nu K_s=\alpha\nu+\beta\nu X\) makes all three \(B_j\) quartic instead of quintic. A useful feature of (1) is that \(\widehat P_j\) has the same first six scalar moments as \(JP_j\), and degree at most seven.

On stages ten and eleven let \(E_i=((\mathbf E_j)_i)_{j=0}^2\) and \(W_i=((\mathbf W_j)_i)_{j=0}^2\). A genuine lower-triangular extension must satisfy
\[
              W_{10}\in\operatorname{span}(E_{10}),\qquad
              \det(E_{10},E_{11},W_{11})=0 .                       \tag{2}
\]
The rank conditions on the inputs are checked, not assumed. Allow \(\beta\) and the next clock \(z\) to vary in addition to \(\alpha,c_{10},t\). Impose the first two projected minors and the tenth quadratic mark from the tenth-stage proof. Choose the third measured root near .785166 and the positive-square-root terminal branch. Fit \(F,L\) using the six old, terminal, and tenth marks; then impose
\[
 \left(\frac{F(z)}{L(z)}\right)^2+
 S(z)\frac{F(z)}{L(z)}-\kappa T(z)=0,\qquad
                  \det(E_{10},E_{11},W_{11})=0 .                   \tag{3}
\]
This gives five equations in all. At \(r_9=-\alpha/\beta\) the eighth-stage chronological identity holds throughout this family by the four-site calculation in the [tenth-stage packet](../dirk14-spectral-real-tenth-primitive-stage/README.md), not merely by proximity to another solution.

The resulting five-variable interval contraction has center
\[
 (-.051363866163980211,-.055195526128274031,
   .29158294052928264,3.85092519401473,-.44004516059776557).
\]
These are printed approximations; the actual numerical center is refined in the replay. The tested box has radius \(10^{-255}\), center displacement less than \(6.257\cdot10^{-260}\), derivative infinity-norm less than \(6.91\cdot10^{-221}\), and center Jacobian determinant between \(-7.843\cdot10^{-22}\) and \(-7.842\cdot10^{-22}\). Nonvanishing of every denominator and positivity of each radicand are checked on the box. Thus an exact real zero exists. Separate sign-changing intervals isolate all seven remaining simple roots of \(G=F^2+SFL-\kappa TL^2\); the nine prescribed roots are distinct from them and each other. The sixteen rough sites have minimum separation \(>.02116\), and minimum individual \(|b_if_i|>2.599\cdot10^{-14}\). Twelve weights are positive, seven negative, and the second stage has weight zero.

At ten use a single newly available input; at eleven use the first two; starting at twelve all three are independent. The prefix-twelve basis minor on the nine previous and three new inputs is nonzero. Thus (2) gives actual rows satisfying \(A\mathbf E_j=\mathbf W_j\) globally in addition to the nine earlier low actions.

## Preserve the entire forward trace while adjusting the adjoints

Let the stage space \(V_k\) be spanned by actual weight vectors of trees of size at most \(k\). For this inlet \(V_7=P_6+fP_3+\langle h\rangle\), with degree-six scalar integration acting exactly modulo the corresponding marked and singleton terms through size seven. No product of grade at most seven needs a square of \(f\), since \(f\) costs four grades. Products of smaller columns at size eight therefore lie in \(P_7+fP_4+\langle h\rangle\). Unary extensions of \(V_7\) lie there too by (1) and the known preceding nine images. Conversely \(P_7\) comes from the scalar moment trees, and \(fX^4\) from multiplying the already accessible \(fX^3\) by \(X\). Together with \(V_7\) these give every displayed column. The first fourteen physical coordinates have a nonsingular minor, hence
\[
                     V_8=P_7+fP_4+\langle h\rangle,\qquad
                     \dim V_8=14.                                   \tag{4}
\]

Let \(M=X(X-s)(X-m)\) have the three unmarked measured roots; put \(K=T/M\) and \(k=K(1)/f_{20}\). As in the earlier extra-annihilator construction, take the row with weighted coefficients \(b_i(K(c_i)-kf_i)\), subtracting the three cardinal integrals \(\int_0^1K(X)M(X)/[(X-c_i)M'(c_i)]\,dX\) on the three unmarked measured sites. Denote it by \(r\). It kills \(P_8+fP_5+\langle h\rangle\): use scalar quadrature through degree thirteen and \(T\perp P_5\) for the scalar part, and the first two marked moments through degrees ten and seven for the rest. This includes the whole space (4).

For \(Y=I-C\), \(\ell=\mathbf b^\top\mathrm{diag}(\mathbf f)\) and \(d_j=\mathbf b^\top Y^j A-\mathbf b^\top Y^{j+1}/(j+1)\), solve the terminal equations to give exactly
\[
 d_0=d_1=0,\qquad d_2=\gamma\ell Y,\qquad
 d_3,\ \ell YA\ \in\operatorname{span}\{\ell Y,\ell Y^2,r\}.        \tag{5}
\]
The first two and first three terminal solves are unchanged. For the last step fit \(d_3,\ell YA\) at coordinates 17–19; all three target rows vanish at terminal coordinate 20. A nonsingular last-five row solve imposes the fits globally while preserving the three preceding adjoints. These operations preserve \(A|_{V_7}\). Indeed the scalar \(Y^j\) moments of each \(\mathbf W_i\) for \(j\le5\) agree with the corresponding moments of \(JP_i\), by shifted-Legendre orthogonality and the degree-ten once-marked moments. For all relevant marked moments on these vectors the degrees needed are at most ten in \(f\) and seven in \(f^2\). Also \(r\) vanishes on both each input and its proposed image. The nine older inputs obey the same assertions with lower degrees. Thus the correction right-hand sides annihilate \(V_7\); multiplying by the invertible terminal matrices leaves those column actions unchanged. In particular \(d_4,d_5,\ell A,\ell Y^2 A,\ell Y^3 A,rA\) all kill \(V_7\).

The [ordinary order-twelve product and extension proof](../dirk14-single-defect-sixteen-mark-real-order-twelve/README.md) now applies with a single change: in every use of (5) on a child of size at most eight, \(r\) vanishes by (4), just as the former third marked polynomial did. In the accompanying side-leaf step \(\ell Y^2A\) still kills \(V_7\). This proves equality of every original order condition through twelve; interval enclosures of zero alone are not the proof.

The replay also evaluates all 7,813 original trees, with absolute defect enclosures \(<6.24\cdot10^{-198}\). At size thirteen the tree whose two children are the three-leaf and seven-leaf stars has defect in (.00000262234,.00000262235): the constructed method has exactly order twelve. To continue, consider making \(d_4,\ell A,\ell Y^2A,rA\) vanish on \(V_8\) while preserving (5). The first fourteen input columns and last nine adjoint rows are nonsingular. The particular correction on these coordinates has three forbidden upper-triangular coefficients, approximately \(-1.17489,-.79884,.38159\). This diagnostic neither rules out other corrections nor proves a width-twenty obstruction.

Run `python -B replay.py` with python-flint and the pinned predecessors alongside this folder (or set `RK_RESEARCH_DIR` to their common parent). `etable.tableau()` returns the clock, weight, mark and singleton vectors and full lower-triangular \(A\) first. No Lean-native claim is made.
