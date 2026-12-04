# Zero moving coupling forces literal terminal cancellation and exact compensating moments

**Scope.** Work with an actual real ordinary 20-stage lower triangular Runge–Kutta tableau of order fourteen with \((e_6,e_7,e_{11})=(13,14,20)\), the three genuine quadratic-defect mask classes, \(f_4=4\), and **zero** moving ordinary coupling. The weighted exterior terminal clock class has total weight zero and includes the true last nonzero weight. Its earlier members therefore have total weight exactly opposite to the last one; a single exactly opposite earlier weight is guaranteed only if there is just one other nonzero member. The same-clock terminal output can be studied by exact physically causal compensation after deleting the last row. Its first nonzero degree fixes at least three independent necessary moment constraints. For first differing degrees eleven and ten, respectively, the scalar moments alone, or the scalar moments with one original cubic adjoint condition, exactly characterize order restoration **within the stated rank-one family**. Nothing is assumed about the signs of the ordinary weights or diagonal entries. This is not an exclusion of the whole zero-moving family.

## 1. Pooled cancellation and the actual first lost tree

The [forward coupling theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) gives \(b\odot F_7\subset U_r\) when the moving quotient is zero; \(U_r\) is the original same-clock invariant reverse core. Each of its clock projections kills the constant vector. Apply this to the genuine \(L_7(c)\in F_7\): the numerical pools \(\sum_{c_i=a} b_i\) are zero unless \(L_7(a)=0\). The ordinary moments through six then uniquely identify the seven nonzero pools as the fixed seven-node Gauss weights. They are strictly positive, for example by testing the square of the appropriate degree-six Lagrange cardinal in the true degree-twelve ordinary moment. These are **numerical pools**, not statements about signs of raw rows. All mask rows are individually zero-weight by the [literal mask theorem](../dirk14-width-twenty-unmarked-full-eleven-quadratic-masks/README.md).

The actual last ordinary weight \(b_s\ne0\), since otherwise deleting just that row would give an impossible [real width-nineteen tableau](../dirk14-width-nineteen-original-complete-audit/README.md). The full actual \(E_{11}\) gives the genuine leading adjoint equations \(D_1=D_2=0\), hence \(c_s=1\) and \(a_{ss}=0\), by the [original full-eleven ingress](../dirk14-width-twenty-unmarked-full-eleven-quadratic-support-three/README.md). The exterior relation \(L_7(c)=w S(c)\) is valid without having first cleared \(w\) on its three masks; on the weighted exterior clock one it gives \(S(1)\ne0\) and one common nonzero \(w\), since \(L_7(1)=1\). Let \(d_i=b_i\) for the exterior clock-one class and zero otherwise. The pure mask/one-head bands give identical true rooted vectors on the support of \(d\) through grade seven: a numerical vector at that grade is polynomial in \(c\) plus masks and \(w\mathcal P_3(c)\). Thus
\[
                       d\in U_r,\qquad \sum_i d_i=0,\qquad d_s=b_s\ne0 .
\]
In particular some earlier exterior one-clock row has nonzero weight, and the sum of the earlier one-clock weights is \(-b_s\). This does not identify individually opposite weights when there are several siblings.

The least grade \(m\) whose true \(E_m\) is not killed by \(d\) satisfies \(8\le m\le11\): it kills \(E_7\) and \(E_{11}\) is full. Such a grade-\(m\) rooted tree can be chosen with a unary root. Indeed a nontrivial rooted sum of positive grades totaling \(m\le11\) has a factor of grade at most six, constant on the support, and any remaining factor has smaller grade and is killed by \(d\). More generally through grade thirteen the same reasoning applies to every positive-grade splitting at which no affected high factor is present. Write \(\mathbf r=A^{\mathsf T}d\). The original \(\mathbf r_s=0\) by lower triangularity and \(a_{ss}=0\). The retained row \(r^{\mathsf T}\) therefore kills every earlier true stage vector through grade \(m-2\), but detects some true grade-\((m-1)\) input \(f\), because \(d^{\mathsf T} A f=r^{\mathsf T}f_{\rm earlier}\) is the first witnessed nonzero lost read. In particular \(r\ne0\) and \(r^{\mathsf T}\mathbf1=0\). The shift-and-drop without compensation cannot preserve order. Nor can one invoke an \(E_{11}\)-annihilator trim: in these actual ranks no nonzero \(d\) kills \(E_{11}\).

## 2. Necessary moment identities for a causal physical correction

Literally drop the final row and column, with earlier array \(A_0\), retained clocks \(C_0\), and retained weights \(\widehat b_0=(b-d)|_{\rm earlier}\). This zeros all exterior clock-one weights but does not remove any other physical rows. With \(Y=I-C\), \(Y_0=I-C_0\), the true reflected residual on retained columns is
\[
     A_0^{\mathsf T}\widehat b_0-Y_0\widehat b_0=-r .
\]
All higher scalar defects obtained from \(Y^{j-1}b\), \(j\ge2\), are unchanged on retained coordinates before the correction, because \(Yd=0\). In particular the true \(D_2\) stays exactly zero. Also \(\widehat b_0\) remains zero on all masks.

Consider the actual retained matrix \(A_0'=A_0+\mathbf v r^{\mathsf T}\). Causality of this rank-one family is exactly that \(\mathbf v\) is supported at or to the right of the last nonzero column of \(r^{\mathsf T}\), since any earlier nonzero coordinate would couple an above-diagonal column. Clock preservation follows from \(r^{\mathsf T}\mathbf1=0\). Every retained rooted vector through grade \(m-1\) is unchanged by the correction, inducting on unary extension and rooted sum with \(r\) killing \(E_{m-2}\). In particular all actual low stage vectors and mask predicates are kept on retained rows, even though their ranks after physical deletion may differ.

For one actual grade-\((m-1)\) input witnessing \(r^{\mathsf T}f_{\rm earlier}\ne0\), the retained unary extension changes by exactly \(\mathbf v\,r^{\mathsf T}f_{\rm earlier}\) at grade \(m\), while the lost original terminal read is \(r^{\mathsf T}f_{\rm earlier}\). Multiply this extension by \(c^{\odot j}\) in elementary weights using rooted sums, \(0\le j\le13-m\). The companion is literally unchanged, and it is one on all of \(d\)'s support. Exact order therefore forces
\[
             \widehat b_0^{\mathsf T} C_0^j\mathbf v=1
                     \quad(0\le j\le 13-m),\qquad
             \widehat b_0^{\mathsf T}Y_0^j\mathbf v=
                     \begin{cases}1&j=0,\\0&1\le j\le13-m.\end{cases}
 \tag{1}
\]
These are **necessary from actual elementary weights**, not an arbitrary extra adjoint requirement. They also restore the two actual leading adjoint defects.

Every retained nonzero weight has \(Y_0\ne0\). If there are at most \(13-m\) distinct nonzero weighted clocks in the allowed suffix, use their monic product as a test polynomial in (1): it vanishes on the suffix live weights but has nonzero value at \(Y=0\). This contradiction forces at least \(14-m\) distinct weighted numerical clocks in the suffix, so in all cases at least three. Conversely this scalar moment system alone is feasible whenever that many distinct weighted clocks are present, by using one row at each chosen clock and the usual nonsingular Vandermonde matrix. Scalar feasibility is not assumed to settle all high trees at the lower values of \(m\).

## 3. Exact rank-one sufficiency at the two latest first differing grades

For \(m=11\), (1) alone is sufficient for the actual retained method to have order fourteen. For \(m=10\) the additional exact condition is
\[
                            D_{3,0}^{\mathsf T}\mathbf v=0
 \tag{2}
\]
with the original genuine cubic defect restricted to retained columns. This extra condition is both necessary and sufficient in conjunction with (1). The following explains the residual context budget rather than assuming that matching scalar moments alone preserves nonlinear elementary weights.

After (1) the true first two adjoint defects of \(A_0',\widehat b_0\) are zero; the third is exactly original \(D_{3,0}\), since the correction adds \(r\,\widehat b_0^{\mathsf T}Y_0^2\mathbf v=0\). At these two \(m\)'s the cost of every remaining low context is at most \(13-m\le3\). Multiplication by a genuine old low-grade factor on an ordinary weighted row is multiplication by its scalar profile: every pure factor at grade at most three is in \(\operatorname{span}(g,Cg)\) and those coordinates all have zero retained weights. This profile also gives the value of that low factor at the original terminal one-clock support. For multiplication on the right by \(A_0'\), the leading adjoint equations reduce \(\widehat b_0^{\mathsf T}Y_0^j A_0'\) to \(\widehat b_0^{\mathsf T}Y_0^{j+1}/(j+1)\) for \(j=0,1\), and the \(j=2\) case adds \(D_{3,0}^{\mathsf T}\). The last can occur only at total residual cost three, with no further positive-cost operation affordable. Thus:
* A low context made of products only reads \(\mathbf v\) as the product of the scalar profiles at \(c=1\), by (1).
* A context with a unary extension reads \(\mathbf v\) as zero: the scalar reduction contains a factor \(Y_0\), with at most the separate \(D_{3,0}\) term of (2).

To see that these are the actual required values, expand the difference of rooted stage vectors under the rank-one correction. The unary formula is
\[
                \Delta_{[t]}=A_0'\Delta_t+\mathbf v\,r^{\mathsf T}\Phi_t^{(0)}
\]
where \(\Phi_t^{(0)}\) is the original earlier part. Products through grade thirteen have at most one changed factor, since no difference appears below grade \(m\ge10\). Every injection of a high difference is therefore a scalar multiple of \(\mathbf v\) followed by such a low context. An injection followed by a further unary operation is read as zero. The last injection, followed only by low products, gives the exact original lost terminal read, since \(d^{\mathsf T}A\Phi_t=r^{\mathsf T}\Phi_t^{(0)}\) and every remaining low factor is constant on the actual \(d\)-support. If there is no injection at a high product, the original lost term is zero by the same constant-factor property and the definition of the first differing grade. This pays the full original order conditions, not just the scalar row equations.

For necessity of (2) when \(m=10\), take a witnessed nonzero grade-ten lost elementary weight and apply three consecutive unary extensions. Shorter propagated contributions read zero by (1) and the exact leading adjoints. The remaining coefficient times the first nonzero lost weight is
\[
     \widehat b_0^{\mathsf T}(A_0')^3\mathbf v
              =\tfrac16\,\widehat b_0^{\mathsf T}Y_0^3\mathbf v
                  +\tfrac12 D_{3,0}^{\mathsf T}\mathbf v .
\]
Exact order and (1) force (2). In particular, for \(m=11\) any suffix containing three distinct weighted clocks would give an actual order-fourteen width-nineteen tableau, a contradiction. For \(m=10\) the analogous precise test is the four Vandermonde rows with one added actual \(D_{3,0}\) row. At \(m=8,9\) only the stated scalar necessities are claimed here. No reduction using the two-latest-grade conditions was asserted before earning \(m\) or the actual causal support.

## Replay

Both exact modes verify literal origin shift and leading reflected identities, the Vandermonde obstruction and fit, independent context reductions through cost three, and the cubic survival test. The admissible width and original named-rank hypotheses are pinned written mathematical inputs.
