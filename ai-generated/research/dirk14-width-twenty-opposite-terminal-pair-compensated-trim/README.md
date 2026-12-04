# Opposite terminal weights can be trimmed with a compensated prior row

**Reusable real theorem.** Take a real ordinary lower triangular order-fourteen tableau. Its last two indices \(p,s\) are at one clock \(a\), with nonzero ordinary weights \(-B,B\), and their actual rooted vectors agree through grade eleven (grade is one less than tree order). After the legal \(D_1=0\) normalization, let \(r^{\mathsf T}\) be the last-minus-penultimate row difference on the strictly preceding block. If \(r=0\), both stages can be removed. If \(r\ne0\), let \(t\) be the last nonzero coordinate of \(r\). Both stages can also be removed if among the original rows \(t,\ldots,p-1\) there is a nonzero ordinary weight at clock \(a\), or there are two nonzero ordinary weights at distinct clocks. This is an actual two-stage trim preserving ordinary order fourteen. At width 20 it contradicts the established real width-19 exclusion after padding. The residual with empty weighted suffix or a single wrong weighted suffix clock is not asserted impossible.

This complements the [equal-profile terminal block fold](../dirk14-width-twenty-terminal-profile-block-fold/README.md), where a nonzero-total terminal pair needs matching only through grade six. Here the deeper cutoff grades are used in the compensation, not merely the same numerical clock. Every diagonal or ordinary sign allowed in the stated setup is kept.

## 1. The true pair difference and the compensated previous tableau

Apply the order-preserving \(D_1=0\) correction from that block fold. It preserves equality through grade eleven and the original output weights. Write \(A_0,\mathbf b_0,C_0\) for the strictly earlier block, its ordinary weights and its clock matrix. The actual two terminal coordinates in the true row difference satisfy
\[
 A_{ss}=1-a,\qquad A_{sp}-A_{pp}=-(1-a)
\]
by the two equations for the pair's columns in \(D_1=0\). Since the preceding block is causal, every original stage value before the pair is exactly the stage value for \(A_0\). Writing \(\Delta_t\) for the actual last-minus-penultimate difference of the rooted vector of a tree, the true unary extension formula is
\[
                \Delta_{[t]}=r^{\mathsf T}\boldsymbol\Phi_t(A_0)
                                      +(1-a)\Delta_t .
\]
Equality through eleven therefore implies \(r^{\mathsf T}\boldsymbol\Phi_t(A_0)=0\) through grade ten. In particular \(r\) kills the vector of ones. If \(r=0\), this recurrence and the common leaf value imply that both stages agree at all grades, including products, so opposite weights cancel exactly and they can be removed.

If \(r\ne0\), choose a vector \(\mathbf v\) supported at indices at least \(t\) in the preceding block so that
\[
                  \mathbf b_0^{\mathsf T}\mathbf v=B,\qquad
                  \mathbf b_0^{\mathsf T}C_0\mathbf v=a B.
\]
The stated support condition solves these two equations, either on one clock equal to \(a\), or by the invertible two-clock system with both weights nonzero. Define \(A_0'=A_0+\mathbf v r^{\mathsf T}\). This is truly lower triangular by the support restrictions; the clocks stay unchanged because \(r\) kills the ones. On the preceding columns the actual \(D_1=0\) says
\[
               \mathbf b_0^{\mathsf T} A_0+B r^{\mathsf T}
                              =\mathbf b_0^{\mathsf T}(I-C_0).
\]
Thus the modified earlier tableau has the same exact \(D_1'=0\) on its own columns. In particular \(\mathbf b_0^{\mathsf T} A_0' \mathbf v=(1-a)B\).

## 2. The order-fourteen check

For every tree of grade at most eleven the stage vectors for \(A_0'\) equal those for \(A_0\): each new \(A\)-application uses a rooted input of grade at most ten, killed by the correction. Write \(\mathbf d_t=\boldsymbol\Phi_t(A_0')-\boldsymbol\Phi_t(A_0)\).

At grade twelve the only possible difference is an outer unary extension, since a product of positive grades summing to twelve uses only grades up to eleven. For a unary extension the previous formula and the exact zero child differences give \(\mathbf d_t=\mathbf v\Delta_t\). This also holds for products, with both sides zero.

At grade thirteen, a unary extension of a tree \(t\) of grade twelve contributes
\[
  \mathbf b_0^{\mathsf T}\mathbf d_{[t]}
     =\mathbf b_0^{\mathsf T}A_0'\mathbf d_t
       +\mathbf b_0^{\mathsf T}\mathbf v\,r^{\mathsf T}\boldsymbol\Phi_t(A_0)
     =B\bigl((1-a)\Delta_t+r^{\mathsf T}\boldsymbol\Phi_t(A_0)\bigr)
     =B\Delta_{[t]} .
\]
For a product of grade thirteen, either every positive factor has grade at most eleven and no difference occurs, or one factor has grade twelve and the only other positive factor is \(c\) of grade one. The modified read of this grade-twelve difference is then \(\mathbf b_0^{\mathsf T}C_0\mathbf v\,\Delta_t=a B\Delta_t\), exactly the missing pair's read since the clock there is \(a\). Multiplication by a grade-zero factor is harmless. Hence the compensation exactly replaces the opposite pair in every elementary weight through order fourteen.

The reduced tableau has precisely the original earlier physical rows and their original ordinary weights, not a signed collapse of the pair into a hypothetical evaluation. Any reduction below nineteen can be padded by independent zero-weight zero rows to use the [unrestricted real width-19 exclusion](../dirk14-width-nineteen-original-complete-audit/README.md).

## Replay

The exact modes check the support-independent two-clock solves, normalized adjoint algebra, and the grade budgets. The rooted induction above gives the actual order-preserving transfer. No theorem is claimed when the needed compensated suffix does not exist.
