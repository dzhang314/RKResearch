# No uniform rescaling of either ten-row donor admits the stated order-fourteen extension

Use the hypotheses on the degree-nine, disjoint, single-origin 14+6 chart and the exact measured rows from the [fixed ten-row exclusion](../dirk14-degree-nine-ten-old-jacobi-exclusion/README.md). Now retain only the *normalized* first ten rows of either radical-clock bank: allow every one of their coefficients and abscissae to be multiplied by one common real number. Rows 11 onward are still freely rebuilt. **No such rescaling admits an order-fourteen completion under these hypotheses.**

The dilation is not a genuinely free continuous parameter. In unscaled coordinates the abscissa of row 8 is one; after dilation it is the scale itself, say \(\lambda\). It is nonzero because rows 1 and 8 have distinct measured clocks. The eighth-order defect
\(A\mathbf c^{\odot6}-\mathbf c^{\odot7}/7\) scales by \(\lambda^7\). It vanishes at row 8 and is nonzero at row 10 on either original embedding, so its necessary multiple of \(yJ_6(1-y)\) is nontrivial. Consequently
\[
 J_6(1-\lambda)=0. \tag{1}
\]
This also rules out negative or unbounded scalings: the six possible values are \(1-\xi_i\), where the \(\xi_i\) are the six known roots of the shifted Jacobi polynomial for the weight \(X(1-X)\).

For each scale, we apply the [two-stage elimination](../dirk14-degree-nine-ten-old-jacobi-exclusion/README.md#2-how-the-diagonal-is-eliminated) to the rescaled physical prefix. In increasing order of the reflected root \(\xi_i\), Sturm's theorem gives respectively **3, 5, 7, 7, 5, 5** real zeros of the stage-11 polynomial. Each real zero is isolated by a separate rational sign-changing bracket. No bound on the abscissa is assumed: on the sixth scale one candidate is between \(-582.802\) and \(-582.801\). For all 32 candidates on each of the two seed embeddings, the two required stage-12 sextics have nonzero Sylvester determinant. The smallest of the 64 absolute values still exceeds \(10^{-185}\), certified by outward arithmetic. Thus the order-fourteen obstruction includes **all real dilations**, not just the original clock normalization.

For numerical stability the replay adjoins the sixth scalar column without inverting a poorly scaled eleven-row matrix. Denote by \(p_{\mathbf f}\) the old degree-five polynomial part of \(\mathbf f\) modulo the four low defect columns, by \(z\) the new abscissa, and by \(f_z\) the new value, at which the four defects vanish. The extended degree-six polynomial part is
\[
 p_{\mathbf f}(Y)+
 \frac{f_z-p_{\mathbf f}(z)}{z^6-p_{\mathbf c^{\odot6}}(z)}
 \bigl(Y^6-p_{\mathbf c^{\odot6}}(Y)\bigr). \tag{2}
\]
It represents the old vector modulo the same four defects and has the prescribed value at \(z\); the denominator has absolute value greater than \(10^{-11}\) in every case. Polynomial division by a factor \(Y-z\) known to vanish uses ascending coefficients when \(|z|>1\), avoiding cancellation on the large negative branch. These are alternative evaluations of the original identities, not new order conditions.

The calculation does **not** exclude changing any of the dimensionless ratios in the first ten rows or changing the measurement pattern. It is an exact arithmetic certificate, not Lean and not an unrestricted stage bound.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
