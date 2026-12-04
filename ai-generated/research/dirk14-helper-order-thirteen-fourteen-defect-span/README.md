# The free late coefficient cannot remove the order-fourteen obstruction

For the [twenty-stage DIRK method of order thirteen](../dirk14-twenty-slot-zero-weight-helper-original-order-thirteen/README.md), the six-row linear system before its one arbitrary gauge has rank twenty on 21 triangular entries: its twenty independent equations are rows of the proved nonsingular augmented \(21\times21\) solve. For fixed clocks and weights the resulting family is therefore an affine line. **No member of this line has order fourteen.** In fact the argument below applies while moving the four distinct interior sites, provided the stated node/weight and simplifying hypotheses of the order-thirteen construction are kept.

Use that packet's \(T,\lambda,Y,\omega,\mathbf r_m,\mathbf d_j\), with physical helper first, four distinct live interior sites, a live endpoint last, and \(Y=1-c\) distinct on the four interior sites. The order-thirteen equations force \(\mathbf d_2\) to have zero helper and endpoint coefficients and to annihilate \(1,\omega,\omega^2\). The quadratic is one of the imposed equations. The constant and linear follow by taking the \(Y^2\) moments of \(\mathbf r_0=0\) and the helper-supported \(\mathbf r_1\), using the exact scalar rule and the inlet's Jacobi moments. At the penultimate site \(i=5\), \(\mathbf d_1=0\) and triangularity force \(T_{55}=Y_5/2\); hence
\[
  (d_2)_5=\lambda_5Y_5^3/6\ne0 .
\]
Thus \(\mathbf d_2\) is a nonzero multiple of the barycentric covector on four distinct interior sites. In particular,
\[
 \mathbf d_2^\top\boldsymbol\Omega^{\odot3}
      =(d_2)_5\prod_{i=2}^4(\Omega_5-\Omega_i)\ne0, \qquad
 \Omega_i=\omega(c_i).
\]
Neither changing the gauge nor moving the four sites avoids the obstruction without violating at least one of the hypotheses.

This cubic read is **necessary for original order fourteen**, not just an unpaid sufficient condition. The scalar polynomial \(B\omega^3\) has degree ten. On all old rough coordinates subtract its entries using the seven original clock-padded rough vectors of grade at most nine. These vectors are zero on all six new stages, by the proved low purity. The resulting genuine input, of grade at most eleven, is zero on all fourteen old coordinates and equals \(B(c_i)\omega(c_i)^3\) on the new ones. The original \(j=2\) integration-by-parts order comparison on this input is exactly \(\mathbf d_2^\top\Omega^{\odot3}=0\). Its actual value for the published tableau lies in \((-1.89,-1.87)10^{-11}\).

For completeness, at most **five** still-unpaid scalar pairings suffice at the next order:
\[
 \mathbf d_3^\top\mathbf r_1,\quad
 \mathbf d_2^\top T\mathbf r_1,\quad
 \mathbf d_2^\top\mathbf r_2,\quad
 \mathbf d_3^\top\boldsymbol\Omega^{\odot2},\quad
 \mathbf d_2^\top\boldsymbol\Omega^{\odot3}.
\]
Indeed the weighted-word proof from the construction adds only words of length \(5-m\) on \(\mathbf r_m\). Strip a leading \(T\) or \(YT\) using the two known adjoints. On helper-supported \(\mathbf r_1\), the two new cases are \(Y^3T\) and \(Y^2T^2\); \(Y^2TY\mathbf r_1\) is already paid since \(Y\mathbf r_1=Y_1\mathbf r_1\). On \(\mathbf r_2\) the possible new cases are \(Y^2T\) and \(Y^3\); on \(\mathbf r_3\) the new one is \(Y^2\). The direct \(Y^j\) pairings reduce to their displayed scalar adjoints by the same exact Jacobi moments and scalar degree-thirteen quadrature. The \(m=4,5\) terms need only paid adjoints. The same reference-polynomial induction reaches size fourteen; two stage discrepancies first multiply at size fifteen. This gives a sufficient list **without asserting that all five are independent**. For the particular stored tableau all five are rigorously nonzero, but the last one alone is already a structural impossibility for the whole line. This is not a statement about arbitrary twenty-stage DIRK methods.

Run python replay.py with the pinned order-thirteen packet alongside. It checks the displayed formula two ways using the original tableau, bounds all five scalars away from zero, and reruns the incoming order proof's complete original-tree comparisons.
