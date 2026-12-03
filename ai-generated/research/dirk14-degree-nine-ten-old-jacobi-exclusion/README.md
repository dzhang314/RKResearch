# Two genuine ninth-order defects exclude a continuation of the fixed ten-row prefix

**Result.** In either real embedding of the [radical-clock bank](../dirk14-degree-seven-cauchy-zero-whole-pool-radical-five/README.md), retain only its **first ten physical rows**. Suppose rows 1, 8, 10, 11, and 12 are measured, have distinct reflected clocks different from zero, and have their continuous stage values on every tree through size seven. Then the first ten rows have **no real order-fourteen completion** in the [disjoint, live-origin, degree-nine 14-old + 6-new chart](../dirk14-degree-nine-six-new-jacobi-obstruction/README.md). Rows 11 and 12 are completely free lower-triangular rows, including their diagonal entries; the proof puts no restrictions on later choices beyond the stated chart. This is not a theorem about arbitrary twenty-stage DIRK methods, nor an obstruction to order twelve or thirteen.

The argument works directly with the physical rows. It first reduces all possible stage-11 rows to seven, including one with a negative abscissa. At each of the seven, two genuine ninth-order defects demand incompatible values at stage 12.

## 1. Which stage profiles must agree?

Write \(y=c_i\) for the **physical** abscissa, so \(X=1-y\) is the reflected one, and let \(J_k\) denote a shifted \((1,1)\)-Jacobi polynomial. The [stage-defect theorem](../dirk14-degree-nine-jacobi-ninth-rigidity/README.md) states that, on measured sites with nonzero reflected clock, any eighth-order rooted-tree defect is a multiple of \(j(y)\), and any ninth-order defect belongs to \(V\), where
\[
 j(y)\coloneqq yJ_6(1-y),\qquad
 V\coloneqq\operatorname{span}\{yJ_5(1-y),\;j(y),\;(1-y)j(y)\}. \tag{1}
\]
It applies equally to homogeneous linear combinations of defects. Set \(C=\operatorname{diag}(\mathbf c)\) and use
\[
 \boldsymbol\rho_k\coloneqq A\mathbf c^{\odot k}-\mathbf c^{\odot(k+1)}/(k+1),\qquad
 \mathbf d\coloneqq C^3\boldsymbol\rho_2. \tag{2}
\]
The two eighth-order profiles are \(\boldsymbol\rho_6\) and \(A\mathbf d\). On measured rows they must be \(\kappa j(y)\) and \(\eta j(y)\), respectively. Both constants are determined at row 10, where \(j(c_{10})\ne0\). The two ninth-order profiles are \(\boldsymbol\rho_7\) and \(AC\mathbf d\). In particular
\[
 AC\mathbf d=A C^4 A\mathbf c^{\odot2}-\tfrac13 A\mathbf c^{\odot7}. \tag{3}
\]
These are actual Butcher weight vectors: the first term extends the size-eight tree whose root has four single-vertex children and one three-vertex bush as its fifth child; the second extends the bush with seven single-vertex children. Their tree factorials are 216 and 72.

## 2. How the diagonal is eliminated

If a measured row is exact through size seven, then its action on \(\mathbf c^{\odot k}\), for \(0\le k\le5\), is \(y^{k+1}/(k+1)\); it annihilates the stage defects of trees through size six. Both statements follow by extending the corresponding trees. Also those defects, \(\mathbf d\), and \(C\mathbf d\) have new coordinate zero at such a row.

On the first ten rows the six scalar columns \(1,\mathbf c,\ldots,\mathbf c^{\odot5}\) and four independently selected genuine defects through size six form an invertible matrix. Thus a vector \(\mathbf f\) on those ten rows is uniquely a polynomial \(p_{\mathbf f}(\mathbf c)\) of degree at most five, plus a combination of the four defects. If its own new coordinate is \(f_y\), its required image is \(t(y)\), and the new diagonal entry is \(\sigma\), then the only possible equality is
\[
 \int_0^y p_{\mathbf f}(v)\,dv-t(y)
 =\sigma\bigl(p_{\mathbf f}(y)-f_y\bigr). \tag{4}
\]
Indeed the earlier coefficients integrate the polynomial, less its diagonal contribution, and annihilate the selected defects. Equation (4) has no restrictions on the earlier coefficients other than the necessary stage conditions.

Apply (4) to \((\mathbf f,f_y,t)=(\mathbf c^{\odot6},y^6,y^7/7+\kappa j(y))\) and \((\mathbf d,0,\eta j(y))\). In both equations each side before multiplication by \(\sigma\) vanishes at \(0,c_8,c_{10}\): the scalar polynomial and the vector agree there, and those rows satisfy the same evaluation conditions. Divide each side by \(y(y-c_8)(y-c_{10})\), which is nonzero at any new measured site. Eliminating \(\sigma\) gives a degree-seven polynomial. In **each** embedding its seven real roots are separated by opposite signs at the endpoints of \((h/1000,(h+1)/1000)\) with
\[
 h\in\{-163,65,128,277,502,782,952\}. \tag{5}
\]
There is exactly one root in each interval, and none elsewhere since the degree is seven. On each isolated root the coefficient of \(\sigma\) in the first divided equation has absolute value greater than \(0.001\). It therefore fixes the diagonal. The other ten entries are forced by the ten independent scalar/defect conditions. This leaves, at most, seven entire rows for each embedding. We need not assume every candidate suffices for all lower conditions.

## 3. Why there is no twelfth row

At any of these candidates, the first eleven rows admit the same decomposition using scalar degree **six** and four genuine defects; the replay checks the associated \(11\times11\) determinant. The scalar degree-six moment at the next row has already been determined by \(\boldsymbol\rho_6\). Thus the integral on the left of (4) becomes
\[
 \int_0^y p_{\mathbf f}(v)\,dv+\kappa j(y)[v^6]p_{\mathbf f}(v). \tag{6}
\]
Evaluations at \(c_8,c_{10},c_{11}\) are independent on \(V\) in every one of the fourteen cases. They therefore determine the unique necessary continuations of \((AC\mathbf d)_i\) and \((\boldsymbol\rho_7)_i\) as functions of the measured abscissa.

Use (4) with (6) for the three following inputs:
* \(\mathbf d\), with new entry zero and target \(\eta j(y)\);
* \(C\mathbf d\), with new entry zero and target the interpolated \(AC\mathbf d\);
* \(\mathbf c^{\odot7}\), with new entry \(y^7\) and target \(y^8/8\) plus the interpolated \(\boldsymbol\rho_7\).

This time each numerator and each coefficient of \(\sigma\) vanishes at all four measured old sites: the vectors agree there with their extracted scalar polynomial, and the row actions have the prescribed targets there. Divide out the common hull \(y(y-c_8)(y-c_{10})(y-c_{11})\); a new measured clock must be distinct. Take the cross products of the first equation with the other two. These are **two sextics in the unknown stage-12 abscissa**. Their \(12\times12\) Sylvester determinant has absolute value greater than \(10^{-65}\) in all fourteen cases, by outward real-ball arithmetic. The sextics thus have no common complex root, in particular no common real root. No division by a coefficient of the unknown twelfth-row diagonal, and no assumption about the sign or range of an abscissa, was used in this last step.

**Consequence for construction.** Merely releasing the last four old rows and all six new rows cannot repair this inlet. At least one of the first ten physical rows or the clean, distinct measured-site structure must change. The freely moving stage-10 abscissa and the associated preceding donor equations are not excluded. This exact arithmetic certificate is not a Lean formalization.

## Replay

The replay rebuilds the pinned original rows, evaluates the original rooted trees (including the two in (3)), and checks the signs of the seven disjoint brackets, all required physical pivots, and the fourteen Sylvester determinants using Arb. Vanishing at previously measured sites is the identity proved above, not an inference from an interval containing zero.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
