# Forward–backward product bound and general RK realization

Keep the forward and backward coefficient maxima separate:

\[
 F\coloneqq\max\bigl(1,\max_i\|P_i\|_{\mathrm{coeff}}\bigr),\qquad
 B\coloneqq\max\bigl(1,\max_i\|Q_i\|_{\mathrm{coeff}}\bigr).
\tag{1}
\]

Equation (8) of the [main proof](README.md) gives the stronger product estimate
\[
 M\le CFB,
\tag{2}
\]
under the same hypotheses of bounded stability polynomial coefficients and top coefficient bounded away from zero. The constant depends only on these bounds and the stage count. By polynomial norm equivalence, this also holds for the corresponding sup norms on any fixed nondegenerate interval. The fixed-polynomial example in the main proof has both $F,B=\Theta(L)$ and $M=\Theta(L^2)$, so the product estimate is sharp in general.

In particular any coefficient–residual obstruction $\delta M^\alpha\ge K>0$ gives
\[
 FB\ge c\,\delta^{-1/\alpha},\qquad
 \max(F,B)\ge c'\delta^{-1/(2\alpha)}.
\tag{3}
\]
The [universal linear obstruction](../erk-near-order-general-linear/README.md) therefore gives $FB\ge c/\delta$ for real $p$-stage explicit tableaux approaching order $p\ge6$, even on the fixed strictly stable interval of the main proof. These are algebraic growth estimates, not bounds on actual floating-point errors.

## General Runge–Kutta methods

Let $A$ now be an arbitrary $s\times s$ matrix over a field or commutative unital ring. Use ascending Krylov matrices
\[
 U\coloneqq[\mathbf1,A\mathbf1,\ldots,A^{s-1}\mathbf1],\qquad
 V_{ij}\coloneqq(\mathbf b^\top\!A^{i-1})_j.
\tag{4}
\]
With $\mu_j\coloneqq\mathbf b^\top\!A^j\mathbf1$, define $H_{ij}\coloneqq\mu_{i+j-2}$ and $(H_1)_{ij}\coloneqq\mu_{i+j-1}$. The exact classical realization identities are
\[
 H=VU,\qquad H_1=VAU.
\]
If $\det H$ is a unit (nonzero over a field), then both $U,V$ are invertible and
\[
 A=UH^{-1}H_1H^{-1}V.
\tag{5}
\]
Thus over the reals bounded $H,H_1,H^{-1}$ give (2), using the entrywise forward and backward Krylov norms instead. This controls the finite Taylor coefficients, not sup norms of rational functions on an interval without additional pole or denominator control.

Order at least $2s-1$ fixes $H_{ij}=1/(i+j-1)!$. Its determinant is nonzero: with zero-based row indices $i$, multiply row $i$ by $(i+s)!$ and reverse columns. The transformed columns are monic falling-factorial polynomials of degrees $0,\ldots,s-1$ evaluated at $i=0,\ldots,s-1$. Their determinant is the Vandermonde product $\prod_{j=1}^{s-1}j!$. Hence the two Krylov matrices have full rank. Over a commutative ring the same holds if $(2s-1)!$ is a unit. Order at least $2s$ additionally fixes $H_1$; near-order $2s-1$ alone does not bound its final moment.

This addendum refines the existing factorization; the original sealed verification is unchanged.
