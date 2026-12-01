# Three paid reverse rows on the regular reversible quadratic root

Keep the [real ten-old root and its exact independent high reduction](../dirk14-degree-six-reversible-quadratic-old-root/README.md). This attaches another scalar rule and pays **three actually causal normalized reverse rows**, all thirty of their scalar and marked low reads with the specified degrees. The [two-row fixture](../dirk14-degree-six-reversible-quadratic-scalar-two-rows/README.md) remains separate and unchanged. No order-fourteen tableau or width improvement is asserted: seven more literal reverse rows remain.

## A true continuous scalar attachment varying one unused clock

Use the nine rational new labels $x_j=-23/100+(147/1000)j$ except replace $x_2$ by the variable $u$. At every value of $u$, use the same exact affine attachment on the common old root:
$H=(X-u)H_8$, $L=(X-z)H$, $F(H)=a_0+a_1 X$, $F(XH)=b_0+b_1X$, $z=b_1/a_1$, and $\tau=b_0-z a_0$. Here $F(U)=\operatorname{rem}(B U C-V_{BU},Q)$ and $H_8$ is the fixed hull of the other eight rational labels, so $F(H)$ and $F(XH)$ are exactly affine in $u$. The replay uses this affine form with a centered quotient for $z$ to preserve interval clearance. The exact ratio, not its center, is used.

Throughout the closed rational interval
\[
           .023882288\ \le u\le\ .023882293
\]
the outward tests give $|a_1|>10^{-5}$, $-.389<z<-.388$, pairwise distance $>.053$ on the fifteen old and new scalar sites, $|Q(X_i)|>.011$ at every one, and $10^{-11}<|b_i|<1/2$ for all fifteen signed original weights. These weights are computed by the exact monic cardinal formula with addition $\tau/\Omega'$; the integral for each numerator uses the product of all remaining site factors. All old physical correction and new $\gamma$ tests from the reversible setup therefore remain exact on this moving geometry. In particular no pole, weight-zero, or node collision is allowed within the bracket.

## Actual causal third compatibility

In reverse chronology take the first three **literal** clocks to be
\[
       x=x_0=-.23,\qquad y=x_5=.505,\qquad t=x_1=-.083 .
\]
Numerical order is not assumed for an ordinary DIRK; the other nodes are not among the available previous donors. This is a different chronological choice from the existing two-row fixture, not the permutation of an already fixed complete method. Select the common scale $\lambda$ in $g_i=\lambda Q(X_i)/(M_i+\tau)$ by $g_x=x^2/2$. The first two rows are exactly
\[
               (x),\qquad (d,y-d),\qquad
               d=\frac{y^2/2-g_y}{y-x}.
\]
They determine the two actual affine ratios $T_2,R_0$ from their degree-two scalar defect divided by $g$ and their actual $\mathcal A g$ divided by $g$. These are fixed by genuine first and second outputs, not a parameter fit at the third.

Let $\ell_i\in P_2$ be the literal three-node cardinal polynomials on $x,y,t$. Use the unique self-including third row that executes the three true scalar reads on $1,X,X^2$:
\[
 a_i=J\ell_i(t)+g_t\bigl([X]\ell_i+T_2(t)[X^2]\ell_i\bigr).
\]
All its donors are actually available. The **one additional compatibility** is
\[
                         \sum_i a_i g_i-g_t R_0(t)=0 .
\]
The replay gives this actual unpadded mark residual strictly below $-1.2\cdot10^{-10}$ at the left endpoint and strictly above $1.2\cdot10^{-10}$ at the right. Every expression is continuous throughout the guarded bracket, so an exact real $u$ satisfies the third equation. The entire box keeps the three actual contact heights live and $|a_{ii}|>.06$ for the three reverse diagonals.

At that common zero the third row pays the same $T_2,R_0$ as those actually earned by the two older rows. The remaining scalar ratios for $j=3,4,5$ and marked ratios for $j=1,2,3$ each interpolate their **actual** values on the three distinct live contacts by degree at most two. Thus all thirty low reads have their allowed grades, with $T_3,R_1$ now genuinely fixed quadratics for the next continuation. The fourth row must still pay those and $T_2,R_0$ alongside the fixed zero constant defect and the first defect; it is not an arbitrary quadratic interpolation. Neither these first three rows nor the exact scalar rule alone prove a stage bound.

## Replay

With SymPy and python-flint:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

This reruns the closed common old root certificate, the strict outward signs and all denominator guards, then evaluates the thirty low reads on the real causal prefix. Equalities on the third row use the intermediate value theorem and the displayed cardinal construction, not interval containment.
