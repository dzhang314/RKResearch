# A scale quartic determined before the eighth in the degree-five stratum

The original signed scalar attachment in this stratum can be computed from the **first six proper paid heights**, without guessing the eighth label or height. There is a scale polynomial of degree at most four, and a separate finite receiver test. On the fixed head of the [exterior eight](../dirk14-diffuse-d2-direct-signed-degree-five-exterior-eight/README.md), there are exactly two real scales. The negative one also gives all fourteen scalar moments and a literal seven-row prefix, with all old guard tests, but none of its four potential eighths passes the original mark determinant. This is not a full tableau or a cap on moving the first seven.

## Invert the actual Gram equations

Let $u_1,\ldots,u_6$ be the six distinct proper normalized labels already paid, with live heights $g_i$, and set
$$
 G_Y=\prod_i(Y-u_i),\qquad x_i=\eta u_i,\qquad G(X)=\prod_i(X-x_i).
$$
The zero origin is not one of the six. Keep the actual $\lambda(Y)$ and $\eta\ne0$. In this topology the original monic fourteen-site hull must be $-K X(1-X)GV$, where $V$ has degree six and contains the fixed anchors $a,b$ among its six roots. The true cardinal equations for the six paid proper sites are exactly
$$
 \mu(VG/(X-x_i))=-x_i\lambda(u_i)/g_i,\qquad
 \mu(f)=\int_0^1 X(1-X)f(X)\,dX .
$$
The six tests $G/(X-x_i)$ are a basis of $P_5$, so the unique degree-at-most-five solution $U$ can be obtained by the positive Gram of $\mu$. All degree-at-most-six solutions are $U+cJ_6$ with the monic Jacobi $J_6$ for $\mu$.

On either nonpolar [degree-five old pair](../dirk14-diffuse-d2-direct-signed-degree-five-old-pairs/README.md), $J_6(b)\ne0$. Thus the two true endpoint conditions are equivalent to
$$
 c=-U(b)/J_6(b),\quad U(a)J_6(b)-U(b)J_6(a)=0.
$$
The second expression annihilates both $J_5$ and $J_6$ by the earned $\Delta_{56}=0$ condition. Put
$$
 Q_4(X)=\sum_{j=0}^4
 \frac{J_j(a)J_6(b)-J_j(b)J_6(a)}{\mu(J_j^2)}J_j(X).
$$
This really has degree four: divide $J_6=(X-1/2)J_5-\beta_5J_4$, $\beta_5\ne0$, by the live $J_6$ at both clocks. Their common nonzero $J_5/J_6$ ratio and $a\ne b$ imply their $J_4/J_6$ ratios differ. Interpolate each $J_j$ on the six actual physical sites. The remaining condition is exactly the scalar polynomial
$$
 \Psi(\eta)=\sum_i \frac{u_i\lambda(u_i)}{g_i G_Y'(u_i)}\,Q_4(\eta u_i)=0 .
$$
The common discarded factor is the live $-\eta^{-4}$. The scale polynomial itself can drop degree on other heads; the leading coefficient and derivative are live in the fixed result here.

Conversely, at a real nonzero root of $\Psi$ take $V=U+cJ_6$. If $c\ne0$ then $K=1/c$ makes $\Omega=-KX(1-X)GV$ monic. Require the six roots of $V$ real and simple, with all fourteen physical clocks distinct. The cardinal weights and heights then reconstruct the actual scalar data, with the individually live cardinal denominators and $\lambda$ values. The exact signed scalar moments follow by genuine degree-thirteen Lagrange interpolation. At an actual earlier-attached eighth $x_8$ one recovers the former $T$ by $V=(X-x_8)T$; this equality is replayed at the fixed exterior point.

The other four roots of $V$ besides $a,b$ are precisely the possible literal eighth receivers. At each, its height is the actual cardinal height rather than an independently chosen algebraic root. The original three-mark determinant must vanish after eliminating the first-six scalar square. This implication uses no division by the later marked determinant.

## Exact fixed two-scale check

On the fixed literal first seven, $\Psi$ is quartic. The known positive root is in $(.23924,.23926)$ and a second root is isolated in $(-.2651,-.2648)$. Removing the two simple real linear factors leaves a strictly negative quadratic discriminant, exhausting the real scales. On the negative scale the four additional receiver clocks are real and separately isolated near $.10144,.30154,.53817,.92444$. The script checks all physical gaps $>.001$, each $|w_i|>1.5\cdot10^{-14}$, all eleven true height identities, the fourteen signed scalar moments, the original old checks and all future denominator tests. Its original chronological first seven rows are independently replayed with the literal scale and weights, **49 scalar and 21 marked reads**. The strict degree-fourteen scalar defect is in $(8.300,8.302)\cdot10^{-8}$.

For the positive scale, its three unchosen eighth clocks give determinant intervals $(-.923,-.922)$, $(-1.766,-1.765)$ and $(-4888,-4887)$. For the negative scale, the four determinants lie respectively in $(-.549,-.548)$, $(-114.68,-114.66)$, $(-3030.3,-3030.2)$ and $(-83469,-83468)$. This exhausts the prescribed exterior-pair scalar topology at the **fixed actual first seven**. A genuinely moving seventh can change both the scale equation and those determinants.

## Replay

Use Python FLINT 0.9.0 and SymPy:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
