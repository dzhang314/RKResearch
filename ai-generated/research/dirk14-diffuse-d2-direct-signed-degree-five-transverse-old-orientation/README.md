# Transverse old orientation through the degree-five paired stratum

The exact degree-five old pairs are not isolated among all old orientations. They are transverse intersections of two constraints: the actual projected old orientation and the vanishing of the paired scalar's degree-six coefficient. Thus a real old-pair control can move out of the degree-five stratum while preserving the true orientation. The conditional ninth rank ledger can be written without dividing by that coefficient. This is not a joined scalar, ninth, or full tableau construction.

## A paired input without a division by the sixth leading coefficient

Let $J_j$ be the monic Jacobi basis for $X(1-X)\,dX$, and let $a,b$ be distinct old anchor clocks with $J_6(a)J_6(b)\ne0$. The cross product $c=(c_5,c_6,c_7)$ of the two evaluation rows $(J_5(t),J_6(t),J_7(t))$, $t=a,b$, is nonzero. Indeed equality of both ratios $J_5/J_6,J_7/J_6$ at these clocks would give $a=b$ by the three-term recurrence. At the two exact nonpolar [degree-five pairs](../dirk14-diffuse-d2-direct-signed-degree-five-old-pairs/README.md), $c_7=\Delta_{56}=0$ and $c_6\ne0$, so use the local normalization
$$
 p_\star=X P,\qquad
 P=\frac{(c_5/c_6)J_5+J_6+(c_7/c_6)J_7}{(X-a)(X-b)}.
$$
This is exact polynomial division by a monic divisor: both roots are enforced by the cross product. The leading possible degree-six coefficient of $p_\star$ is $c_7/c_6$, not a denominator. All statements here are local at live $c_6$.

Put $B_3=(X-1)(X-a)(X-b)$, $F=B_3^2$, and use the primitive $J$ from zero. The true paired input is orthogonal to $B_3 P_4$ by its Jacobi construction. Hence its first primitive test $\int (Jp_\star)F'=0$ follows by integration by parts. In the second $\int (Jp_\star)XF'$, the extra $Xp_\star$ term also vanishes by the same orthogonality. Thus the orientation still needed, and sufficient for these three projected primitive tests, is exactly
$$
 \chi(a,b)=\int_0^1 (Jp_\star)F=0.
$$
The established degree-five pairs satisfy it. The replay differentiates the actual cross-product quotient and integral on their exact isolations. Both partial derivatives of $\chi$ are live at each pair. With increasing pair sum and Jacobian rows $(\chi,\Delta_{56})$, the two determinants are respectively in $(7.44,7.46)10^{-11}$ and $(-6.65,-6.62)10^{-12}$. The implicit-function theorem therefore gives a local real curve $\chi=0$ with nonzero derivative of $\Delta_{56}$ along it, so the paired leading degree really changes. No scalar-root continuation is implied.

## Conditional high comparisons across the rank change

Assume the actual attached distinct signed scalar topology and genuine quadratic cofactor $\lambda(Y)$, with $\eta\ne0$, as in the [degree-five projective test](../dirk14-diffuse-d2-direct-signed-degree-five-projective-ninth/README.md). On ten proper pre-anchor sites set $\Gamma=((P\mathcal I)/K)\bmod H_{10}$. The divided-integral proof of the [quartic numerator](../dirk14-diffuse-d2-direct-signed-degree-five-quartic/README.md) still works with $\deg P\le5$: the term containing $\Delta P$ now has degree at most four in the remaining variable, while orthogonality of the combination of $J_5,J_6,J_7$ kills all degrees greater than four in the other term. Thus $\deg \Gamma\le4$ on both sides of the rank stratum. On actual proper pre-anchor sites $p_\star=h\Gamma$ by the original signed cardinal law; the zero origin again gives equality.

Write the true remainder as $\Gamma(\eta Y)=\lambda Q+\gamma_0+\gamma_1Y$ with $\deg Q\le2$. The literal three paid marks correspond to $h\lambda P_2$, and lower scalar outputs through degree five are paid. The equality of the two paired inputs implies equality of their linear outputs at each literal row. It also implies equality of their prescribed projected outputs: the two targets agree through the actual first eight and both kill the three old tests after subtracting the true scalar primitive. The latter itself kills those tests by $\chi=0$ and the two integrations by parts. Scalar exactness through degree thirteen suffices to transfer these integrals, since even here $\deg Jp_\star\le7$. The unique live three-site allocation proves the target equality at the remaining receivers.

Consequently the literal high debts obey the exact relation
$$
 \gamma_0\Delta_h+\gamma_1\Delta_{hY}
   -\eta^6(c_7/c_6)\Delta_6=0,
$$
where $\Delta_6$ is for the actual normalized $Y^6$ action with its original primitive subtracted. The scale power is from $X^6=\eta^6Y^6$. In particular whenever $\gamma_1\ne0$, comparing $h$ and scalar-six is sufficient for all three high comparisons without requiring $c_7\ne0$. If another coefficient is the live pivot it instead specifies the corresponding two comparisons. These are conditional rank and target statements, not a claim that a moving scalar rule or eighth/ninth satisfies them.

Use SymPy and Python FLINT 0.9.0:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
