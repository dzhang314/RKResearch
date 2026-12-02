# The degree-five paired input has a genuine quartic numerator

In a true distinct signed attachment realizing one of the [nonpolar degree-five pairs](../dirk14-diffuse-d2-direct-signed-degree-five-old-pairs/README.md), the paired polynomial cannot lie in the three lower affine-cofactor marked inputs. Its numerator in the original cardinal base is always quartic, with an explicit nonzero coefficient. This changes the independent next reads; it does not prove an attachment exists.

## A polynomial identity before dividing by any new weight

Use the physical abscissa $X$. Let $H$ be the monic degree-ten hull of the proper pre-anchor sites, and let $B_3=(X-1)(X-a)(X-b)$, $L=XB_3$, $\Omega=LH$. Let $p_\star$ be the degree-five paired polynomial from the old pair, so that
$$
P=p_\star/X,\quad
Q=(X-a)(X-b)P=J_6+c_5J_5,\quad
LP=-(X(1-X))Q.
$$
The nonpolar $J_5,J_6$ values at the old pair give $c_5\ne0$. At a simple proper scalar site the actual cardinal integral is the value of the polynomial
$$
\mathcal I(X)=\int_0^1\frac{\Omega(t)-\Omega(X)}{t-X}\,dt .
$$
If the actual cardinal base is $h(X)=KX/\mathcal I(X)$ on those sites, $K\ne0$, the paired numerator is therefore $\Gamma=(P\mathcal I/K)\bmod H$.

Write $\Delta A(t,X)=(A(t)-A(X))/(t-X)$. The exact identity
$$
P(X)\Delta(LH)
 =P(t)L(t)\Delta H-L(t)H(t)\Delta P
  +H(X)\bigl(L(t)\Delta P+P(X)\Delta L\bigr)
$$
allows reduction modulo $H$ before integration. The second term has degree at most three in $X$ because $P\in P_4$. In the first term, the coefficients of $X^j$ for $j\ge5$ integrate to zero by the original Jacobi orthogonality of $Q$ against degree at most four. For $X^4$ only the leading $t^{10}$ of the monic $H$ contributes, with the test factor $t^5$. Thus the remainder really has degree four and
$$
[X^4]\Gamma=\frac{\int B_3p_\star X^5}{K}
=-\frac{c_5\int_0^1 X(1-X)J_5(X)^2\,dX}{K}\ne0 .
$$
This calculation holds for any monic $H$ of that degree. It does not depend on numerical evaluation at selected roots.

## Consequence for the actual input choices

On the full pre-anchor bank of eleven literal positions, the original signed-cardinal argument identifies all scalar pairs through $P_6$ with Jacobi combinations in $\langle J_5,J_6,J_7\rangle$ vanishing at $a,b$. Their evaluation matrix has rank two even though $\Delta_{56}=0$: at live $J_6$ the $J_5/J_6$ ratios are equal, but the three-term Jacobi recurrence gives
$$
J_7(a)/J_6(a)-J_7(b)/J_6(b)=a-b\ne0.
$$
Thus the only overlap line through $P_6$ is the degree-five line above.

With a genuinely affine cofactor $\lambda=1+sY$, $s\ne0$, the three lower marked inputs $g,Yg,Y^2g$ over the base $h=g/\lambda$ have numerators in $\lambda P_2\subset P_3$. They do not contain $\Gamma$. The nine lower columns (six scalar and the three marks) are independent on the full pre-anchor bank. Adding $h$ spans the remaining $P_3$ numerator; now $hY^4$ can be omitted by the paired relation and the scalar degree-six input must be retained. Consequently the conditional projected ninth high pair in this affine stratum is **$h$ and the original scalar-six action**, rather than $h$ and $hY^4$. Liveness of a specific chronological nine-column minor and the actual projected target checks are additional requirements, not a consequence of this ambient rank.

With genuinely quadratic $\lambda$, whether the paired line is already among the three lower marks is the **actual divisibility test $\lambda\mid\Gamma$**. The quartic degree does not decide that case. A constant $\lambda$ does not have the same choice of the remaining $P_3$ direction as a nonconstant affine $\lambda$.

Run `PYTHONDONTWRITEBYTECODE=1 python -B replay.py` with SymPy and compare against `expected.txt`. The source checks the generic divided identity, original rational Jacobi moments and recurrence, and monic-hull leading coefficient with formal coefficients. No physical scalar rule or tableau is built.
