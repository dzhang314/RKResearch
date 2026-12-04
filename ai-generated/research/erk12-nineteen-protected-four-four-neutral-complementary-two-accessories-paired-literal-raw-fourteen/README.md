# The retained raw at 14 would have to repeat the second positive clock

**Theorem.** On the real strictly explicit width-19, order-twelve, [literal paired 4/5 and 6/7 chart](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-tail/README.md), the one raw among retained stages 13–17 cannot be 14. Together with the [after-third exclusion](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-literal-raw-after-third/README.md), this leaves only physical 13.

Suppose the retained order is \(x_1,x_2,I,x_3,x_4,x_5\) at physical 12–17, with positive fixed honest clocks \(x_i\), reflected values \(s_i=1-x_i\), and raw reflection \(z\) distinct from them all. Use the signed row \(S\), relay \(\Omega=SL\) for affine \(L\), and nonzero positive normalization \(T_i=S_i(s_i-z)\) from the [completed-selector construction](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-literal-raw-after-third/README.md). The ordinary weights are \(\beta_i\). Write \(d_i(N)\) for the usual barycentric weights on the indicated set of reflected nodes, zero outside.

Take the same two honest selectors as in that construction, each completed by one numerical raw value to make its total signed read zero:
\[
 Z_i\coloneqq d_i(\{2,3,4,5\}),\qquad
 W_i\coloneqq d_i(\{3,4,5\}).                                    \tag{1}
\]
They are genuine grade-six and grade-seven inputs, respectively. For \(Z\), the advance vanishes at the first two honest sites because \(I\) is later than both. The moments of its grade-seven advance against \(S(s-z),Ss(s-z)\) force the remaining normalized honest advances to equal \(\rho W_i\). The [previous square pencil](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-literal-raw-after-third/README.md) therefore still holds:
\[
 \sum_{j=2}^5\frac{\beta_i Z_j g_j}{\beta_j}
 \left[Jl_j(x_i)-G(x_i)Jl_j(x_1)/G(x_1)\right]=\rho W_i g_i
 \quad (i=2,3,4,5),\qquad g_j\coloneqq \beta_j/T_j .            \tag{2}
\]
Here \(l_j\) is the full seven-node cardinal at \(x_j\), \(F\) is the monic polynomial on zero and the five interior nodes, and \(G=JF\), with \(J\) integration from zero.

The determinant \(D(\rho)\) of (2) has degree three. Each of the four signed \(3\times3\) cofactors of its first three rows is coprime to \(D\) at every fixed orientation. Thus at any candidate scalar the matrix has rank exactly three, and all four \(g_j\) are determined projectively by these cofactors. Rescale the signed row so that \(g_5=1\). There is no assumed simple root or arbitrary nonzero minor here.

For the grade-seven selector \(W\), the advance is zero at \(x_1,x_2\) and at **the raw itself**: all its potential donors up to that point have zero input. The normalized honest advances \(V_i\) are therefore obtained from the honest interpolant with values \(W_j g_j/\beta_j\), taking its primitive and fixing its \(G\)-affine correction at \(x_1,x_2\). Explicitly, for \(i=3,4,5\),
\[
 g_iV_i=\sum_{j=2}^5 \frac{\beta_iW_jg_j}{\beta_j}
 \left[Jl_j(x_i)-G(x_i)
 \left(\frac{Jl_j(x_1)(x_i-x_2)}{G(x_1)(x_1-x_2)}
       +\frac{Jl_j(x_2)(x_i-x_1)}{G(x_2)(x_2-x_1)}\right)\right].
 \tag{3}
\]
Everything in (3) depends only on \(\rho\), not \(z\).

The true grade-eight relay annihilates this advance. Put \(y=s_4,x=s_5\). In the \(T_i\)-normalization its entry at reflection \(s\) is \(H(s)=L(s)/(s-z)\). The known last two relays fix \(H(y)=g_4 y^2(y/x-3/2)\) and \(H(x)=-x^2/2\). Hence
\[
 (s-z)H(s)=
 \frac{H(y)(y-z)(s-x)-H(x)(x-z)(s-y)}{y-x}.
 \tag{4}
\]
Since there is no raw-advance term, the relay equation is simply
\[
                  H(s_3)V_3+H(y)V_4+H(x)V_5=0 .                 \tag{5}
\]
After clearing nonzero cofactors and distinct-clock denominators, and reducing coefficients modulo the monic \(D\), this is affine in \(z\). Its coefficient of \(z\) is a unit in the cubic algebra, and substitution \(z=s_2\) gives identically zero there. These are checked by exact gcd and division in the fixed degree-eight field, not by reducing a free clock. Thus (5) forces \(z=s_2\) at every candidate slope. This contradicts the original distinctness of the raw and the positive fixed clock.

    sha256sum -c SHA256SUMS
    sha256sum -c PINNED_SIBLING.sha256
    set -o pipefail
    python -B certificate.py | diff -u certificate.expected.txt -

The fifteen fixed orientations represent all 120 permutations. This is a scoped written and exactly replayable proof, not an unrestricted stage bound.
