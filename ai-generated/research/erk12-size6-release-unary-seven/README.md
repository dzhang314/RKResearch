# The actual order-seven unary block is soluble after a same-sign ERK12 release

Use precisely the [same-sign first size-six release](../erk12-size6-release-same-sign-split/README.md) after the literal \(20\mapsto13\) fold of the [exact real 20/12 source](../erk12-f9-offmesh-interleaved-repeat-twelve/README.md). Retain the nine forward rows \(F\), their quartic decoder \(D(X)\), the ten physical suffix raws \(10,\ldots,19\), all their clocks, and the output weights \(b'=(b_F,w)\), with \(w\) a row on the suffix. The free matrix \(B\) has 45 strict lower triangular suffix taps. Take any actual nonzero release direction \(x\) from the two matched sign gates; in particular \(w x=0\) and \(x_{16}\ne x_{17}\). This result imposes no restrictions on the already chosen amplitude or positive split, and includes the split \(\alpha=1/2\).

For a true size-six tree \(\theta\), set \(f_\theta=\Phi_{\theta,F}\), \(g_\theta=6X^5/\theta!\), and \(h_\theta=g_\theta-D(X)f_\theta\). Its literal suffix vector is \(g_\theta(c)+\epsilon_\theta x\). Here \(\epsilon_\theta=n\Phi_{u,F}\) if \(\theta=[u]\) with a size-five child \(u\), and zero otherwise: no other size-six tree can have a size-five child. This uses the actual short-child stage induction, not an order-seven assumption.

Write \(Jp(z)=\int_0^z p\). Row attachment plus the genuine \(B\) advance gives the exact suffix part of \(A\Phi_\theta\):
\[
    (Jg_\theta)(c)-(Jh_\theta)(c)
      +B\bigl(h_\theta(c)+\epsilon_\theta x\bigr)+x(n f_\theta).
\tag{1}
\]
For the front output, the only possibly nonzero original front weights are at the literal origin and midpoint. These are the original primitive contacts: the active incoming row there is exactly \(J_zD\) on the original forward columns, including the zero row at \(z=0\). This is the paid literal contact fold, not the claim that \(A\Phi_{\theta}\) is already scalar there. Thus the front contribution is the restriction of \(Jg_\theta-Jh_\theta\) at those weighted contacts, with **both** terms retained. The \(x(n f_\theta)\) term in (1) drops only by \(w x=0\).

Put \(q=wB\). Since the frozen clocks and pooled weights give the exact ordinary scalar quadrature through degree eleven, \(Jg_\theta=X^6/\theta!\) has the correct nominal output \(1/(7\theta!)\); the full weighted \(Jh_\theta\) is exactly \(\int_0^1 Jh_\theta=\int_0^1(1-X)h_\theta\). Hence all 20 true order-seven unary equations are exactly
\[
 q\bigl(h_\theta(c)+\epsilon_\theta x\bigr)
          =\int_0^1(1-X)h_\theta(X)\,dX
       \qquad (|\theta|=6).
\tag{2}
\]
In particular this contains the actual seven-chain, not just the scalar primitive fit.

The established actual first-source bank \(\{h_\theta:|\theta|=6\}\) is the two-dimensional
\(H_6=K_\rho\operatorname{span}(1,\chi)\), where \(K_\rho\) is the cubic of the three forward contacts and \(\chi=(2X/\rho-1)^2\). A sufficient small system for (2), with no need to determine whether \(\epsilon\) is an additional independent column, is
\[
 q K_\rho(c)=\int_0^1(1-X)K_\rho,\qquad
 q(K_\rho\chi)(c)=\int_0^1(1-X)K_\rho\chi,\qquad qx=0 .
\tag{3}
\]

Use the actual donor columns 16 and 17 and one different prior donor \(j<19\) with \(\chi(c_j)\ne\chi(c_{16})\). Such a \(j\) exists: the first nine suffix positions have eight distinct labels, all away from the roots of \(K_\rho\), and a nonconstant quadratic can have at most two distinct arguments with the same value. Both repeat donors are strictly before raw 19. In the indicated row-basis order and column order \((16,17,j)\), the exact three-row determinant is
\[
   -(x_{17}-x_{16})K_\rho(c_{16}) K_\rho(c_j)
                   \bigl(\chi(c_j)-\chi(c_{16})\bigr)\ne0
\]
(by subtracting column 16 from column 17). The raw-19 ordinary weight is the original nonzero weight, unchanged by either the fold or split. Any three specified \(q\) entries on these donors can therefore be realized by using only the three corresponding raw-19 taps \(B_{19,k}=q_k/w_{19}\) and taking other \(B\) taps zero. This is a genuine strict literal completion of (3), without a numerical solve or any noncausal taps.

Thus within this ansatz the full order-seven shell is soluble: all short-child roots through twelve remain paid independently, and (2) gives every remaining tree at order seven. No claim is made about a tree of higher order with a size-six-or-larger root child, the full first-level affine system, or a width-19 order-twelve tableau.
