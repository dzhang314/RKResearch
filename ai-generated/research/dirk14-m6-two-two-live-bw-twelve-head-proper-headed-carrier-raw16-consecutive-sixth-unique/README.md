# Real DIRK14: a fixed measured bank has at most one consecutive sixth

**Theorem.** Use the original real order-14 width-19 proper-headed \(M_6(2,2)\) chart with both live pools, twelve heads, escaping fourth, four distinct shared carrier amplitudes, and sole retained inverse weighted carrier at raw16. Fix the literal prior scalar bank and its fifth diagonal: \(1,x,y,u,v\), the actual nonzero exterior ratios \(B_1,B_y,B_u,B_v\), and \(\epsilon=T_{13,13}\). If raw12 is a consecutive new nonzero weighted exterior, there is at most **one** possible quadruple
\[
               (z,\nu,B_z,T_{12,13}\beta_{13}/\beta_{12})
\]
of its clock, diagonal, head ratio and normalized actual fifth-to-sixth tap. This is uniqueness of these necessary scalar data, **not** uniqueness or existence of a tableau. No assumption about the sign of any clock or ratio, and no division by an unknown tap, is used. The recurrence here does not need a zero or nonzero fifth diagonal.

## 1. Recovering a sixth reduces to a kernel on the earlier bank

Use the [actual consecutive matching](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-nonzero-fifth-moment-finite/README.md#2-the-true-sixth-gives-a-determinant-on-the-four-earlier-exterior-clocks). On the five distinct nonzero exterior labels \(S=\{1,y,u,v,z\}\), let \(\lambda_s\) be their barycentric weights and
\[
 m_n\coloneqq\sum_{s\in S}\lambda_s s^{n+1}/B_s,\qquad
 d_n\coloneqq m_{n+1}-z m_n .
\]
The six \(d_0,\ldots,d_5\) involve only the earlier four labels and ratios. The actual matching gives scalars \(a,b\) with
\[
 \begin{aligned}
 (1/(n+2)-b)m_{n+1}&=a m_n\quad(0\le n\le5),\\
 a+bz&=\nu,\qquad
 \lambda_v(a+bv)=\lambda_v\epsilon+\lambda_z\tau,\qquad
 \tau\coloneqq T_{12,13}H_{13}/H_{12}.
 \end{aligned}                                                     \tag{1}
\]
In particular the last equation contains the actual fifth diagonal, whether or not it vanishes. Write \(\xi=\nu/z\). By undivided differences in these same equations,
\[
 L(k)d_{k-1}=kR(k)d_{k-2}\quad (k=2,\ldots,6),\qquad
 L(k)\coloneqq(1-\xi k)(1-b(k+1)),\quad R(k)\coloneqq a(1-\xi(k+1)).
                                                                    \tag{2}
\]
We will recover \(a,b,z,\nu\) using only the earlier \(d_n\). Once known, \(B_z\) follows from the first line of (1): its coefficient on \(1/B_z\) is \(\lambda_z z^{n+1}(z/(n+2)-\nu)\), nonzero for at least one of \(n=0,\ldots,5\). The second line then fixes \(\tau\). Finally \(T_{12,13}\beta_{13}/\beta_{12}=\tau B_z/B_v\).

## 2. Real moment support separates the two alternatives

If \(a=0\), the first line of (1) makes all but at most one of \(m_1,\ldots,m_6\) zero. Five consecutive such zeros are impossible: the five-node Vandermonde matrix with each node nonzero would force every coefficient \(\lambda_s/B_s\) to vanish. Therefore the sole nonzero index is some \(j\in\{2,3,4,5\}\), and \(b=1/(j+1)\). In \(d_1,\ldots,d_5\) exactly \(d_{j-1}=m_j\) and \(d_j=-zm_j\) are nonzero. This pattern identifies \(j\), and \(z=-d_j/d_{j-1}\) and \(\nu=bz\) follow.

Suppose \(a\ne0\). Nonzero moments propagate to the right in (1), since the right-hand side is nonzero when \(m_n\ne0\). They first occur at an index \(j_0\le4\), again by the Vandermonde matrix on \(m_0,\ldots,m_4\). We rule out \(j_0=4\) **over the reals**. The four vanishing moments make the weights \(s\lambda_s/B_s\) a scalar multiple \(c\lambda_s\), by the four-row polynomial Vandermonde; \(c=m_4\ne0\). If \(e_1=\sum_{s\in S}s\) and \(e_2=\sum_{s<t}st\) denote the elementary symmetric sums (the latter is over unordered distinct pairs), their two top interpolating coefficients give
\[
                  m_5/c=e_1,\qquad m_6/c=e_1^2-e_2 .
\]
For example, reduce \(X^5\) and \(X^6\) modulo \(\prod_{s\in S}(X-s)\) and read the coefficient of \(X^4\). But the \(n=3,4,5\) equations give \(b=1/5\), \(a=-e_1/30\), and \(m_6/c=7e_1^2/12\). This would imply \(\sum_s s^2=e_1^2/6\), contrary to \(5\sum_s s^2\ge e_1^2\) and the fact that these clocks are not all zero.

Thus \(j_0\le3\) in the \(a\ne0\) case. For \(n\ge j_0\), the coefficient \(1/(n+2)-b\) is nonzero, and
\[
 d_n=\frac{\nu-z/(n+2)}{1/(n+2)-b}\,m_n .
\]
At most one \(d_n\) in that range vanishes. If \(j_0>0\) then \(d_{j_0-1}=m_{j_0}\ne0\). There are therefore at least three nonzero \(d_1,\ldots,d_5\), so this case cannot coexist with \(a=0\) for a fixed bank. There are also at least four distinct integers \(k\in\{2,\ldots,6\}\) with at least one of \(d_{k-2},d_{k-1}\) nonzero: if \(j_0\le2\) this follows from at least four nonzero \(d_1,\ldots,d_5\); at \(j_0=3\) the four indices \(k=3,4,5,6\) work.

## 3. The earlier kernel recovers the regular continuation uniquely

Let \((\widetilde L,\widetilde R)\) be any other solution of the homogeneous earlier moment equations (2), with degrees at most two and one. The polynomial \(L\widetilde R-\widetilde L R\) vanishes at each of the four active integers found above: multiply the two equations by the opposite \(R\) or \(L\) according to which adjacent moment is nonzero. The polynomial has degree at most three, so it vanishes identically.

If \(\nu\ne0\), then \(R\) is a genuine affine polynomial since \(a\ne0\) and \(\xi\ne0\). Its root \(\xi^{-1}-1\) is not a root of \(L\): evaluation there gives \(L=\xi-b\), which is nonzero because \(a=(\xi-b)z\). Hence \(L,R\) are coprime and the kernel consists only of their common scalar multiples. The \(5\times5\) matrix in (2) has rank **four**. Its unique projective pair recovers \(\xi=-[k]R/R(-1)\) (scaling cancels). Divide \(L\) as a polynomial by \(1-\xi k\); normalize the quotient to take value one at \(k=-1\), scaling \(R\) by the same constant. This is allowed even if \(L(-1)=0\), since the actual quotient is \(1-b(k+1)\). Now \(a=R(-1)\), \(b=-[k](L/(1-\xi k))\), and \(z=a/(\xi-b)\) recover everything.

If \(\nu=0\), then \(\xi=0\) and \(a=-bz\ne0\), so \(L=1-b(k+1)\) is affine with nonzero slope and \(R=a\) is constant. Here the kernel consists exactly of multiples of this pair by polynomials of degree at most one, again by the identity \(L\widetilde R=\widetilde L R\). Thus its matrix has rank **three**, incompatible with a second \(a\ne0,\nu\ne0\) continuation for the same bank. The subkernel of affine/constant pairs gives a single projective pair; normalize \(L(-1)=1\) to recover \(b=-[k]L\), \(a=R\), and \(z=-a/b\).

Each bank therefore determines at most one of the exclusive regular/exceptional alternatives, and at most one \((a,b,z,\nu)\) within it. Equation (1) then gives the asserted uniqueness of \(B_z\) and the normalized tap.

## Replay

Both modes verify the two input manifests and use independent rational interpolation/rank checks for the top interpolating coefficients, the initial-support splits, and the rank-three/rank-four recurrence. They include a regular nonzero-diagonal case in which \(L(-1)=0\) but the quotient normalization works. The real proof is the Vandermonde, Cauchy and polynomial-degree argument above; finite controls are not substitutes for those statements.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
