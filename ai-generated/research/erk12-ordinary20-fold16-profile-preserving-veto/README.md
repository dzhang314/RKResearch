# No profile-preserving repair of the ordinary twenty-to-nineteen fold at stage 17

Fix the published real 20-stage construction in `erk12-f9-offmesh-interleaved-repeat-twelve`. Delete physical 17 into its same-clock peer 16, redirecting taps to the earlier copy and summing their output weights. Allow arbitrary real strict replacement rows and arbitrary output weights, subject only to equality of the surviving genuine stage profiles through tree size six. No such repair has ordinary order twelve. This is a fixed-fold result, not a general real 19-stage lower bound.

Use the notation and the rank-18 short-child constraint of the companion stage-20 fold packet. In particular \(F_t=(t!/|t|)\boldsymbol\Phi_t(A)\). The nine rational forward rows are fixed, their degree-four decoder is \(D(X)\), and all changes of the ten suffix rows are expressed by an arbitrary strict suffix-to-suffix block \(B\), with their forward taps given by \(I_{c_i}D-\sum_{j<i} B_{ij}D(c_j)\). Suffix indices here run from \(0\) to \(9\). The other repeated pair is at indices \(3,9\), both at \(c=1\). The first-level equations and discrepancy spaces \(H_d\) are the same as in the companion proof; in particular \(H_7=K\mathbb R[X]_{\le3}\), \(H_{10}=K\mathbb R[X]_{\le6}\), \(H_{11}=K\mathbb R[X]_{\le7}\), where \(K=X(X-1/4)(X-1/2)\). All suffix clocks avoid the roots of \(K\).

The short-child rank fixes every output weight except the contrast on this repeated pair. A zero terminal output weight would allow deletion of the final stage, contradicting the independently established real floor of 19. In the live-terminal case normalize it to the nonzero weight of the folded row by the equal-clock lower shear in the companion proof. This preserves all conditions through order twelve and all stipulated low profiles.

## A forced first adjoint identity

Write \(b_S\) for the fixed suffix output row and \(q_0=b_SB\). First-level original conditions have exact rank 32 on 45 strict suffix taps, so their solutions have 13 free parameters. The \(r=0\) source span \(H_{11}\) constrains \(q_0\). Its first nine donor clocks are distinct, and its last coordinate is zero by causality. Consequently its only possible variation is the cardinal vector on these nine donors that kills \(H_{11}\). It is realized by putting those taps into the last row, with scale given by the terminal weight. As this axis kills every \(h_t(c)\) for short-child sources through size eleven, it changes the outer-unary equations only through the outer read.

The special value \(q_0^*=b_S(I-C)\) belongs to this affine line. The published real 20-stage tableau has that suffix identity exactly: its physical reverse rows are assembled by weighted transpose from reverse row sums \(1-c_i\), and grouping the exact equal rows preserves the identity. When forming the width-19 \(r=0\) target, both copies have identical scalar discrepancy values, so the target on \(H_{11}\) is still evaluated by the same grouped row \(b_S(I-C)\); its terminal entry is zero. All space computations refer to the actual suffix after the selected fold.

If \(q_0=q_0^*\), the same identity holds on the nine forward coordinates. The forward taps are computed by forced decoder attachment; this leaves the sums against \(b^\mathsf T\) identical to the original 20-stage formula on those coordinates when \(q_0=q_0^*\). The original forward identity follows already from the original order conditions and the suffix identity: the residual \(b^\mathsf T A-b^\mathsf T(I-C)\) annihilates true profiles through size eleven and is supported on the first nine rows, where the true profiles through size five have full rank. Thus at \(q_0^*\) one has \(b^\mathsf T A=b^\mathsf T(I-C)\) on the entire repaired tableau.

Consider an outer unary extension of a host with a unique large short-child input, within order twelve. At \(q_0^*\) these host-extension equations already follow from the first-level equations via \(b^\mathsf T A=b^\mathsf T(I-C)\): the two required host moments are the elementary weight of the host and that of the host with an extra leaf at its root. The latter remains among the first-level equations. For any nonzero displacement of \(q_0\), divide the outer-unary equations by that displacement. There are twelve remaining suffix controls at fixed \(q_0\); the resulting system is linear in them. Its coefficient rank is at most eleven: on the first eight distinct donors choose a cardinal row \(\eta\) annihilating \(H_{10}\), and put opposite weight-balanced multiples into receiving rows 8 and 9. This preserves the first-level equations and \(q_0\), and is invisible in the outer-unary system because all its short-child inputs have size at most ten. The verifier certifies a nonzero 12-by-12 augmented minor, \(7.0849613000464868\cdot10^{-29}\) with radius \(3.42\cdot10^{-46}\). Hence no nonzero displacement is possible, and the first adjoint identity is forced.

## One next control and two actual order gates

Put \(q_1=b_SCB\). Its first-level constraints fix its evaluation on \(H_{10}\). With \(q_0\) fixed, entry 8 of \(q_1\) is fixed as well: only the terminal row reads that donor, and its clock is 1. Entry 9 is zero. Therefore the only variation is the one-dimensional \(H_{10}\)-annihilator on the first eight donors. It is genuinely realized by the last-two-row modification just described, with the normalization changed by the nonzero difference of their clocks. Denote the free scalar by \(\xi\).

Take the actual grade-seven source combination whose polynomial discrepancy is
\[
 h(X)=K(X)\prod_{j=0}^{2}(X-c_j).
\]
It belongs to \(H_7\) and thus is an exact linear combination of anomalies from short-child trees of size at most seven. Its first three donor values are literally zero. Its primitive \(Bh(c)\) can only be supported at the six receiving positions \(4,\ldots,9\), which have distinct clocks and live weights. The five first-level equations on its moments of degrees \(0,\ldots,4\) leave just one real state parameter \(z\) about the particular first-level solution. Let \(u\) be its exact one-dimensional kernel vector, so the state change is \(zu\).

Apply the three original rooted conditions formed by giving the large input an internal root with \(r=0,1,2\) additional leaves, and then putting that host and one leaf under an outer root. The total size is at most twelve. The matching rooted-profile combinations are valid even when the terms representing \(h\) have different sizes: each coefficient is divided by the source's size factor from \(F_t=(t!/|t|)\boldsymbol\Phi_t(A)\). For fixed \(\xi\) these three equations are linear in \(z\). Their coefficient and right-hand side are each affine in \(\xi\), since the \(q_1\) axis also kills \(H_{10}\), and thus does not change the host primitive itself. This gives
\[
 z\,a_r(\xi)=y_r(\xi),\qquad r=0,1,2.
\]
Any solution makes both \(a_0 y_1-a_1 y_0\) and \(a_0 y_2-a_2 y_0\) vanish. They are genuine degree-two polynomials. In the real root box, both leading coefficients are separated from zero, and their 4-by-4 Sylvester determinant is
\[
1.714178609288883\cdot10^{-27}\quad\text{with radius }4.29\cdot10^{-43}.
\]
They have no common root. The actual real tableau therefore has no such repair.

The replay uses the independently certified original coefficient box, refined by a centered mean-value inclusion, exact rational forward calculations, and outward nonzero determinant certificates. It does not infer equality from small residuals and is not a Lean-native theorem.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python3 -B replay.py | cmp - replay.receipt.txt
