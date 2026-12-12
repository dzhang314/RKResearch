# At most four literal match clocks from the first-eight coefficient field

**Theorem.** In the regular real nineteen-stage, order-twelve, silent-literal-origin, distinct/distinct genuinely coupled radial harmonic-cubic \(r\ne2\) chart, assume the true affine quotient \(\ell\) of the [late-double theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-reverse-late-double/README.md) is nonzero. The normalized literal match clock \(X_{15}=X_{16}\) belongs to a degree-at-most-four root set over the coefficient field of the original first eight middle stages. No choice of stage 11 or 12 is needed to construct that set. If their unordered pair is fixed, the degree cap is three. In a rank-four representation the unordered pair can be recovered from a proposed root by a linear solve and must still pass the original quartic conditions. These are necessary projections, not a classification of the real candidate fields, and the unrestricted real ERK12 interval remains **19–20**. Written characteristic-zero proof with exact replay, not native Lean.

## 1. Divide the two physically earned double factors

Let \(\xi=X_{15}=X_{16}\), in normalized forward coordinates. The [literal chronology theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-literal-reverse-pair/README.md) makes it different from all earlier active labels, in particular from 2. By the [nonzero-\(\Theta\) normalization](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-prefix-gate/README.md), the genuine grade-eight relation can be written \(a_8V+c_8=0\), with \(c_8=Pq_3+\Theta\), \(\deg a_8\le5\), \(\deg c_8\le8\). At both 2 and \(\xi\) the two different physical heads force both coefficient polynomials to vanish. Moreover \(P(\xi)\ne0\), since the fixed inverse of \(\Theta\) modulo \(P\) rules out a double at a fixed root. Also \(P(2)=-4/3\ne0\) from the normalized marker.

Use the true first-eight unlinked profile \(V=H/I\) with \(\gcd(H,I)=1,\ \deg H=5,\ \deg I=2\). The \(\Pi_9\) of the original quotient is the product of the **nine distinct** earlier labels. Removing the single \(X-2\) from it gives exactly the monic degree-eight polynomial
\[
                \Pi_8\coloneqq (X-1)Q\mathcal T(X-X_{10})Q_2,
               \qquad Q_2=X^2-SX+P_2 .
\]
Here \(Q,\mathcal T\) are the two old quadratics and \(Q_2\) the unordered stage 11/12 quadratic, with all eight singleton clocks distinct. There is no factor \(X-\xi\) in \(\Pi_8\). Since \(\ell\) is nonzero of degree at most one and vanishes at the new \(\xi\), \(\ell=\lambda(X-\xi)\) with \(\lambda\ne0\). Dividing the genuine identity \(a_8H+c_8I=\ell\Pi_9\) by the two distinct common factors gives
\[
       a_8=(X-2)(X-\xi)A_3,\qquad c_8=(X-2)(X-\xi)C_6,\qquad
                   H A_3+I C_6=\lambda\Pi_8 ,
\]
with \(\deg A_3\le3,\ \deg C_6\le6\). This division does not assume an invertible first-ten grade-eight fit.

Define \(A_1\) as the degree-below-two remainder of \(H^{-1}\Pi_8\) modulo \(I\), and \(C_6^{*}=(\Pi_8-HA_1)/I\), degree at most six. The inverse exists by genuine coprimality, and the latter division is exact by construction. Then
\[
                A_3=\lambda A_1+I k,\qquad
                C_6=\lambda C_6^{*}-Hk,\qquad \deg k\le1 .
\]
Working in \(K[X]/(P)\), where \(K\) contains the earlier profile coefficients and, for the moment, \((S,P_2)\), the normalization of \(c_8\) gives the exact unit equation
\[
               (X-\xi)(\lambda C_6^{*}-Hk)=Z,\qquad
                        Z\coloneqq \Theta/(X-2)\pmod P .
\]
Both the fixed inverse of \(\Theta\) and \(P(2)\ne0\) are earned; consequently \(Z\) is a unit. We only divided by \(I\) in a polynomial identity where divisibility was proved, and did not divide by a physical head.

## 2. Lower the match degree without adjoining the unordered pair

For a fixed \(Q_2\), the parenthesized expression belongs to the span of \(C_6^{*},H,XH\) in the five-dimensional quotient by \(P\). To eliminate the choice of \(Q_2\) as well, use the [nontrivial first-eight partner line](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-unordered-root-pair-projection/README.md#2-exactly-one-quadratic-span-condition-survives), \(u_0+v_0 S+w_0 P_2=0\). If \(w_0\ne0\), express \(P_2\) affinely in \(S\). If \(w_0=0,v_0\ne0\), fix \(S=-u_0/v_0\) and vary \(P_2\). If both vanish, \(u_0\ne0\) and there is no pair. In either real candidate chart, let \(m\) denote the remaining free coefficient of the monic quadratic. Then \(\Pi_8\), its inverse remainder \(A_1\), and \(C_6^{*}\) are affine in \(m\), because all three operations are linear on the polynomial being divided. Write \(C_6^{*}=C_0+m C_1\) and enlarge the span to
\[
               W=\operatorname{span}\{C_0,C_1,H,XH\}\pmod P .
\]
This uses only the earlier coefficient field. The genuine match satisfies \(Z\in (X-\xi)W\). If \(\dim W=4\), the original \(5\times4\) column solve at a candidate \(\xi\) recovers the coefficients \(\lambda,\lambda m,-k_0,-k_1\) uniquely whenever consistent: \(X-\xi\) is a unit since \(P(\xi)\ne0\). The genuine \(\lambda\ne0\) allows recovery of \(m\) and thus \(Q_2\). The latter still must divide \(U\) and pass the actual distinct-real and old-clock guards. If the span has lower rank, do not infer those coefficients are uniquely recovered.

For either span let \(d\) be its true dimension. Choose any \(K\)-basis \(w_1,\ldots,w_d\), retaining actual lower-rank cases. The coefficients of \((X-\xi) w_j\) modulo \(P\) are affine in \(\xi\). Appending the fixed column \(Z\), their \((d+1)\)-minors are polynomials of degree at most \(d\). At least one of these minors is not identically zero. Otherwise, over \(K(\xi)\) the generic \(X-\xi\) is a unit and its first \(d\) columns have full rank. Hence \((X-\xi)^{-1}Z\) would lie in \(W\otimes K(\xi)\). Expand at infinity:
\[
                  (X-\xi)^{-1}Z=-\sum_{j\ge0}X^jZ\,\xi^{-j-1}.
\]
Every functional vanishing on \(W\) would kill all these coefficients. But \(Z\) is a unit and \(1,X,\ldots,X^4\) are a basis of the quotient, so the first five coefficients span all five dimensions, contradicting \(d\le4\). This also covers \(d=0\) directly, with a nonzero constant column. Thus the genuine roots lie in a nonzero degree-at-most-\(d\) polynomial, at most three for the fixed pair and four before choosing the pair. The rank-four matrix recovery remains inapplicable at any candidate root of \(P\), which is outside the earned double-clock scope.

The replay verifies all polynomial divisions and three earlier-prefix residue quartics without fitting the first ten grade-eight rows. The formerly surviving \(29,4,23\) pair, fixed to \(Q_2=X^2-3X+10\), gives a rank-three matrix with constant joint match gcd. Synthetic rank-drop examples test that the code selects the actual independent basis rather than assuming four. This neither uses nor claims an elimination by the later reverse-ratio equations.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
