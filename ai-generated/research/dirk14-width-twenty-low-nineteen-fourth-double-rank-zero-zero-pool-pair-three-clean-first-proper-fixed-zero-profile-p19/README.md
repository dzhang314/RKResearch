# Fixed zero-profile-at-origin fiber: one ordered-pair determinant proposal

**Source-only; not executed.** Consider the exact real width-twenty DIRK14 rank tuple \((12,14,15,16,18,19,20)\), \(\dim U=0,\ f_5=3\), hidden cubic, zero-\(\xi\)-pool active double, three actual weighted exterior cleans including literal first origin, and the first-proper straddle \(i<a<j\) of the [three-clean chronology theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-gated-chronologies/README.md). Take the fixed fiber \(\Lambda=-14\). The other proper clean \(t\) can be on either side of \(j\); no diagonal conclusion or reverse chronology is assumed. The source proposes one exact ground-field determinant for the paid first-clean moment below. It does not yet assert a nonzero determinant or exclude any other \(\Lambda\), allocation, triple, or unrestricted width.

Use the true \(v\in F_4\), agreeing with \(P(c)\) on all off-pole \(R\) and vanishing on the weighted cleans and at the pole, and the true \(e_s\in F_3\) of the common hidden cubic flag. The three distinct nonzero nominal proper labels \(a,\rho,t\) satisfy \((x-a)(x-\rho)(x-t)P\propto H-\Lambda L_7\). As \(H(0)=14\) and \(L_7(0)=-1\), \(P(0)=0\) on this fiber and \(H+14L_7=16 x W_6\), where the integer coefficients of \(W_6\), ascending, are
\[
                (28,-504,3150,-9240,13860,-10296,3003).
\]
The degree-six \(W_6\) is orthogonal to \(\mathcal P_5\) for \(x^2\,dx\) on \([0,1]\), since \(x(H+14L_7)=L_6+L_7+14xL_7\) is ordinarily orthogonal to this test space. The usual sign-change argument gives six simple interior roots. In particular both \(a,t\) are distinct roots, neither zero. Scaling \(W_6\) to be monic below is legitimate.

For \(D(x)=(x-\rho)(x-a)\), take the real grade-six input \(D(C)(P(c)-v)\) and clear its true \(s\) entry by \(e_s\). It vanishes at the literal clean origin by \(P(0)=0\), on every actual off-pole \(R\) by profile equality, at both pole raws (by \(x-\rho\)), and at its true clean receiver \(a\) (by \(x-a\)). The other clean \(t\) is later. Thus its actual \(A\)-output at \(a\) is zero, even when the receiver diagonal or an earlier first-pole tap is nonzero. Its genuine grade-seven primitive error vanishes at the weighted clean. Canceling only the exact common polynomial factors gives the necessary scalar relation
\[
           \int_0^a x\,\frac{W_6(x)}{x-t}\,dx=0 .
\]
This is paid separately from the [moving reverse norms](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-reverse-after-both-mask-design/README.md), not by transfer of their straddle.

Let \(w=W_6/3003\) be the fixed **monic** polynomial. Work over the coefficient ring \(\mathbb Z[1/(7!\cdot3003)]\), and in the finite free algebra with monic relations
\[
   \mathcal B=\bigl(\mathcal R[A]/w(A)\bigr)[T]/D_A(T),
       \qquad D_A(T)=\frac{w(T)-w(A)}{T-A}.
\]
Here \(A,T\) are scalar role variables, not the RK matrix; \(D_A(T)\) is the exact monic polynomial divided difference in the indicated ring, never a rational division. There are 30 basis monomials \(A^i T^j\), \(0\le i<6,\ 0\le j<5\), by monicity; this remains the basis after reduction at 19, even if roots collide there. In characteristic zero the ordered pair \((a,t)\) is one of the \(6\cdot5\) roles, and substitution defines a homomorphism since the two distinct numerical labels are roots of \(w\). The scalar primitive divided by the actual nonzero \(a^2\) is represented in \(\mathcal B\) by
\[
       G(A,T)=\sum_{k=0}^5 \frac{A^k}{k+2}
                [X^k]\frac{w(X)-w(T)}{X-T}.
\]
The second quotient is again a polynomial divided difference; actual substitution makes \(w(t)=0\). The necessary scalar relation gives \(G(a,t)=0\). Thus multiplication by \(G\) on the free rank-thirty algebra must have determinant zero over \(\mathbb Q\): otherwise it is invertible and \(G\) has an inverse, impossible under this actual evaluation into its field. Its matrix and determinant specialize integrally at 19 since the monic leading normalizer and \(2,\ldots,7\) are units. A nonzero reduced determinant will suffice for characteristic-zero exclusion, without any assumption about the reduced positions of the actual roles. A zero determinant is a residual diagnostic only.

The proposed sole invocation is \(\texttt{bash replay.sh REPO\_ROOT}\), one standard-library Python process at a 12-second cap, two pinned written inputs, one \(30\times30\) ground multiplication matrix, no extension, root scan, second prime, retry or elimination beyond it. The kernel cross-checks the exact shifted coefficients and synthetic quotient, verifies the first divided difference by exact multiply-back, constructs the multiplication matrix using the two explicit basis shift operators, and if invertible checks the resulting inverse by an independent coefficient-product reduction in the same monic algebra. A deficient rank is recorded as-is. No result or arithmetic receipt exists in this packet.
