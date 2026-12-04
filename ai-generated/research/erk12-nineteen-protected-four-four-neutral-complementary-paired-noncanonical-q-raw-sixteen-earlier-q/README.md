# Stage 16 cannot be the late raw on the earlier honest q-fibre

**Theorem.** On the [original real width-19 strict, ordinary order-twelve, protected neutral complementary four/four genuinely nonliteral paired chart](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-nonliteral/README.md), suppose no point on the later positive \(Q\)-fibre is canonical and its honest stage precedes both positive final stages 17,18. If \(hA\ne0\), its late raw peer cannot occupy physical stage 16.

The original stage-16 column gives a quadratic in the slope. Its role is more than bounding the number of possible slopes: **modulo this very quadratic the relative contribution of the two late q-stages cancels from the quadratic reflected comparison.** This leaves just two equations in the single exterior clock in every order.

## 1. The actual R-column forces the slope

Write \(H,R\) for the honest and late raw sites at \(q\), \(I\) for the movable exterior, and \(C,D,E\) for the three \(P\)-scores in order, with \(R=16,D=17,E=18\). Denote their reflected clocks by \(s_H=s_R=t,\ s_C=u,\ s_D=y,\ s_E=x,\ s_I=z\); these five values are distinct. The three true adjoint equations at the end give
\[
 \chi=1+2\tau(y-x)/x,\quad h_D=-\beta_Dy^2/\chi,\quad
 h_E=-\beta_E x^2,\quad
 E_{\rm aff}(s)=s/3+\tau(2y/(3x)-1)(s-x).\tag{1}
\]
Here \(\chi\ne0\) by its original column equation. Stage \(R\) has zero ordinary weight and nonzero \(h_R\). Its only contributing successors in the three adjoints are \(D,E\). The [actual raw column identity](../erk12-nineteen-protected-four-four-neutral-complementary-nonstationary-tail-law/README.md) gives
\[
 P(\tau)\coloneqq [1-2\tau+2\tau(\tau+1)y/x]t-\tau(2\tau-1)y=0.\tag{2}
\]
The replay independently checks that reconstruction of the two ordinary taps at \(R\) satisfies the third adjoint modulo (2); it uses no inversion of a three-site final matrix.

Let \(K_j=A_{j,a}\ne0\) at the other four honest scores, \(a\) being the first. If \(I<a\), the three first-score moment conditions tested against \((s-u)(s-t)\) give \(h_D K_D (y-u)(y-t)+h_E K_E(x-u)(x-t)=0\). Its numerator is coprime to (2) over the exact Lobatto field in all fifteen orientations. Therefore \(I>a\); \(a=12\) and 13–15 are precisely \(I,C,H\) in some order. The first-score moments at \((s-u)(s-z)\) and \((s-t)(s-z)\) then fix
\[
 M=-\frac{h_DK_D(y-u)(y-z)+h_EK_E(x-u)(x-z)}{(t-u)(t-z)},\qquad
 h_C=-\frac{h_DK_D(y-t)(y-z)+h_EK_E(x-t)(x-z)}{K_C(u-t)(u-z)}.\tag{3}
\]
Here \(M=h_HK_H+h_R A_{R,a}\ne0\), \(\mu=h_H K_H/M\), \(\lambda=1-\mu\); both shares are nonzero, and \(h_C\ne0\). No assumption that \(z\ne0\) has been made.

## 2. The first two honest advances fix the available taps

Use scales \(\sigma_H=M/K_H\) and \(\sigma_j=h_j\) elsewhere in the six stages. Set \(A'_{ij}=\sigma_i A_{ij}/\sigma_j,\ b'_j=b_j/\sigma_j\), and \(h'_j=h_j/\sigma_j\). Thus \(h'_H=\mu\) and the other five \(h'\)-entries are one. The [two genuine selectors](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-earlier-exterior/README.md#2-one-genuine-forward-condition-using-only-fixed-sites) at grades six and seven have normalized values \(1,\lambda\) at \(H,R\); their compensating entries are minus the Lagrange evaluation cardinals at \(t\) on \(I,C,D,E\) and on \(C,D,E\), respectively. In particular the grade-seven selector is zero at \(I\). The unscaled honest model value at \(H\) is \(K_H/M\) for both; none of the honest inputs depends on \(\mu\).

Let \(L,J\) be the earlier and later of \(C,H\) (they are both before \(R\)). In both selectors the advance at \(a\) is zero. The grade-seven advance at \(L\) is also zero: its only potential nonzero predecessor on the suffix is \(I\), omitted by that selector. Compute the required grade-six values at \(L,J\) using the ordinary interpolated primitive calibrated at \(a\); denote them by \(F_L,F_J\). Compute the required grade-seven value at \(J\) using the primitive calibrated at \(a,L\); call it \(B_J\). Explicitly both are the [pure honest trace formulas](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-exterior-sixteen-earlier-q/README.md) applied to the *unscaled* honest inputs, and the normalized result at stage \(j\) is multiplied by \(\sigma_j\).

Write \(Z,W\) for the grade-six and grade-seven selector columns in this normalization. The true grade-seven advance yields \(A'_{J,L}=B_J/W_L\); \(W_L\ne0\) as it is either 1 or a nonzero fixed cardinal. If \(I<L\), then \(A'_{L,I}=F_L/Z_I\); otherwise \(F_L=0\). If \(I<J\), then \(A'_{J,I}=(F_J-A'_{J,L}Z_L)/Z_I\); otherwise \(F_J=A'_{J,L}Z_L\). Here \(Z_I\ne0\) by the distinct-clock assumption. When \(I\) is last, these two scalar constraints finish the calculation.

## 3. The one additional reflected comparison

For the remaining orders put \(\gamma'_j=(b'_j s_j^2+h'_j)/2\). The three equations on column \(j\) have coefficient vector \((b'_i s_i,b'_i s_i^2,h'_i)^\top\) for the normalized tap to \(i\), and right hand side
\[
 \big(\gamma'_j,\ b'_j s_j^3/3+h'_jE_{\rm aff}(s_j),\ h'_j\tau(s_j-x)\big)^\top .\tag{4}
\]
The final tap to \(E\) from \(D\) is \(-x\gamma'_D\); on the \(R\)-column the two ordinary readings give the taps to \(D,E\). On earlier columns, subtract their known internal contributions. The ordinary equations then determine the other \(D,E\) taps; the third fixes the tap to \(R\) since \(h'_R=1\).

The original row \(r_2=\gamma(I-C_{\rm diag})A-\gamma(I-C_{\rm diag})^2/4\) belongs to \(K+h\mathcal P_2\), with \(C_{\rm diag}=\operatorname{diag}(c_i)\). Use its normalized readings at \(I,D,E\) to interpolate a quadratic. It must agree at \(C\) with the normalized reading there and at \(t\) with the \(H\)-reading **plus \(\lambda\) times the \(R\)-reading**. These coefficients recover the polynomial part because the two late normalized \(K\)-values are proportional to \((\lambda,-1)\).

If \(I\) is in the middle, the free tap is \(A'_{I,L}\). Increasing it by \(v\) decreases \(A'_{R,L}\) by \(v\), leaving the ordinary rows fixed. Therefore the quadratic comparison at \(L\) changes by \((z-t)v/2\), with unchanged interpolation data at \(I,D,E\) and unchanged \(R\)-reading. Use \(z\ne t\) to fix this tap and impose the other comparison. If \(I\) is first, both of its outgoing taps are fixed by the two forward readings and both comparisons apply.

The two comparisons are affine in \(\mu\): all incoming taps to \(H\) used in their computation are fixed by the forward readings, and the \(R\)-column, whose reading receives the extra factor \(\lambda\), is independent of \(\mu\). All other potential split terms occur in (4) or multiplied by a fixed tap. The replay verifies the affine interpolation (also testing at 2). It then verifies in characteristic zero that the numerator of **each remaining slope coefficient is divisible by the monic version of (2)**. Thus the constant terms after comparison are necessary conditions on \(z,\tau\), not conditions obtained by assuming \(\mu=0\).

| Location of \(I\) in 13–15 | The two equations in \(z\) |
|---|---|
| last | both genuine grade-six forward equations |
| middle | \(F_L=0\), quadratic agreement at \(J\) |
| first | quadratic agreement at \(C\) and at \(H\) |

Clear only the physically proven nonzero factors in (1)–(4), the nonzero honest scales and cardinal entries, and the distinct-clock differences. Reduce the two numerator polynomials coefficientwise modulo the monic (2). At each recorded place of the degree-eight Lobatto field, both degrees in \(z\) and the degree two of (2) survive; the \(z\)-resultant is coprime to (2). Specialization therefore computes the image of the characteristic-zero Sylvester determinant. Its image is invertible modulo (2); the multiplication determinant in the monic quadratic quotient is nonzero after specialization, hence in characteristic zero. No common real or complex solution is possible, even at a slope for which an input leading coefficient in \(z\) vanishes. No root count over a finite field is substituted for this characteristic-zero argument.

**Replay.** Python 3 and python-flint 0.9.0. Fifteen fixed-clock orientations cover all 120 assignments; both relative honest orders are tested for each of the three positions of \(I\).

    sha256sum -c SHA256SUMS
    sha256sum -c PINNED_SIBLING.sha256
    set -o pipefail
    python -B certificate.py | diff -u certificate.expected.txt -

This excludes only physical \(R=16\) in the stated chart, not unrestricted width 19.
