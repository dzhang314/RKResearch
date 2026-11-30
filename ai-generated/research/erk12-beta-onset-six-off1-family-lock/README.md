# The movable off-one quasiorthogonal rank-15 family has no distinct regular continuation

This is a scoped real width-20 obstruction, not a general ERK12 bound. It extends the fixed anchored low continuation lock in erk12-beta-onset-six-off1-paid-pair to the **entire** moving two-copy family, with no small-neighborhood restriction. The positive companion remains an independent exact order-eight witness.

## Actual hypotheses and the two residual moment alternatives

Keep the old seven-row B6 bank scaled by \(e\), append its truthful B6 row at \(e\), truthful B5 at \(x=e/2\), truthful B5 at the off-endpoint \(y\), then the causally required regular row \(d\), then the second physical \(y\). The size-six mode on other regular rows is the polynomial
\[
 K(X)=\frac{X}{X-y}\left(L_6(X)-\frac{L_6(y)}{L_5(y)}L_5(X)\right),
\]
where \(L_n\) are monic orthogonal for \(X\,dX\) on \([0,1]\); \(L_5(y)\ne0\), \(K(e)=0\), and \(K(x)\ne0\). Both \(y\) anomaly sheets and the six old values are independent in true V7: the actual model on the first nineteen rows is \(P_{\le6}\) on eleven regular sites plus those eight hidden axes. Require the real regular clocks to be distinct and different from \(y,1\); the only duplicated effective clock is \(y\), and row 20 has clock 1. The true old output weights off these scalar coordinates are zero as in the companion. No sign assumption or \(bA=p\) premise is used.

By the actual V10 cardinal argument in the companion, the true through-V7 response off the \(y\) pair must be a polynomial of degree at most seven, and through V8 at most eight. Next write \(s,r,t,u\) for the next four distinct regular stages after row 12. The true through-seven grade-zero quotient inputs vanish on both earlier \(y\) coordinates, so their needed shifted measure is
\[
 \Psi(P)=\ell_1(P)-\omega P(y),\qquad
 \ell_k(P)=\int_0^1(1-X)^kP(X)\,dX,
\]
with \(\omega\) the actual pooled shifted mass. No assumption on its sign or value is made. The scalar grade-seven read on \(G=Z_4(X-s)(X-r)\), \(Z_4=X(X-e)(X-x)(X-d)\), is necessarily \(\kappa (X-t)G\). The shifted V7/V8 recurrence forces \(u=t\) unless the original quotient moments \(g_j=\Psi(X^jG)\) have \(g_0=g_1=g_2=0\) or \(g_0=g_1=g_2=g_3\). The preceding true V7 input \(B=Z_4(X-s)\), and its W0 or W1−W0 read, respectively eliminate the remaining preceding defect: either \(\Psi(X^jB)=0\) or \(\Psi((1-X)X^jB)=0\) for \(0\le j\le3\). See the companion for the detailed chronology and singular amplitudes; this argument is independent of \(e,x,y,d\) except for the stated guards and ordinary distinctness.

Multiplying these true moment tests by \(X-y\) removes the only adjustable atom. A necessary exact condition is
\[
 \ell_k\!\left(X^j\,X(X-e)(X-e/2)(X-y)(X-d)(X-s)\right)=0
 \quad(j=0,1,2)
\]
for one of \(k=1,2\). The rest of this packet eliminates these conditions together with the actual causal ingress.

## Three finite polynomial tests

Set
\[
 A(X)=X(X-e)(X-e/2)(X-y),\quad M_j=\ell_k(X^jA).
\]
The necessary three equations say that the \(3\times3\) Hankel \((M_{i+j})_{0\le i,j\le2}\) kills the vector \((ds,-d-s,1)\). Thus its determinant \(H(e,y)\) is zero, including all singular lower minors. Also, if \(N_j=M_{j+1}-d M_j\), the three equations say \(N_{j+1}=s N_j\). In particular \(R(e,y,d)=N_0N_2-N_1^2=0\) without dividing by any first moment.

Let
\[
 Q_0(X,y)=\frac{L_6(X)L_5(y)-L_5(X)L_6(y)}{X-y},\qquad
 Q(e,y)=Q_0(e,y).
\]
One has \(Q(e,y)=0\) because the fixed regular row \(e\) must be truthful through six. The true first-ten-zero primitive line at \(y\) can be represented by
\[
 P(X)=X^2(X-e)^2\bigl(3y(y-e)-2X(X-e)\bigr).
\]
Indeed the two primitive basis functions \(P_0=X^2(X-e)^2\), \(P_1=X(X-e)P_0\) give \(P'_1(y)P_0-P'_0(y)P_1=y(y-e)(2y-e)P\), and the scalar factor is nonzero on the guarded clocks. The original causal condition at \(d\) is
\[
 G(d)=P(d)\,(e/2)Q_0(e/2,y)-P(e/2)\,d\,Q_0(d,y)=0 .
\]
Its obvious \(X(X-e/2)\) factors are joined by \(X-e\) on \(Q(e,y)=0\). The checker performs monic division by all three, verifies the exact remainder is a multiple of \(Q(e,y)\), and calls the resulting cubic \(G_3(e,y,d)\). The actual \(d\) is distinct from those three, so \(G_3(e,y,d)=0\) is necessary.

## Exact coefficient-field elimination

For each \(k=1,2\) the exact resultant \(\operatorname{Res}_Y(Q,H)\) has primitive irreducible degree 45. Hence any candidate \(e\) creates the corresponding algebraic coefficient field (all possible complex and real embeddings are addressed simultaneously; no choice of real box is being hidden). The pure \(d\) projection of the remaining necessary conditions is \(\operatorname{Res}_D(G_3,R)\), with degrees 30 and 20 in \(e,y\). It follows that \(y\) must be a common root of all three polynomials \(Q,H,\operatorname{Res}_D(G_3,R)\) in that coefficient field. Polynomial gcd is exact: the first two give a degree-one gcd, and adding the third gives degree zero. This holds in both moment types. Neither resultant is treated as sufficient, and no division by a candidate's lower moment or by a possible resultant factor is used.

Thus no guarded continuation of the stated two-copy quasiorthogonal family can be an ordinary twelve tableau. Other genuinely different low rank profiles, extra regular repetitions, and a different terminal clock are outside this result.

## Replay

    SYMPY_GROUND_TYPES=flint python3 -B check.py
    sha256sum -c MANIFEST.sha256

Requires Python 3 and SymPy; python-flint accelerates the exact coefficient-field arithmetic. The old positive fixture and the original high chronology are documented independently in the anchored companion.
