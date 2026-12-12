# With a linear nonzero-intercept \(M_3\), eighth and ninth cannot have distinct abscissae

**Theorem.** In the real strict nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=hP_1(c)\ne0,\ \lambda\mu\ne0,\ N_1=\nu X\ne0\), suppose \(M_3\) is genuinely linear with \(M_3(0)\ne0\). Then physical stages 8 and 9 have the same abscissa. This includes cases when a base pole cancels at an old or new clock. It does not exclude the equal-abscissa branch or higher-degree \(M_3\). Unrestricted real ERK12 remains **19–20**. Written characteristic-zero proof with exact arithmetic replay, not native Lean.

## 1. The original harmonic data without a division by a head marker

Use the [physical first-six normalization and paired exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-linear-intercept-paired-exit/README.md), with \(t=c_3\ne0,\ x=c/t,\ V=v/v_3,\ W=w/(t^2v_3)\), and \(A=D_5(2t)\ne0,\ B=D_5(t)\). The normalized nonterminal marker off dirty stage 2 is \(P=mV+XW\), where
\[
  P=-\frac{4XD_5(tX)}{3A},\qquad m=\frac23+\frac{2A+4B}{3A}(X-2).
\]
Literal1 is \(h\)-active because \(M_3(0)\ne0\), so \(P_1(0)=R_3(0)=0\); every numerical origin has true \(V=0\). The [radial pole budget](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-nonzero-marker-must-be-radial/README.md) makes physical \(3,\ldots,18\) active and fills both peers of clock 2 at 4 and 5.

By the paired exclusion and the [original compensated inlet](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-one-nonfixed-primitive-exit/README.md#1-the-actual-harmonic-inlet-and-where-the-parameters-enter), the clock \(S=X_6\) is harmonic: \((V_6,W_6)=(f(S),w_h(S))\) with \(f=X^2(2-X),\ w_h=X^2(X-1)(3X-7)/3\). The fifth paid compatibility at seventh is \((X-S)(X-2)(V-f)=0\), so the distinct seventh \(L=X_7\) is also harmonic, has zero sixth-stage tap, and \(W_7=w_h(L)\). Neither harmonic label is 0 or 1, because their local \(V,W\) would reproduce literal1 or physical3; neither is 2 by the filled pair. These are the actual inputs to the five-column inverse.

In this inverse the older-driver read is
\[
 W_0(X,V)=\big[-X^3(3X^2-15X+20)+(14-3X^2-3X)V\big]/12.
\]
Its substitution in the true marker gives \(D(X)V=N(X)\) at a base receiver off 2, where
\[
 D=-3X^2-9X+d_0,\quad d_0=4+16B/A,\qquad
 N=\frac{12P+X^4(3X^2-15X+20)}{X-2}.
\]
The displayed polynomial division follows from the early pair, regardless of a root of \(D\). In particular we use this identity **without dividing by \(D(X)\)** at any actual receiver. Its harmonic difference is
\[
        N-fD=\frac{X(X-1)H_t(X)}{A},
\]
where
\[
\begin{aligned}
 H_t(X)={}&-2112 t^5 X^3
 -12(4752t^5-5720t^4+2400t^3-480t^2+40t-1)X^2\\
 &+4(9504t^5-13200t^4+7200t^3-1920t^2+200t-7)X+8.
\end{aligned}
\]
Thus \(H_t\) has the two actual roots \(S,L\) and a leftover root \(r\), possibly repeated, with \(r\ne0\) by the constant term. Put \(Q=(X-S)(X-L)\), \(e=S+L,\ j=SL,\ Q_2=Q(2)\), \(U=7e-3j-16,\ \gamma=20-8e+3j,\ \xi=(e-2)/j\). The original active-origin square calibration at \(0,1,2,S,L\) gives \(U\ne0\) and
\[
        \mathcal R=f+2X(X-1)(X-2-U)/U,\qquad q=6Q_2 X/U.
\]
Here \(j,Q_2\ne0\) by the two harmonic guards. Let \(a=-2112t^5/A\) and \(J_1=a(X-r)\), so \(N-fD=X(X-1)QJ_1\).

## 2. Both original slope equations survive a canceled marker

The eighth is a base receiver. It cannot have clock 0 (the actual \(V=0\) and old \(W=0\) duplicate the literal origin) or 2 (filled). Its head is nonharmonic: the square residual of a harmonic head equals \(2X^3(X-1)Q/U\); at the old labels \(1,S,L\), the harmonic value together with \(W_0\) would repeat the actual old local features. This conclusion does **not** assume the clock is fresh: a different head at an old clock is tested below. Write \(g=V-f(x)\), so \(g\ne0\). The original combined test has \(D_+=-x(x-2)^2g/6\ne0\), earning calibration and the [actual adjacent-tap equation](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-zero-marker-raw-seven-mixed-inlet/README.md#3-a-compensated-commutator-controls-the-ninth-tap). If ninth uses a different clock, its tap to eighth is zero. It then obeys the same base eligibility and nonharmonicity arguments.

Suppose now \(y=X_8\ne z=X_9\). For each of the two original receivers define \(Z=x(x-1)Q(x)/g\). By its marker,
\[
                      D(x)=ZJ_1(x).
\]
Here no inversion of \(D\), \(J_1\), \(Q\), or \(x-1\) is used. Let \(\pi=yz,\ s=y+z,\ \mathcal T=X^2-sX+\pi\). The same [original compensated slopes](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-active-generic-distinct-ninth-exit/README.md#2-reduce-the-two-square-equations-to-a-cubic-independent-of-the-pole) are equal between both receivers, because both satisfy their three true grade-six equations with the same calibrated coefficients. The first is equality of \(R_F=D_0/D_+\), with
\[
        R_F(x)=\frac{2x^2+(2-3e)x+3j}{2x(x-2)} ;
\]
cross-multiplication at the distinct clocks gives \(s=2+\xi\pi\). For the second, the [actual common calibration coefficient](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-active-generic-same-ninth-exit/README.md#1-two-exact-equations-from-the-equal-clock-tap) has
\[
 K=K_f+K_Vg,\quad K_f=-\frac{x^2(x-2)(x-1)Q(x)}{3Q_2},\quad
 K_V=\frac{(x-2)(14-3x^2-3x)}{12}+\frac{(x-1)(3x-7)}{3}+
                         \frac{(x-1)Q(x)}{3Q_2}.
\]
The exact identity
\[
  Q_2 K/D_+=\frac{2Z-\gamma/2}{x-2}-\frac23R_F-3e+\frac32j+\frac{14}3
\]
shows that \(Z=\ell(x-2)+\gamma/4\) at both original receivers for one common \(\ell\). This uses \(g\ne0\) and \(x\ne0,2\), but still no uniform marker division. Multiplying the true square expansion by the appropriate powers of the already nonzero \(g,x\) gives \(2xZ^2+A^\sharp(x)Z+U(x-1)Q(x)=0\), where
\[
 A^\sharp=(-10e+9j/2+20)X^2+(25e-21j/2-52)X-j.
\]
For example, the true square times \(U\) is \(2x^3(x-1)Q+xA^\sharp g+Ug^2=0\); multiply by \(Z/(xg)\). Therefore \(\mathcal T\) divides the same cubic
\[
         2XZ^2+A^\sharp Z+U(X-1)Q,\qquad Z=\ell(X-2)+\gamma/4
\]
as in the earlier active affine proof. This argument also applies when \(Z=0\).

## 3. Eliminate the reused harmonic labels and the two other cubic branches

If \(\pi=j\), the first secant gives \(s=e\), so the original later clocks are \(S,L\). At each \(Z=0\), hence \(D(S)=D(L)=0\). Since \(D\) is quadratic, \(D=-3Q\), giving \(e=-3\). Both later clocks make the second slope equal, but it would take the values \(-\gamma/[2(S-2)]\) and \(-\gamma/[2(L-2)]\); hence \(\gamma=0\). Thus \(j=-44/3\) and \(D=-3X^2-9X+44\). The two coefficients of the exact remainder of \(H_t\) by that polynomial have constant gcd in \(t\), contradicting both true harmonic roots. This guards \(\pi\ne j\) without presuming absence of a canceled pole.

For \(\pi\ne j\), use the [remainder factorization for the same cubic](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-active-generic-distinct-ninth-exit/README.md#3-exact-factorization-all-exceptional-branches). It forces either \(\ell=\gamma/4\) or the exceptional harmonic anchors \(\{4,5/2\}\). This is characteristic-zero coefficient algebra using just \(j,Q_2,U\ne0,\ \pi\ne j\), verified by the exact identities in this replay. The exceptional anchors are impossible because the exact gcd of \(H_t(4)\) and \(H_t(5/2)\) is constant. In the remaining case the same remainder forces \(C\pi+L_*=0\), where
\[
  C=j(112\xi^2-90\xi+18)+18-44\xi,\qquad L_*=j(15-36\xi)+12 .
\]

## 4. Scale elimination without a leading-coefficient assumption

Since \(\ell=\gamma/4\), the identity \(D=ZJ_1\) at both receivers makes
\[
               P_{\mathcal T}=4D-\gamma a(X-1)(X-r)
\]
divisible by their monic \(\mathcal T\). If \(L_e,L_s,L_p\) are its quadratic, linear and constant coefficients, then \(P_{\mathcal T}=L_e\mathcal T\), including the case when \(P_{\mathcal T}=0\). Comparing coefficients yields
\[
       -L_s-2L_e-\xi L_p=0,\qquad C L_p+L_*L_e=0.
\]
No leading coefficient, unknown tap or \(C\) is inverted. Use the exact Vieta formulas \(j=1/(264t^5r)\) and \(e=-[X^2]H_t/[X^3]H_t-r\). The only divisors of the substituted expressions are products of known nonzero \(t,r,A\) and rational constants. Take the two ordinary resultants in \(r\) against \(H_t(r)\) after clearing those divisors. The exact resultant degrees in \(t\) are 45 and 65, and their monic gcd is \(t^{22}\). Every actual solution zeros both, contradicting \(t\ne0\). No coefficient-field sampling or finite-residue hypothesis is used. This excludes distinct original eighth/ninth clocks only.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
