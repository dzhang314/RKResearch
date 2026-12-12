# The remaining equal-clock mixed pair has a two-parameter inlet

**Theorem.** In the same real width-nineteen aligned shared-affine six-quiet core with \(Bv=0,\lambda=\mu=0\), suppose 7 is raw and 8 and 9 are raw then clean at a common normalized clock \(a\). The true raw amplitude \(V=V_8\), the two harmonic invariants \(S+R,SR\), the original tap \(A_{98}/t\) and the clean ninth driver all are rationally determined by \(t=c_3\) and \(a\), with every denominator guarded. No equal-clock exclusion is claimed here. The [distinct-pair reconstruction](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-raw-seven-distinct-mixed-clock-recovery/README.md) is separate. Unrestricted real ERK12 remains **19–20**. This uses exact original-row identities, not native Lean.

## 1. The same-clock tap is nonzero

Use the five actual old columns from the [raw-seventh inlet](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-zero-marker-raw-seven-mixed-inlet/README.md), with \(S=X_6,\ R=X_7\). Write \(e=S+R,\ h=SR,\ q_2=4-2e+h\), and \(f(X)=X^2(2-X)\). The guard \(a\notin\{0,1,2,S,R\}\) uses the original raw-label distinctness and the freshness of its clean peer. Also \(V\ne0\) and \(d_a=V-f(a)\ne0\) by the uniform cubic.

With \(T(X)=3X^2-15X+20\), raw8 calibrates the true slope of \(F_+=X^5+X^2V\) as \(2a(a-2)^2/(V+aT(a))\). The denominator is nonzero because the actual raw calibration coefficient is nonzero. At clean9 at the same clock the remaining base residual is
\[
             -\frac{a^3(a-2)^3 V}{6(V+aT(a))}\ne0 .
\]
The only new paid tap is the original \(\tau=A_{98}/t\) to raw8. Its coefficient in that equation is
\[
 \frac{(a-2)d_a}{2(V+aT(a))}
       \left[2(a-1)V+a^2J(a)\right],\qquad J(a)=a^2-6a+10 .
\]
The nonzero base residual forces both \(\tau\ne0\) and \(2(a-1)V+a^2J(a)\ne0\). The \(F_0=X^5\) equation must give the same tap. The exact determinant after eliminating it is, up to the nonzero factor \(-a^2(a-2)^3d_aV/(24(V+aT(a)))\),
\[
                    Vq_2+a^2(e-2)-2(a-1)h=0 .
\]
The corresponding original driver, not the raw8 donor's advance mistaken for its input, is
\[
 W_9=-\frac{a^4J(a)(V+aT(a))}{12[2(a-1)V+a^2J(a)]},
 \qquad
 \tau=\frac{a^3(a-2)^2 V}{3d_a[2(a-1)V+a^2J(a)]}.
\]

## 2. The actual clean marker fixes \(V\), then the harmonic data

The shared host peers are at 15 and 16, so the early clean ninth is nonhost. Set \(u=P_\eta(ta)/P_\eta(2t)\), where \(P_\eta(X)=D_5(X)/(X-\eta)\) and the nonzero denominator is earned by clean5. The actual clean marker gives \(W_9=-2au/3\). Inserting the actual driver gives the linear equation
\[
       [16(a-1)u-a^3J(a)]V+a^2J(a)[8u-a^2 T(a)]=0.
\]
The two coefficients have resultant \(-40a^4(a-2)^3J(a)\) in \(u\), a nonzero real number. Thus the coefficient of \(V\) cannot vanish at an actual tuple, and \(V\) is determined. This argument uses the actual marker calibration rather than generic inversion at a potentially singular clock.

Write \(e=2+(h-q_2)/2\) in the exact grade determinant. It gives
\[
 h=\frac{a^2-2V}{(a-2)^2}q_2.
\]
Now the true raw amplitude also satisfies \(V=f(a)-4(a-1)(a^2-ea+h)/q_2\). Its substitution yields
\[
 q_2=-\frac{4a(a-1)(a-2)^2}{(5a-6)V+a^2(a-2)^2-4a(a-1)} .
\]
The numerator is nonzero, so the displayed denominator is forced nonzero, including at \(a=6/5\). This determines the harmonic sum and product and the genuine two new columns for later clean10. The original raw8 marker and later clean rows are still needed to exclude this inlet.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
