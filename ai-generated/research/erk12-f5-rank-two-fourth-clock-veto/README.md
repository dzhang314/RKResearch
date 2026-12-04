# A fourth-clock gate for the regular rank-two F5 Jacobi sheet

This is a pure necessary gate for the regular rank-two augmented transfer and an exact veto on **one** previously certified early seed. It does not exclude all choices with \(b=1/5\), all rank-two continua, or unrestricted nineteen-stage tableaux.

Use the notation and hypotheses of the quadratic rank-two packet. In particular, on the honest rows the literal scalar input is \(g(T)-6g(0)U(T)\) for \(g\in(1-T)P_4\), with
\[
 L(T)=A_* K(T)k_5(T)/R(T),\qquad
 U(T)=A_* (\beta T+\alpha)(T-1)k_5(T)/R(T).
\]
After the rough input is removed, its vector \(X\) must have honest values
\[
 X_i=Jg(T_i)-6Jg(0)U(T_i)+(c_g+d_g T_i)L(T_i).
\]
The exact first-three seed \(b=1/5,\,x\approx0.6923767147816734,\,y\approx-0.1946295997910154,\,a\approx0.4417343567769985\) has already been verified to satisfy this necessary transfer on its first three rows. All three honest scores and the three \(L\) values are nonzero there.

Choose a basis for augmented polynomial inputs that vanish at the first three honest donor sites. With \(g=(T-1)s\), those requirements read \(s(t)=-6U(t)s(0)/(t-1)\) for \(t=b,x,y\). This is a two-dimensional kernel: take \(s_1=T(T-b)(T-x)(T-y)\) and take the cubic \(s_2\) specified by these three values and \(s_2(0)=1\). For each \(g_\ell=(T-1)s_\ell\), the first three values of \(X\) are zero by causality, with the rough input already removed. Determine \(c_\ell,d_\ell\) from \(b,x\); the checked first-three transfer gives the same zero at \(y\). If a fourth honest donor is present, its output for each of these inputs must likewise vanish, since it has no earlier nonzero honest inputs.

Multiply the predicted output by \(R(T)/(T-1)\). The resulting exact polynomial is
\[
 F_\ell(T)\coloneqq
  R(T)\frac{Jg_\ell(T)}{T-1}
   +A_*k_5(T)\bigl[T(c_\ell+d_\ell T)-6Jg_\ell(0)(\beta T+\alpha)\bigr],
 \qquad \deg F_\ell\le7 .
\]
It vanishes at \(b,x,y\) and at zero: use \(k_5(0)=-1\) and \(R(0)=6\alpha A_*\) for the latter. Thus \(F_\ell/T(T-b)(T-x)(T-y)\) is a polynomial of degree at most three. The fourth honest clock (nonendpoint, distinct from the previous clocks, and with \(R\ne0\) on the regular sheet) **must be an additional root common to these two polynomials**. This is a finite fourth-clock condition after the first-three compatibility has already been earned; it requires no fitter for later taps.

For the pinned early seed, the standalone outward-rounded replay `erk12-f5-rank-two-fourth-clock-veto-20261204.py` recertifies the algebraic \(x,y\) box, reconstructs the exact rough and affine formulas, and checks the four exact divisions with their guarded interval evaluation. Both resulting polynomials are genuine cubics. The determinant of their \(6\times6\) Sylvester matrix lies in \((-8227.68525,-8227.68524)\). This nonzero resultant excludes even a complex shared additional root, hence proves that this exact early seed cannot continue onto a fourth honest stage under the required augmented transfer. It does not contradict that seed's actual order-six construction, since that construction did not assert the high-order transfer outside its first three sites.
