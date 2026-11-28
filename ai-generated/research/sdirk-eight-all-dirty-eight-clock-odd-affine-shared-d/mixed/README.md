# Shared-D endpoints: the mixed end count is impossible

Consider the [shared doubled endpoint setup](../README.md), over any characteristic-zero field. There are ten all-dirty physical rows, exactly eight distinct clock labels, the same D label at both physical endpoints, and \(F\ne0\) in the paid curve. Assume exactly one literal end triple sees the other D. This excludes the entire mixed \((2,1)\) and \((1,2)\) chart for both possible degrees of \(M\). It does not use a fourth-row placement or assume any grouped mass is nonzero.

Reflect genuinely if necessary so that the front triple sees both D. The common endpoint forces \(m=1\) and centered D labels \(0,d\) with \(d\ne0\). The graph is \(g=N(t)/M(t)\) at singletons, where
\[
  L=L_4,\quad \sigma=(d^2-3/5)/L(d),\quad R=6/7+1/\sigma-d^2,
  \qquad N(t)=-\sigma(t+d)(t^2-R).
\]
Here \(L(d),\sigma\ne0\), even if the consecutive-polynomial projection has repeated roots. A singleton avoids the zero of \(M\), and because it is all-dirty it also avoids each zero of \(N\). Let \(\lambda\ne0\) take a mirror-normalized defect to the original. At the common D the two true residuals are \(1/2,\lambda/2\), distinct; so \(\lambda\ne1\) and the shared U pair gives \(J=B\lambda=-4L(0)=-12/35\).

## No rank pivot in the unknown affine scale

In the front triple let \(x\) be the S clock and \(g_x,g_d\) the actual measured defects at \(x,d\). The true phase is A2 (other D second), A3 (other D third), or star (either literal D order). They are exactly the three roles in the [both-D source](../README.md). In the rear triple let \(y,z\) be the original singleton clocks and \(g_y^*,g_z^*\) their mirror-normalized defects: true arithmetic uses \(-u,-2u\), true star uses \(-u,u-2\). These clocks are distinct from each other, from \(x\), and from both D. For a star the two measured defects agree; the genuine orientation is retained by letting \(u\) be the actual second offset, not by imposing a sign or sorting rows.

Set \(\bar M=\lambda M,\ \bar A=\lambda A_2\). At the two rear S, the actual graph gives the affine fit
\[
             \bar M(y)=N(y)/g_y^*,\qquad \bar M(z)=N(z)/g_z^*.
\]
These determine the constant and linear coefficients uniquely **even if the slope is zero**. The front actual S then gives \(\lambda=g_x\bar M(x)/N(x)\) with a genuine denominator. At \(0,d,x\) the shared pairing and front paid U reads give
\[
 \bar A(0)=-J(1+\lambda)/2,\qquad
 \bar A(d)=\lambda L(d)/g_d-J g_d,\qquad
 \bar A(x)=\lambda L(x)/g_x-J g_x.
\]
These three distinct clocks uniquely fit \(\bar A\) as a quadratic; no second physical D copy is assigned a chronological location. It simply has nonzero defect \(-\lambda L(d)/(Jg_d)\) by the other paid product, and must differ from the measured \(g_d\). There is no division by a canceled grouped D mass or by a value of \(M\) on D.

Now check both rear U reads, namely \(\bar A(t)=L(t)/g_t^*-J\lambda g_t^*\) at \(t=y,z\), and the [uniform trace](../../sdirk-eight-all-dirty-uniform-trace/README.md). In the scaled coefficients \(\bar D_3=t(t-d)\bar M+\sigma t\bar A\), this trace is
\[
 \frac{25}{3}\bar d_3+\frac{80}{9}\bar d_1
  -\frac{35}{12}\left(5\bar a_0+\frac{13}{3}\bar a_2\right)=0,
 \quad \bar d_3=\bar M'+\sigma\bar a_2,\quad
       \bar d_1=-d\bar M(0)+\sigma\bar a_0.
\]
Thus only \((d,u)\) remain. The checker verifies denominator support and strips only genuine phase, distinct label, nonzero scale and physical pair factors.

| Front phase | Rear phase | Exact nominal \(u\)-resultant degrees in \(d\) after true \(d\) factors |
|---|---|---|
| A2 | arithmetic | 80, 81 |
| A2 | star | 29, 35 |
| A3 | arithmetic | 77, 90 |
| A3 | star | 29, 35 |
| star | arithmetic | 51, 39 |
| star | star | A constant rear S contradiction, no projection needed |

The two exact \(d\) polynomials in each projected row have gcd one over \(\mathbb Q\). Nominal resultants are necessary at every actual point even at leading degree loss; no resultants are used as a denominator or as a generic rank claim. Thus this excludes every characteristic-zero coefficient field, not just rational or real roots. Combined with the earlier shared \((2,2)\) exclusion, any residual shared-D chart must have a singleton in both next positions on each end.

Run **`python check_shared_mixed.py`** with Python-FLINT 0.8 and SymPy 1.14. The [portable scalar](../../../lean/RKCert/Research/SDIRKEightSharedDScalar.lean) proves the shared pair product and scale transfer independently; the finite elimination and rooted-order transfer are exact source proofs, not an end-to-end Lean theorem. This is a stage census, not a change to the unrestricted SDIRK8 interval.
