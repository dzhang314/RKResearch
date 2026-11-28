# Shared doubled endpoints, both-D openings, nonzero F

Assume a strict ten-stage SDIRK method over a characteristic-zero field of ordinary order at least eight, all ten literal quadratic defects nonzero, and exactly eight distinct clocks. The physical endpoints have the same doubled label and each literal three-row end prefix uses both D labels. This packet excludes the case with \(F\ne0\), with either possible degree for \(M\). It does not exclude the shared-D case when one end sees just one D label.

## Actual phase and product constraints

Coincident normalized endpoint clocks imply \(m=1\) and shared centered D label zero. Let \(d\ne0\) be the other D label. The normalized \(q=L_3-f L_4,\ f=F/B,\) vanishes at zero, so \(f(0)=0\). Since \(F\ne0\), \(f(t)=\sigma t,\ \sigma\ne0\), and its second D root gives
\[
 \sigma=\frac{d^2-3/5}{L_4(d)},\qquad
 R=6/7+1/\sigma-d^2,\qquad
 D(t)=t(t-d),\quad N=q/D=-\sigma(t+d)(t^2-R).
\]
No restriction on repeated roots of \(q\) or \(N\) is added, nor is a canceled D pure mass discarded.

Use the [literal arithmetic and star phases](../clock-localized-tail/tied-stage-floor/FIRST-THREE-ROWS-AND-PHYSICAL-LEVEL-OBSTRUCTIONS.md). The other D offset in the local normalized orientation is \(a=d\) at the front and \(a=-d\) at the rear. There are exactly these three law roles per side (both physical orders in a star):
- A2, the other D second in arithmetic: normalized D defect \(\kappa(a)/2\), S defect \(q_{\rm tap}(a)/2\), original centered S clock \(2d\).
- A3, the other D third in arithmetic: normalized D defect \(q_{\rm tap}(a/2)/2\), S defect \(\kappa(a/2)/2\), original centered S clock \(d/2\).
- Star: D and S each have normalized defect \(\kappa(a)/2\); the original S is \(2-d\) at the front, \(-2-d\) at the rear.

In A2/A2 or A3/A3 the two S clocks equal one another, impossible for two literal singleton occurrences. Other roles retain true nonzero phase, clock difference and graph guards. Both star orders yield the same observed singleton and D data, so none is omitted in the scalar tests.

Let \(\lambda\ne0\) convert a mirror-normalized defect to the original. At the shared D label the true sampled pair is \(1/2,\lambda/2\), so \(\lambda\ne1\) and
\[
        J=B\lambda=-4L_4(0)=-12/35 .
\]
At the other D label let \(g_{Df},g_{Dr}\) be its measurements in the two normalized orientations. The second paired product requires
\[
                  L_4(d)+Jg_{Df}g_{Dr}=0 .
\]
This exact one-variable relation uses no S denominator. After stripping only necessary phase/role factors, A2/star, star/A2, and star/star each have one irreducible quadratic factor; A2/A3, A3/A2, A3/star, and star/A3 each have one irreducible degree-five factor. None is assumed rational or real.

## Rank-safe affine closure

Write \(\bar A=\lambda A_2,\ \bar M=\lambda M\). At the front and paired D reads set
\[
 \bar A(0)=-J(1+\lambda)/2,\quad
 \bar A(d)=-J(g_{Df}+\lambda g_{Dr}),\quad
 \bar A(s_f)=\lambda L_4(s_f)/g_f-Jg_f .
\]
They determine \(\bar A\) as a quadratic affine in \(\lambda\). The actual S reads determine the at-most-linear \(\bar M\) by
\[
         \bar M(s_f)=\lambda N(s_f)/g_f,\qquad
         \bar M(s_r)=N(s_r)/g_r .
\]
Their distinctness is genuine, so these readouts do not require a nonzero slope. The rear U equation gives the second S read of \(\bar A\), \(L_4(s_r)/g_r-J\lambda g_r\). One further affine row is the [uniform paid coefficient trace](../sdirk-eight-all-dirty-uniform-trace/README.md) applied to the scaled paid coefficients: since \(\lambda D_3=t(t-d)\bar M+\sigma t\bar A\),
\[
        \bar d_1=-d\,\bar M(0)+\sigma\bar a_0,\qquad
        \bar d_3=\bar M'+\sigma\bar a_2 .
\]
There is no division by an individual or grouped D mass. Work in each exact algebraic coefficient quotient of the paired-product polynomial. A nonzero affine coefficient gives the only possible \(\lambda\), which must pass both rows. If all affine coefficients vanish, their constants are tested without canceling any; compatible rank zero would be an unresolved chart and is asserted absent. Every phase pair fails the exact affine tests, before any actual fourth need be imposed. The checker retains the zero-scale and physically duplicated endpoint branches explicitly.

Together with the [opposite polynomial](../sdirk-eight-all-dirty-eight-clock-odd-affine-both-d/README.md) and [opposite linear](../sdirk-eight-all-dirty-eight-clock-odd-affine-both-d-linear/README.md) cases, the condition **both physical endpoints D and \(F\ne0\) requires at least one actual three-row end prefix with only one D label**. Constant nonzero \(F\) could not give two physical D endpoints at all.

Run **SYMPY_GROUND_TYPES=flint python check_shared_double_opens.py** (SymPy 1.14, Python-FLINT 0.8). This is a scoped source proof and exact replay, not an end-to-end Lean theorem or a general stage-floor increase.
