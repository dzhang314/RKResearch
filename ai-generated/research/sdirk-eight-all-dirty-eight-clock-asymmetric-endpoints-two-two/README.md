# 2026-11-28: asymmetric D/S endpoints, both end triples see both D

Assume a strict ten-stage SDIRK method of order at least eight over any characteristic-zero field, with all literal quadratic defects nonzero and exactly eight distinct clocks. In the [eight-clock census](../sdirk-eight-all-dirty-eight-clock-rank/README.md) there are exactly two doubled labels D and six singletons S. Suppose the physical endpoints have types D/S (up to genuine reversal), and each actual three-row end prefix sees both D. **This entire chart is impossible**, without a fourth test, for either possible degree of \(M\) and without assuming that the coefficient \(F\) is odd or nonconstant. The [endpoint ledger](../sdirk-eight-all-dirty-eight-clock-odd-affine-shared-d/ENDPOINT-LEDGER.md) explains the earlier D/D exclusions.

Normalize the diagonal to one and use centered endpoint labels \(a=-h,b=h\), \(h=m-1\ne0\). The front endpoint \(a\) is D, the rear endpoint \(b\) is S, and \(d\) is the other D. In the true rear orientation the offsets of the two D are \(2h,h-d\). The possible rear roles are:

| Rear phase or role | Other D \(d\) | Rear-normalized g at \(a,d\) |
|---|---|---|
| A2: true arithmetic with \(a\) second | \(-3h\) | \(\kappa(2h)/2,\ q_{\mathrm{tap}}(2h)/2\) |
| A3: true arithmetic with \(a\) third | \(0\) | \(q_{\mathrm{tap}}(h)/2,\ \kappa(h)/2\) |
| star: either literal D order | \(3h-2\) | both \(\kappa(2h)/2\) |

Here \(\kappa(w)=1+2w-w^2\), and \(q_{\mathrm{tap}}(w)=-\kappa(w)C(w)/D_0(w)\) is the true arithmetic third ratio, with the same phase factors as in the [first-three paid law](../clock-localized-tail/tied-stage-floor/FIRST-THREE-ROWS-AND-PHYSICAL-LEVEL-OBSTRUCTIONS.md). The front has one S clock \(s\). The other D offset is \(w=d+h\). If the front is A2 (other D second), \(s=2d+h\) and the measured \(g_d,g_s\) are \(\kappa(w)/2,q_{\mathrm{tap}}(w)/2\). If it is A3 (other D third), \(s=(d-h)/2\) and they are \(q_{\mathrm{tap}}(w/2)/2,\kappa(w/2)/2\). If it is a star, \(s=2-2h-d\) and both defects equal \(\kappa(w)/2\), with both literal orders included. No row is sorted by clock. Star physical orders have the same measured data on every label, which suffice because no fourth is used.

## Pair-product projection and the separate A3 exit

Write \(q=L_3-f L_4\), \(f=F/B\), \(D=(t-a)(t-d)\), \(q=D N\). The two D values determine an affine \(f\) independently of any graph denominator:
\[
            f(a)=L_3(a)/L_4(a),\qquad f(d)=L_3(d)/L_4(d).
\]
The denominators at both D are nonzero by the consecutive Legendre coprimality; \(d-a\ne0\) is literal. There is no hypothesis on the intercept or slope. In rear A3, \(d=0\) alone forces \(f(0)=0\), hence \(q\) is odd **only for this branch**. Then \(q(h)=0\), backwards from \(q(-h)=0\). But \(h\) is a singleton not in \(D\), and the all-dirty graph gives \(N(h)\ne0\). This excludes the entire rear A3 branch, also when a front label is already invalid.

For the other six phase pairs, let \(r_a,r_d\) be the measured rear-normalized D defects, and let the actual mirror scale be \(\lambda\ne0\). The front first defect is \(1/2\). The two measured D root products of U give
\[
           J=B\lambda=-2L_4(a)/r_a,\qquad L_4(d)+J g_d r_d=0.
\]
All shown denominators are genuine. This is an exact univariate projection in \(h\); no grouped D mass or graph slope is used.

## Affine trace fit, without cancelling a pivot

Let \(\bar A=\lambda A_2,\ \bar M=\lambda M\). The two paired D sums and the actual front S give
\[
 \bar A(a)=-J(1/2+\lambda r_a),\quad
 \bar A(d)=-J(g_d+\lambda r_d),\quad
 \bar A(s)=\lambda L_4(s)/g_s-Jg_s.
\]
These uniquely interpolate the quadratic and are affine in \(\lambda\). The two actual S reads give \(\bar M(s)=\lambda N(s)/g_s\) and \(\bar M(h)=2N(h)\). They uniquely determine the at-most-linear \(\bar M\), including a zero slope. The all-dirty and distinct S assumptions give their genuine nonzero denominators.

The true S endpoint U and the [uniform trace](../sdirk-eight-all-dirty-uniform-trace/README.md), applied to \(\bar D_3=D\bar M+f\bar A\), are two affine rows \(e_0+e_1\lambda=0\), \(t_0+t_1\lambda=0\). Their determinant \(e_0t_1-e_1t_0=0\) is necessary even when both slopes vanish. The replay verifies that every denominator is supported on true units, including the phase conditions, distinct clock differences, nonzero \(m\), and the graph denominators. It computes the following exact degrees:

| Front, rear | Guarded paired-product \(P(h)\) | Degree of determinant numerator |
|---|---:|---:|
| A2, A2 | 7 | 28 |
| A2, star | 4 | 26 |
| A3, A2 | 10 | 25 |
| A3, star | 8 | 22 |
| star, A2 | 7 | 22 |
| star, star | 4 | 20 |

In each row the checked rational Bézout identity between \(P\) and the reduced determinant numerator is a unit. This proves impossibility over all characteristic-zero coefficient fields, with no numerical or modular filtering. The code also checks that the slope of \(f\) is nonzero on every guarded paired-product factor; that is a consequence of the reduction, **not** an arithmetic assumption. Cases of zero or constant \(F\) are thus also covered. There is no assumption that an unused projection root splits, or that a doubled pure aggregate cannot cancel.

Run **`python check_paired_two_two.py`** with SymPy 1.14 and Python-FLINT 0.8. `emit_lean.py` generates exact integer Bézout scalar source from the six checked pairs. The actual tableau-to-affine-row transfer is a source proof. This does not change the general strict SDIRK8 interval. The next separate D/S counts are (2,1) and (1,2) in the orientation D first, S last; they are not the reflection of one another with that same endpoint orientation.
