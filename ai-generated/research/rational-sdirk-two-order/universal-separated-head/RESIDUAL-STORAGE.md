# A same-clock residual form for centered SDIRK

The same exact tableau can behave differently when its coefficients are stored and evaluated in a different form. Here the data are the actual centered tableaux from [the shared retained-block replay](README.md), not fitted surrogates. The residual form improves the order-12 examples below. It does not make the tested order-15 tableau numerically usable in binary64.

## Exact change of variables

In one lift, write \(D\) for the retained decoder, \(T\) for evaluation at the new clocks, \(S\) for the strictly lower triangular part of the new block, and \(K\) for the old-stage moment correction on the pin rows. A pin is a late stage whose clock also occurs among the head stages. Use the actual head at its clock as a reference, including any retained head from the same frozen decoder. On pin rows the old feed is \((TJ-(\gamma I+S)T)D+K\). The matching head uses the row of \(T(J-\gamma I)D\) at that clock.

Let \(\mathbf F\) be the old right hand sides and \(\mathbf H\) the right hand sides of the matching heads, read at every new clock. For each pin \(i\), define
\begin{equation}
 \Delta_i\coloneqq Y_i-Y_{\mathrm{head},i},\qquad
 r_i\coloneqq f(t_i,Y_{\mathrm{head},i}+\Delta_i)-f(t_i,Y_{\mathrm{head},i}).
\end{equation}
Set \(r_i=0\) on head rows. Subtracting the head and pin stage equations at their common time gives
\[
 \boldsymbol\Delta/h=K\mathbf F+S(\mathbf H-TD\mathbf F)+S\mathbf r+\gamma\mathbf r
 \qquad\text{on the pins}.
\]
Thus the already solved pins enter through \(S\); only the term \(\gamma r_i\) is implicit at the current pin. For a vector ODE this is still a vector stage solve, not a scalar equation. If \(\boldsymbol\alpha\) denotes the unsplit head quadrature weights and \(w_i\) the original pin weights, the output increment is exactly
\[
 h\left(\sum_{\mathrm{heads}\ x}\alpha_x H_x+\sum_{\mathrm{pins}\ i}w_i r_i\right).
\]
It is the same nonlinear method on corresponding stage-solution branches, not a linear-only transformation. This derivation applies to the matching centered common-decoder lifts. It is not an assertion about arbitrary SDIRK tableaux or the Lean construction's different terminal lift.

For storage, evaluate inputs as differences from \(f_0=f(t_0,Y_0)\), adding back the exact scalar clock term in each stage and \(hf_0\) in the output. The exact identities \(D\mathbf1=\mathbf e_0\), \(K\mathbf1=0\), and \(\sum_x\alpha_x=1\) justify this evaluation. If the right hand side is constant, these differences are literally zero even when the stored factors are rounded independently. The only remaining error is arithmetic in the base stage or output increment. A general right hand side requires the additional reference evaluation and a choice of how to evaluate the residual.

## Matched storage and arithmetic checks

Run `python -B residual_storage.py 12 15` in this directory. The generator records its own factors on request. The linear test verifies the physical-row factor identity and equality of every exact rational stage and output at the tested points, then rounds coefficients to nearest dyadic values and solves **exactly** over the stored fractions. It reports the separate stage-coefficient error and the incremental effect of rounding output weights on those stored stages. For the quadratic test \(y'=y^2,\ y(0)=1\), compare the selected sequential quadratic roots at 90 and 140 decimal digits with exact and rounded coefficients, then execute in binary64. The full-factor binary64 run either uses the analytic difference of squares or subtracts the two RHS values directly. The nonlinear high-precision runs are numerical checks, not validated intervals or a claim about all possible branches.

At \(z=-1/128\) the table gives the signed change in the scalar linear output from **stage coefficients alone** rounded to 53 significand bits; output weights are exact in each representation.

| Order | Raw matrix | Anchored matrix | Factored pins | Factored pins and feeds |
|---|---:|---:|---:|---:|
| 10 | −1.61e−10 | −7.19e−12 | −1.80e−14 | +7.02e−19 |
| 12 | −5.73e−11 | −2.57e−12 | +8.76e−15 | +1.10e−19 |
| 15 | −3.55e+6 | −1.51e+5 | −3.33 | −39.20 |

For the order-12 quadratic test at \(h=-1/128\), the full-factor binary64 output differs from the exact-coefficient, high-precision **same-method** output by about \(2.48\cdot10^{-17}\), compared with \(-1.94\cdot10^{-11}\) for the raw binary64 tableau. At order 15 and the same step, the sequential quadratic solve encounters a negative discriminant already with the exact coefficients. At the smaller step \(h=-2^{-20}\), the exact-coefficient solve succeeds, but the stored binary64 matrix and full factors both encounter negative discriminants and the anchor-only and pin-only outputs have large errors. These are not estimates of the error relative to the ODE's exact flow. The raw-tableau stage discriminants can also be checked independently with `python -B residual_storage.py --interval-only`: this propagates exact outward dyadic intervals for the selected roots and proves the stated negative discriminants at order 15. It does not rule out other choices of earlier roots.

Increasing storage precision helps the linear case at small \(|z|\) (for order 15 at \(z=-1/128\), about \(3.06\cdot10^{-12}\) stage-storage error with 80-bit full factors and exact arithmetic), but neither that storage test nor identical exact stability functions imply accurate binary64 execution or reliable nonlinear stage solves.
