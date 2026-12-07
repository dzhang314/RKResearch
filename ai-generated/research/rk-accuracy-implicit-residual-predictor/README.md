# A posteriori residual recomputation for actual implicit RK arithmetic

Status: independent written math/source audits and exact interval replay. This is a contextual diagnostic on the existing rotating monotone trajectories, **not a new intrinsic score or ODE count**. It identifies which information is missing when trying to predict realized implicit arithmetic error from a tableau.

## 1. A signed error estimate and an exact output-policy invariant remainder

Fix a stored tableau \(A,b,c\) and a native input \(y\). Write \(g_i=-f(t+c_i h,\cdot)\), with stage equations
\[
 F(Y)=Y-\mathbf1 y+hAg(Y)=0.
\]
Let \(U\) be the actual approximate stage array produced by the native solver, \(Y_*\) the selected exact stored-coefficient root, \(r=F(U)\), \(e=U-Y_*\), and
\[
 G=\operatorname{diag}(Dg_i(U_i)),\quad J=I+hAG,\quad Z=J^{-1}r .
\tag{1}
\]
The predicted signed stage-output error is \(-h b^\top GZ\) for direct weighted slopes, and \(\ell^\top Z\) for the stage reconstruction when \(\ell^\top A=b^\top\). These are exact for every invertible linear stage system, including noncommuting time-varying linear generators.

There is a precise nonlinear remainder. With \(\mathcal R=g(U-e)-g(U)+Ge\),
\[
 J(e-Z)=h A\mathcal R,\qquad
 d_{\mathrm{weighted}}-\widehat d_{\mathrm{weighted}}
     =h b^\top(I+hGA)^{-1}\mathcal R .
\tag{2}
\]
Indeed \(V=G(e-Z)-\mathcal R\) satisfies \(e-Z=-hAV\) and \((I+hGA)V=-\mathcal R\). For our radial cubic term,
\[
 \mathcal R_i=\eta[2(U_i\cdot e_i)e_i+\|e_i\|^2U_i-\|e_i\|^2e_i].
\]
For any twice differentiable stage field, the same formula (2) uses its exact Taylor remainder, bounded in absolute norm by a constant times \(\|e\|^2\) on a regular local branch.

**Output-policy invariance of the signed remainder.** Consider any constant linear residual correction \(O_\mu(U)=O_w(U)+\mu^\top F(U)\), with weighted output \(O_w(U)=y-hb^\top g(U)\). Its exact-expression error relative to the stored step is \(d_\mu=d_w+\mu^\top r\); its linearized predictor is
\[
 \widehat d_\mu=DO_\mu(U)Z=\widehat d_w+\mu^\top JZ
                    =\widehat d_w+\mu^\top r.
\]
Therefore \(d_\mu-\widehat d_\mu\) is exactly the same signed vector (2) for all such corrections. This includes reconstruction, midpoint correction and the earlier exact residual-minimax corrections; it does not mean the error norms themselves agree. Nor does it make their actual native output rounding equal. To predict total native arithmetic relative to the exact **stored** step, add the signed output-expression roundoff \(x_{\rm native}-O_\mu(U)\) to the predicted exact-expression error. With exact residual/Jacobian/expression values, the prediction remainder is still (2).

No exact stored root is required to form (1) or this output estimate. A regular-root guard matters for nonlinear problems. For example if a verified derivative-Lipschitz bound \(L_F\) holds on a ball of radius \(\rho=2\|Z\|\) and \(\|J^{-1}\|L_F\rho<1/2\), the simplified Newton map \(Y-J^{-1}F(Y)\) contracts that ball to itself. For the unique root in that ball (or a separately identified matching branch), \(\|e-Z\|\le \|J^{-1}\|L_F\rho^2/2\). The estimate is only absolute; near cancellation of the target error, no universal relative-error bound follows.

## 2. No-fit practical diagnostic precision

Use the exact same nine intended Gauss/Lobatto-clock-frontier/Radau designs (orders 4–13), four rotating symmetric damping regimes with and without radial cubic, two step sizes, and native 11/24/53/113-bit contexts of the earlier packet. All native stage arrays and both native outputs remain exactly those produced by the specified dense pivoted-elimination/Newton solver. The target is **arithmetic against the exact stored-coefficient local map**, not total exact-flow error or coefficient conversion.

For each native \(q\)-bit stage array, recompute the residual, Jacobian, one linear correction solve (1), and the selected output expression in MPFR with significand \(q,q+8,q+16,q+32\), using the exact stored dyadic coefficients and actual stored stage values. Stage times and damping evaluation are recomputed in that diagnostic context. For reconstruction the exact stored \(\ell^\top A=b^\top\) is itself converted to the diagnostic context. These are **actual rounded arithmetic algorithms**, not simulated perturbation bounds. The native output remains the original q-bit output; it is not replaced by a higher-precision solve.

An oracle version uses exact interval residual/Jacobian and linear inverse action, plus exact output-expression evaluation. Its linearized prediction does not use the exact stored root except for the *independent comparison* and the nonlinear remainder verification. Exact stored-map outputs are independently certified by the earlier contraction/linear-map machinery. This tests why a very accurately known residual can be predictive even when a naively computed low-precision residual is not. It entails a full block linear solve for the correction; there is no equal-work or cost advantage claim. A practical implementation may reuse a factorization, but that is not benchmarked.

Relative discrepancy displays use interval midpoints. A claimed "\(\le1\%\)" or "\(\le10\%\)" is separately **certified** by exact integer comparison of the error norm enclosure upper endpoint with the target norm enclosure positive lower endpoint. Strict method ranks similarly require disjoint outward norm bounds. No default universally sufficient extra-bit count is inferred.

## 3. First-step results

All 576 existing first-step stage configurations and 1,152 paired output records pass; no reference/predictor failure or unresolved denominator. All 1,152 exact linear prediction checks, 288 nonlinear remainder identities, and 1,152 same-signed-remainder checks across the output policies pass. For actual total arithmetic error (stored-map target):

| Predictor | Strict within-block pair ranks | Strict equal-order ranks | Median relative vector discrepancy | Certified \(\le1\%\) |
|---|---:|---:|---:|---:|
| Scalar residual norm alone | 643/1152 | 220/384 | — | — |
| One correction at native precision | 843/1152 | 282/384 | 0.606 | 10/1152 |
| +8 bits | 1150/1152 | 383/384 | 0.001967 | 1075/1152 |
| +16 bits | 1152/1152 | 384/384 | \(9.357\cdot10^{-6}\) | 1152/1152 |
| +32 bits | 1152/1152 | 384/384 | \(1.908\cdot10^{-10}\) | 1152/1152 |
| Exact residual/Jacobian oracle | 1152/1152 | 384/384 | (linear cases exact) | 1152/1152 |

The oracle nonlinear remainder is nonzero, with worst relative discrepancy 0.002311. +8 bits yields 1,151/1,152 certified within 10%, but one case remains larger (display maximum 0.137). +16 bits is within 1% in every tested output and every exact-expression stage-error case. The same-precision residual solve does not fix the loss; its stage-error median relative discrepancy is 0.438 and its total arithmetic median 0.606. The extra precision matters for resolving cancellation in evaluating residuals and output expressions.

These are controlled examples, not a statistical universal guarantee. Scalar residual norms alone lose direction and method transfer. Exact known Jacobians and signed residuals recover the direction, while more accurate residual evaluation recovers the scale.

## 4. Global propagation test

For the existing complete 1,152 native trajectories, use the same pathwise **combined arithmetic** channel as the earlier exact-flow telescope:
\[
 E=\sum_k\big[\varphi_{T,t_{k+1}}(x_{k+1})-
                 \varphi_{T,t_{k+1}}(\operatorname{RK}_{\rm stored}(x_k))\big].
\tag{3}
\]
The predictor needs the signed estimated local arithmetic vectors \(\widehat d_k\), not their norms:
\[
 \widehat E=\sum_k D\varphi_{T,t_{k+1}}(x_{k+1})\,\widehat d_k.
\tag{4}
\]
The derivative is evaluated at the actual **available native endpoint**, not the unknown exact stored-step output. As in the prior benchmark, the future-flow derivative is an analytic problem-specific oracle; a general application would need to estimate its variational transport. The control uses the actual signed arithmetic local difference, followed by this same derivative transport. This cleanly separates the missing local arithmetic information from nonlinear propagation. The exact channel (3) equals the sum of the previously separated stage and output channels by telescoping the intermediate exact expression; it is not a separately advanced exact-stored trajectory error. Each path is replayed with exactly the prior native solver/format/output policy, not another independent ODE sample.

All 1,152 trajectories and 11,520 native steps replayed with no reference/predictor failure or unresolved target norm. Their native termination counts and the complete displayed global combined-arithmetic norm statistics are identical to the previous independently computed four-channel panel. All 5,760 linear local and all 5,760 linear transport overlap checks, and all 5,760 nonlinear remainder checks passed.

| Local predictor and transport | Strict global pair ranks | Strict equal-order ranks | Median signed relative discrepancy | Certified \(\le1\%\) |
|---|---:|---:|---:|---:|
| Native-precision correction, signed derivative | 772/1152 | 255/384 | 0.7754 | 18/1152 |
| +8 bits, signed derivative | 1143/1152 | 379/384 | 0.002524 | 1007/1152 |
| +16 bits, signed derivative | 1152/1152 | 384/384 | \(1.170\cdot10^{-5}\) | 1138/1152 |
| +32 bits, signed derivative | 1152/1152 | 384/384 | \(2.225\cdot10^{-10}\) | 1138/1152 |
| Exact residual/Jacobian oracle, signed derivative | 1152/1152 | 384/384 | \(4.03\cdot10^{-20}\) | 1138/1152 |
| Actual local signed error, derivative oracle | 1152/1152 | 384/384 | \(4.03\cdot10^{-20}\) | 1149/1152 |
| Actual local error magnitudes, untransported unsigned sum | 792/1152 | 273/384 | — | — |

Every +16 and +32 global signed prediction is rigorously within 10%; the +16 worst midpoint relative discrepancy is 0.02623. The oracle local error plus derivative transport is not exact on the nonlinear cases, with worst relative discrepancy 0.01708, and the exact residual/Jacobian correction adds its own nonlinear local remainder. The 14 +16 cases beyond the 1% certificate are not hidden. The untransported unsigned sum in the last line uses even the **actual** local arithmetic errors, not merely predicted norms; it discards attenuation as well as directions. These data show why retaining their signs and directions matters.

The substantive result is conditional: a high-precision residual recomputation and one signed correction can provide a strong *a posteriori*, stage-aware estimate of the realized arithmetic error, and contextual derivative transport can preserve the information globally. It cannot replace a method-intrinsic score. Neither the coefficients alone nor these experiments give a universal extra-bit guarantee, a cheap exact flow derivative for arbitrary problems, or actual total error without accounting for truncation and coefficient conversion.

## 5. Reproduction

The two audited sibling sources are pinned by INPUTS.sha256 (rotating-global and signed-stage-defect). With gmpy2 2.3.2 and SymPy 1.14, run in this packet:

    sha256sum -c INPUTS.sha256
    python -B residual_predict.py full > local.replayed.json
    python -B residual_global.py full > global.replayed.json

Both outputs contain the SHA-256 of full reproducible detail as well as compact exact-comparison aggregates. The code does not write files itself. The smaller `tiny` modes are independent smoke tests. The reference root is never fed into the practical predictors. Mathematical and implementation audits independently passed. No Lean verification is claimed.
