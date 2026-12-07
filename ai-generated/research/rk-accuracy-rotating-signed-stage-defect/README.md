# Signed principal jets versus a stiffness-aware stage-defect resolvent

Status: independently audited mathematics and source, complete exact interval replay. This is a new analysis of the same rotating-monotone diagnostic panel, not another application census. It asks whether knowing the **directions** of the first few local error grades and the correct variational propagation is sufficient when implicit methods are used at non-asymptotic, stiff steps.

## 1. Exact stage-defect identity

At one fixed time and input \(y\), write \(g_i=-f(t+c_i h,\cdot)\), with the stage equations
\[
 F(Y)=Y-\mathbf1 y+h A g(Y)=0.
\]
Block matrices acting on stage vectors have their natural Kronecker interpretation. Suppose one knows the exact solution samples \(X_i=\varphi_{t+c_i h,t}(y)\). Set
\[
 G=\operatorname{diag}(Dg_i(X_i)),\quad
 J=I+h A G,\quad
 Z=-J^{-1}F(X).
\tag{1}
\]
The linearized stage-defect local predictor is
\[
 d_{\mathrm{res}}=y-h b^\top\big(g(X)+GZ\big)-\varphi_{t+h,t}(y).
\tag{2}
\]
This is exactly the intended local truncation error for **every linear time-varying problem** with invertible stage system, not only the autonomous scalar linear test problem, and regardless of stiffness. Its construction uses exact solution samples, a Jacobian and one block solve; it is not an intrinsic tableau score or free information. For nonlinear fields it is the linearization around the exact samples. The one-Newton-output alternative replaces the bracket in (2) by \(g(X+Z)\).

Here is the exact remainder, useful for understanding the nonlinear difference. Write \(e=Y-X\) for the actual exact-stage correction and \(\mathcal R=g(X+e)-g(X)-Ge\). Subtract the linearized stage equations from the actual equations:
\[
 J(e-Z)=-h A\mathcal R,\qquad
 (I+h G A)\,[G(e-Z)+\mathcal R]=\mathcal R .
\]
The second identity follows from \(e-Z=-hA[G(e-Z)+\mathcal R]\). Both shifted inverses exist whenever \(J\) is invertible. Thus the exact local error of (2) is
\[
 d_{\mathrm{actual}}-d_{\mathrm{res}}
   =-h b^\top(I+h G A)^{-1}\mathcal R .
\tag{3}
\]
For the rotating monotone cubic panel, \(\mathcal R_i=\eta[(2X_i^\top e_i)e_i+\|e_i\|^2X_i+\|e_i\|^2e_i]\), with \(\|\mathcal R_i\|\le\eta(3\|X_i\|\|e_i\|^2+\|e_i\|^3)\). This is a precise stage-sensitivity mechanism distinct from the power series of the scalar stability polynomial. The source checks the two stage identities and the output remainder on all 720 nonlinear steps using independent certified exact-stage root enclosures. No assertion is made that a single Newton update is enough for all nonlinear problems. It costs a full block linear solve; the exact linear result is an algebraic identity, not evidence of a universally inexpensive prediction.

When the method is stiffly accurate at \(c_s=1\), the linearized output in (2) is also \(X_s+Z_s-\varphi_{t+h,t}(y)=Z_s\), because the last linearized stage equation is exactly the output expression. The nonlinear reevaluation variant need not equal that stage value. All the stiff-accuracy overlap checks passed.

## 2. Independent signed formal jets and transport

For the intended tableaux of the rotating panel, compute the actual signed local series of the RK map and exact flow at **each actual native input**, with no tree enumeration. Let \(\mathcal D_i^{(j)}=[h^j]D(t+c_i h)\), and define stage series \(Y_i(h)=y+\sum_{j\ge1} h^j Y_{i,j}\) and \(K_i(h)=g_i(Y_i(h))\). Coefficients are causal in degree even for implicit tableaux:
\[
 Y_{i,j}=-\sum_k a_{ik}K_{k,j-1}.
\]
The damping series uses \((2\omega c_i)^j/j!\) times the corresponding sine/cosine derivative cycle (and the constant identity contribution at degree zero). The cubic product is evaluated by two ordinary Cauchy convolutions: first \(\|Y_i\|^2\), then \(\|Y_i\|^2Y_i\). The exact solution series obeys \(y_j=-g_{j-1}/j\) with time argument \(t+h\); the RK output coefficient is \(-\sum b_i K_{i,j-1}\). Their signed difference in each paid degree is exactly zero. The first three unpaid grades, \(p+1,p+2,p+3\), give the principal, two-grade and three-grade finite-step approximants.

Every actual local reference uses the already validated arbitrary-input exact flow and certified intended stage solve. For the stage-defect predictors, the same exact-flow formula is evaluated at the **algebraic stage times**, not rounded to native times. The inverse action in (1) uses an interval matrix \(J\), a fixed dyadic approximate inverse \(W\), and \(\beta=\|I-WJ\|_\infty<1/2\), giving a component radius at most \(\beta\|WF(X)\|_\infty/(1-\beta)\) about the preconditioned approximation. All denominator norms used in relative ratios have positive certified lower bounds.

To test global prediction, use the exact-flow transport convention of the main rotating-global packet. At actual native input \(x_k\), let \(v_0=\varphi_{t_{k+1},t_k}(x_k)\), \(v_1=\operatorname{RK}(x_k)\). The exact pathwise global truncation channel is
\[
 E=\sum_k [\varphi_{T,t_{k+1}}(v_1)-\varphi_{T,t_{k+1}}(v_0)] .
\]
For any local signed predictor \(\widehat d_k\), use the same first-order future transport
\[
 \widehat E=\sum_k D\varphi_{T,t_{k+1}}(v_0)\widehat d_k .
\tag{4}
\]
An oracle control uses the actual known \(d_k=v_1-v_0\). This distinguishes local prediction error from propagation linearization error. If the future flow has Hessian norm at most \(H_k\) along the relevant segment and Lipschitz constant \(L_k\), Taylor's formula gives
\[
 \|E-\widehat E\|\le\sum_k\left(L_k\|d_k-\widehat d_k\|+\tfrac12 H_k\|d_k\|^2\right).
\]
There is no corresponding uniform relative-error bound when transported signed terms nearly cancel. All our transport uses oracle **problem-specific** derivatives, not a tableau-only score. The exact pathwise channel is not the difference between separately advanced intended and true global trajectories.

## 3. Results

Use all 144 reconstruction-policy trajectories at precision 113 from the main panel, spanning nine exact Gauss/Lobatto-clock/Radau designs (orders 4–13), eight matched rotating linear/nonlinear regimes and 4/16 steps. There are 1,440 local evaluations. No failures, no excluded ratio denominators; all 24,000 paid scalar coefficient enclosures contain zero. On the linear half, all 1,440 exact-resolvent local and 2,160 transported-exact overlap tests passed. On the nonlinear half, all 720 exact cubic dual-resolvent remainder tests passed. Largest coordinate width among predictor enclosures \(6.07\cdot10^{-61}\), including very large stiff step series terms. The high-precision actual paths are recalculated deterministically with the same native solver, not new independent trajectories.

The relative discrepancies below are norms of **signed vector differences**, divided by the norm of the actual channel. They are midpoint displays from rigorous component intervals; the corresponding method-pair rankings use disjoint exact outward norm bounds, and none of the reported predictor pairs is unresolved.

| Predictor | All matched order-block global pair concordance | Strictly equal-order pair concordance | Nonlinear median local relative discrepancy | Nonlinear median global relative discrepancy |
|---|---:|---:|---:|---:|
| Principal jet | 108/144 | 35/48 | 38.46 | 36,475 |
| Two grades | 101/144 | 32/48 | 171.2 | 675,400 |
| Three grades | 102/144 | 33/48 | 354.4 | 5,911,119 |
| Linearized stage-defect resolvent | 134/144 | 42/48 | \(2.30\cdot10^{-5}\) | 0.179 |
| One-Newton nonlinear output | 134/144 | 46/48 | \(3.97\cdot10^{-6}\) | 0.110 |
| Oracle local error + derivative transport | 144/144 | 48/48 | (exact input) | \(1.51\cdot10^{-4}\) |

These large jet discrepancies arise on deliberately non-asymptotic stiff steps: orders of magnitude of formal powers are not actual finite-step errors. In the stress regime the relative principal global discrepancy has median \(2.44\cdot10^{17}\), while adding grades generally worsens it. In the mild nonlinear regime, median local discrepancy is 0.925 for principal and 0.117 for three grades, yet median global discrepancy is 16.2 and 147 respectively; local improvements need not survive directional cancellation along the trajectory. The one-step nonlinear-output predictor is much better in median local discrepancy, but its nonlinear global 90th percentile is 1.43 and worst 18.46. Knowing local directions with high relative accuracy still does not guarantee high relative global accuracy.

The linear resolvent prediction is exact by construction. The nonlinear comparison shows that a stiffness-aware stage treatment can offer useful contextual information unavailable to static principal norms, while also showing severe cases where a one-step correction is inadequate. This does **not** negate the asymptotic value of signed principal error coefficients in the small-step regime, or establish another intrinsic score. The exact-stage samples and one full block solve are deliberately generous oracle inputs used to diagnose the missing information.

## 4. Replay

Pin the audited sibling packet `../rk-accuracy-rotating-monotone-global/rotating_global.py` by its SHA-256 in INPUTS.sha256. With gmpy2 2.3.2 and SymPy 1.14, run:

    python -B signed_stage_defect.py full > summary.replayed.json

Source outputs deterministic compact JSON plus a digest of full local detail (kept reproducible rather than duplicating earlier raw artifacts). `tiny` runs one base and the three order-4/5 designs. No compiler, no fitting, no new model count.
