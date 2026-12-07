# A posteriori certificate of cumulative stored-map arithmetic error

Status: independently audited mathematical proof and numerical source; all 1,152 trajectories and 11,520 steps completed with no branch/reference/certificate failures. Tiny replay also passed. Adds no ODE census entries. The certificate uses the native fused predictor and extra directed interval operations, not the exact stored trajectory in its computation.

## 1. Certified uniqueness of the stored implicit root

Let \(g=-f\) and \(F(U;y)=U-\mathcal E y+hAg(U)\) as in the fused predictor packet. Suppose stored \(A\) is invertible, stored \(b_i>0\), and each \(g_i\) is uniformly strongly monotone:
\[
\langle U_i-V_i,g_i(U_i)-g_i(V_i)\rangle\ge\lambda\|U_i-V_i\|_2^2,\qquad \lambda>0.
\]
Write \(B=\operatorname{diag}(b)\). If the exact scalar matrix
\[
P_h=\tfrac12(BA^{-1}+A^{-\top}B)+h\lambda B \tag{1}
\]
is positive definite, then \(U\mapsto A^{-1}F(U;y)\) is strictly monotone in the \(B\)-weighted inner product: the difference pairing is at least \((U-V)^\top(P_h\otimes I)(U-V)>0\) for unequal U,V. Thus at most one stage root for every input; a local existence tube below certifies existence for all inputs encountered. This applies to rounded coefficients/clocks directly, without assuming rounded algebraic stability. The rotating field \(g_i(u)=D(t_i)u+\eta\|u\|^2u\), \(D\) symmetric positive definite with lowest eigenvalue \(\lambda\), \(\eta\ge0\), satisfies the monotonicity bound globally. The exact rational Gram/LDL test passes all 72 stored matrix/mesh combinations (9 methods×4 native precisions×2 meshes). Therefore the stage guard below identifies the independently stored path root without any oracle branch selection. No global uniqueness asserted for an arbitrary nonlinear implicit method.

## 2. Centered exact enclosure from one corrected stage

Let the actual native state be \(x_n\), cumulative prediction \(\widehat e_n\) from the fused update, exact stored input \(\bar y_n=x_n-e_n\). Maintain box \(\Delta_n\) enclosing \(\widehat e_n-e_n\), initially exact zero. Define the exact dyadic corrected input \(y_c=x_n-\widehat e_n\); actual stored input belongs to \(y_c+\Delta_n\). From the fused solve \(J_UW=F(U;x_n)+\mathcal E\widehat e_n\) set exact dyadic corrected stage \(V=U-W\). The predictor gives output center \(y_c^+=x_{n+1}-\widehat e_{n+1}\). Let \(L\) be the finite-precision approximate inverse of the already assembled native-stage \(J_U\), not an exact-root inverse. Compute directed enclosures of
\[
r_c=F(V;y_c),\quad G_c=\operatorname{diag}(Dg_i(V_i)),\quad
J_c=I+hAG_c,\quad D_J=I-LJ_c,\quad C=L\mathcal E.
\]
An actual exact root \(V+\delta\), input \(y_c+\Delta\) with \(\Delta\in\Delta_n\), must satisfy
\[
\delta=C\Delta-Lr_c+D_J\delta-hLA\mathcal R(\delta),\qquad
\mathcal R(\delta)=g(V+\delta)-g(V)-G_c\delta. \tag{2}
\]
Here \(L\) is the actual chosen approximate inverse; enclosing its entries doesn't change (2). For the 2D radial cubic the exact remainder is
\[
\mathcal R_i=\eta(2(V_i\cdot\delta_i)\delta_i+\|\delta_i\|^2V_i+\|\delta_i\|^2\delta_i).
\]
The interval computation uses this polynomial, not subtraction of nearly equal slopes. Set
\[
\alpha=\sup\|C\Delta-Lr_c\|_\infty,\quad
\rho=4\max(\alpha,2^{-352}).
\]
On the max-norm stage ball of radius \(\rho\), the direct difference of Jacobians in dimension 2 is bounded by \(\eta(12\|V\|_\infty\rho+6\rho^2)\). Consequently
\[
\beta=\|D_J\|_\infty+h\|L\|_\infty\|A\|_\infty\eta(12\|V\|_\infty\rho+6\rho^2) < 1/2
\]
and \(\alpha+\beta\rho\le\rho\) certify a uniform self-map contraction for every input in the box. Since \(\|I-LJ_c\|<1\), L is invertible, so the fixed point is a genuine RK stage root; (1) identifies it globally. Bound \(\delta\) initially by the stage ball; two interval intersections of (2)'s right-hand side tighten this bound and require no further numerical root solve. Any contraction/positivity failure is an explicit failure, not clipped or silently substituted by oracle data.

## 3. Direct signed output enclosure with prior errors retained

Let \(H=hb^\top G_c\), \(H_b=hb^\top\otimes I\) (stage block notation), \(E=\ell^\top\otimes I\), \(a=1-\ell^\top\mathbf1\). All expressions are directed enclosures. Substitute (2) into weighted output minus \(y_c^+\):
\[
\begin{split}
M_n(y_c+\Delta)-y_c^+
={}&O_w(V;y_c)-y_c^++HLr_c\\
 &+(I-HC)\Delta-HD_J\delta+(HhLA-H_b)\mathcal R(\delta). \tag{3}
\end{split}
\]
The corresponding reconstruction identity is
\[
\begin{split}
M_n(y_c+\Delta)-y_c^+
={}&O_r(V;y_c)-y_c^+-ELr_c\\
 &+(aI+EC)\Delta+ED_J\delta-EhLA\mathcal R(\delta). \tag{4}
\end{split}
\]
No requirement that L be the true inverse is needed for these identities; the approximate affine tangent factors may differ, but each *full* expression is exact. Both expressions enclose the desired \(\widehat e_{n+1}-e_{n+1}\). Intersect them and the two direct output interval evaluations at \(V+\delta,y_c+\Delta\). Induction from exact zero therefore certifies the cumulative error without a separately advanced numerical/root-oracle path inside the certificate.

The posterior error vector enclosure is \(e_{n+1}\in\widehat e_{n+1}-\Delta_{n+1}\). Its center is an even more accurate certified estimate and its component radii bound the center's Euclidean error via their Euclidean norm. The original prediction's relative discrepancy is certified using upper bound on \(\|\Delta_{n+1}\|_2\) and lower bound on \(\|e_{n+1}\|_2\); require positive lower denominator. This is not a problem-independent measure. In particular interval wrapping can enlarge the certificate, and branch/interval failures are possible outside the guarded panel.

## 4. Independent replay

Same nine stored methods and matched rotating monotone panel. The fused predictor and approximate inverse preconditioner are calculated at q+16 using actual available native states/stages/output and exact stored coefficient dyadics. Shared columns are computationally equivalent to standalone fused solve (asserted at first step). The directed certificate uses 352-bit fixed dyadic interval arithmetic plus exact stored-clock trig enclosure. It requires additional inverse columns, interval residual/Jacobian and matrix actions, so does **not** retain the pure predictor's one-RHS cost; no wall-time/cost claim. An independent exact stored path advances from its own interval input using its own certified high-precision stages (linear map exact control). It enters only audit overlap/rank/actual discrepancy checks after the posterior certificate is constructed. All threshold and rank statements exact interval comparisons, descriptive ratios of interval midpoints separated.

### Full results

All 1,152 paths, 11,520 uniform posterior root tubes, 11,520 four-formula output intersections, and 11,520 independent stored-reference component and norm overlaps passed. All 72 rational positive Gram conditions passed; smallest displayed LDL pivot .00165427. Maximum posterior contraction bound .054873 (well below .5), maximum stage tube radius .00358861. No unresolved norm denominators or path failures. The independent reference was not used in the posterior calculation.

Across the same 1,152 strict matched comparisons as the fused study (384 equal-order), the posterior **certified norm boxes themselves** resolve all ranks correctly. For the uncorrected q+16 fused prediction, the posterior enclosure certifies 1,119/1,152 discrepancies at most 1%, and all at most 10%, exactly the independently advanced reference counts. Its independently evaluated relative discrepancy distribution is numerically identical to the prior fused study's full receipt (median \(1.11649\cdot10^{-5}\)). Largest displayed posterior upper discrepancy bound .03393241, against actual independently enclosed maximum .03393154.

Taking the midpoint of the *certified* cumulative error enclosure instead of the original prediction gives a much sharper result. The largest displayed upper bound on its relative error, computed using exact directed component radii and strictly positive lower error norm, was \(9.21647\cdot10^{-7}\); the median upper bound was \(4.1415\cdot10^{-27}\). Maxima by native precision q=11,24,53,113 were approximately \(9.22\cdot10^{-7}, 2.81\cdot10^{-21}, 1.08\cdot10^{-35}, 2.08\cdot10^{-18}\). The independent reference gives maximum actual midpoint discrepancy \(1.58\cdot10^{-8}\), consistent with the certified bound. These unusually small relative radii depend partly on the 352-bit fixed dyadic enclosure grid and the small/stable tested trajectory; they do not imply equal cost, broad application guarantees, or intrinsic accuracy.

The signed substitution (3)/(4) matters: naively evaluating output over stage intervals can suffer substantially larger wrapping (maximum weighted naive component width .0019612 vs .000000067289 for the grouped weighted formula; these are maxima over the whole panel, not a paired ratio). This is a posteriori certification of the **stored method** arithmetic error, not of its truncation or coefficient leakage against the exact ODE solution. No new ODE count. A strongly monotone global uniqueness guard is used here; nonmonotone multi-root implicit maps require branch certification and may defeat a purely local residual diagnostic even when its residual vanishes.

Tiny pilot: all 48 trajectories/480 root tubes/output intersection/independent reference checks passed, 48 strict ranks, no failures. Tiny detail SHA f9f4e7817a66ac379b7453b824e046b7d2504abed97a4df03695d5d2927b88ee.

## 5. Reproduction

Dependencies: rotating_global.py SHA256 4cde7b7e9da43ace8742b468bb7bcc7d5b6669910bcbdf37613f43e9dbd1c70b; stored_tangent.py SHA256 84442f50aaa271b2baf26b09d96f56debebbeb1332959ba1af50ee611d70eabc. Source SHA 4e6024ee30fa1b9980f6ab769238a886d315596ba87042d4d695908d93ba5d59. Python 3.12.16, gmpy2 2.3.2/MPFR 4.2.2, SymPy 1.14.0. From this folder check SOURCE.sha256 and INPUTS.sha256, then run "PYTHONDONTWRITEBYTECODE=1 python -B posterior.py tiny" or "full" (optional full 2,4,6 individual block). Full emits compact per-block and combined JSON receipts. The final exact line with LF is summary.json; block-digests.json stores other receipt hashes and raw-detail digests, not duplicate arrays. Both proof and source independently peer-audited; no Lean.
