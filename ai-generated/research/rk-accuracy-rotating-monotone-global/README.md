# Matched rotating monotone implicit solves: exact-flow transport of global error channels

Status: written mathematics independently audited by the theory worker; numerical implementation independently audited by the factors worker; full deterministic replay passed. This is a controlled diagnostic, not a new application-census count. It fills an actual high-order implicit gap left by the previous scalar nonlinear and common-generator linear panels.

## 1. Matched nonlinear and linear problems, with an independent exact flow

Let \(Q(t)\) be the two-dimensional rotation through angle \(\omega t\), and \(J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}\). Solve
\[
 y'=-D(t)y-\eta\|y\|_2^2y,\qquad
 D(t)=Q(t)\operatorname{diag}(\lambda,\kappa)Q(t)^\top.
\tag{1}
\]
Both eigenvalues of \(D(t)\) are positive; the symmetric matrices generally do not commute across times. The cubic term is monotone. These are matched rotating anisotropic dissipative modal dynamics, with and without radial nonlinear damping. They are mathematical diagnostic regimes, not eight independently sourced physical models. In all cases \(\lambda=1/2,\ y_0=(7/8,-3/4)\), and \(\eta=0\) or \(4\). The four \((\kappa,\omega)\) choices are \((2,1/4),(256,2),(32,8),(4096,2)\), labeled mild, stiff, fast-axis, stress. The horizon is \(T=1/2\), tested with 4 and 16 uniform steps.

The exact flow is available from **arbitrary** initial states, not only the nominal reference trajectory. In rotating coordinates \(z=Q(t)^\top y\), put \(L=-\operatorname{diag}(\lambda,\kappa)-\omega J\). Then \(z'=Lz-\eta\|z\|^2z\). Writing \(z(t+s)=a(s)e^{Ls}z(t)\) gives \((a^{-2})'=2\eta\|e^{Ls}z(t)\|^2\). For duration \(\Delta=t'-t\),
\[
 \varphi_{t',t}(x)=\frac{M x}{\sqrt{1+2\eta x^\top H x}},
 \quad M=Q(t')e^{L\Delta}Q(t)^\top,\quad
 H=Q(t)\int_0^\Delta e^{L^\top s}e^{Ls}\,ds\,Q(t)^\top.
\tag{2}
\]
The rates \(a,d=(\lambda+\kappa\mp\sqrt{(\kappa-\lambda)^2-4\omega^2})/2\) are distinct and positive on every chosen case. With \(P_a=(L+dI)/(d-a)\), \(P_d=I-P_a\), the exponential is \(P_a e^{-a\Delta}+P_d e^{-d\Delta}\). The integral is the sum over \(u,v\in\{a,d\}\) of \(P_u^\top P_v(1-e^{-(u+v)\Delta})/(u+v)\). This gives the independently validated references. Its derivative is
\[
 D_x\varphi_{t',t}=sM-2\eta s^3(Mx)(Hx)^\top,\qquad
 s=(1+2\eta x^\top Hx)^{-1/2}.
\tag{3}
\]
Since both terms of the negative vector field in (1) are monotone with total strong monotonicity at least \(\lambda\), the flow is \(\exp(-\lambda\Delta)\)-Lipschitz in the Euclidean norm.

## 2. Methods, actual arithmetic, and certified step references

Nine exact intended tableaux: for each \(N=2,4,6\), Gauss with \(N\) stages/order \(2N\), the stiffly accurate L-stable Lobatto-clock frontier with \(N+1\) stages/order \(2N\), and Radau IIA with \(N+1\) stages/order \(2N+1\). The middle tableau is the algebraically stable frontier construction in the preceding L-stable residual study, not explicit-first Lobatto IIIA. The source independently constructs all in polynomial coordinates. If \(L_j\) is the shifted Legendre polynomial and \(C_j=\binom{2j}{j}\), the stiffly accurate family has node polynomial
\[
 \pi=\pi_0+\tau\pi_1,\quad
 \pi_0=(L_{N+1}-L_N)/C_{N+1},\quad \pi_1=(L_N-L_{N-1})/C_N,
\]
where \(\tau=0\) for Radau, and \(\tau=1/2\) for the Lobatto-clock transition. On monomials \(1,t,\ldots,t^N\), \(At^j=t^{j+1}/(j+1)\) for \(j<N\) and \(At^N=(t^{N+1}-\pi_0)/(N+1)+\tau\pi_1/N\); \(b\) is the integral row. The Gauss polynomial-coordinate map is integration modulo its monic Legendre polynomial. Exact rational checks establish \(B(p),C(q),D(r)\), algebraic stability by the polynomial Gram matrix, the positive physical quadrature weights, stiff accuracy where applicable, and a failed next bush moment. The node polynomials have distinct real roots in \([0,1]\). These checks plus the usual simplifying-assumptions theorem establish the stated exact orders. Physical coefficient enclosures are obtained by Sturm root isolation and interval synthetic division of the Lagrange basis. Every coefficient rounding is certified by equality of nearest-rounding results at both exact interval endpoints.

Actual arithmetic is MPFR round-to-nearest, significand precision 11, 24, 53, or 113, no exponent clipping, with native evaluation of stage times and the two-dimensional symmetric damping matrix via sin/cos. This specifies one implementation, not an equally optimized method competition. Linear stages use dense pivoted elimination. Nonlinear stages start from that linear solve, then use analytic-Jacobian Newton with native residual-based damping/backtracking; native stopping tolerance is \(4u(1+\max(\|Y\|_\infty,\|y\|_\infty))\), \(u=2^{-q}\). Stagnated iterates are retained as observed outputs, not silently replaced with exact roots.

The two output policies are direct weighted slopes and stage reconstruction \((1-\ell^\top\mathbf1)y+\ell^\top Y\), where \(\ell^\top A=b^\top\) is solved exactly for the rounded stored tableau, then converted to the native format for its arithmetic evaluation. For the two stiffly accurate families the latter is simply the last stage. Both policies have separate actual trajectories. Coefficients \(A,b,c\) are independently rounded (stiff last-row equality retained), so rounded clocks need not equal rounded row sums. Model constants, initial data and mesh nodes are exact dyadics; stage-time and RHS arithmetic are in the native context.

All exact-flow and exact-local-RK references use outward interval arithmetic on the fixed lattice \(2^{-352}\mathbb Z\). Elementary exp and trig endpoints are independently directed MPFR evaluations at 432 bits on exactly representable arguments, with trig widened by its unit Lipschitz bound; the integral uses the closed form above. The exact linear local RK maps are enclosed by a preconditioned inverse defect bound. For nonlinear stage equations \(F(Y)=Y-\mathbf1y+hA(DY+\eta\|Y\|^2Y)\), let \(Y_0\) be a high-precision center, \(W\) an approximate inverse Jacobian, both converted to exact dyadics. With interval parameter boxes, let
\[
 \alpha=\|WF(Y_0)\|_\infty,\quad
 \beta_0=\|I-WF'(Y_0)\|_\infty
\]
denote certified upper bounds, and take \(\rho=4\max(\alpha,2^{-352})\). In dimension two, on the radius-\(\rho\) ball with \(m=\|Y_0\|_\infty\), the cubic derivative variation has infinity norm at most \(12m\rho+6\rho^2\). Thus the verified bound
\[
 \beta=\beta_0+\|W\|_\infty h\|A\|_\infty\eta(12m\rho+6\rho^2)<1/2
\]
and \(\alpha+\beta\rho\le\rho\) make \(Y-WF(Y)\) a contraction of the ball into itself; \(W\) is invertible by the inverse-defect bound. Every intended root is the unique solution by algebraic stability and the strong monotonicity of every stage field: subtract two stage solutions and pair their differences with the negated slope differences using the positive \(b\)-weights, giving a nonpositive upper bound and strictly positive lower bound unless equal. Rounded tableaux need not retain algebraic stability. Across each nonlinear intended-to-stored coefficient/clock segment, a single uniform contraction box containing both endpoint roots certifies their continuous branch connection; all 5,760 such boxes passed. No fallback to an unverified branch is used.

## 3. Exact signed global transport and the four channels

The following decomposition does **not** mean the difference between separate globally advanced exact-tableau and stored-tableau trajectories. It is a pathwise attribution along each actual native trajectory, transported by the exact flow. Fix the native input \(x_k\) on one step. Use the ordered states at its next time
\[
 v_0=\varphi_{t_{k+1},t_k}(x_k),\quad
 v_1=\operatorname{RK}_{A,b,c}(x_k),\quad
 v_2=\operatorname{RK}_{\widetilde A,\widetilde b,\widetilde c}(x_k),\quad
 v_3=\text{exact selected output expression from native stages},\quad
 v_4=x_{k+1}.
\]
The signed local channels are \(d_{k,j}=v_j-v_{j-1}\) in the order truncation, coefficient/clock conversion, stage solve (including native RHS evaluation inside the stage solve), and final output arithmetic (including native RHS evaluation of weighted slopes). By semigroup flow,
\[
 E_j=\sum_k\big(\varphi_{T,t_{k+1}}(v_j)-\varphi_{T,t_{k+1}}(v_{j-1})\big),\quad
 \sum_j E_j=x_m-\varphi_{T,0}(x_0).
\tag{4}
\]
This identity is exact for nonlinear as well as linear flows, with no arbitrary allocation of cross-channel products. It is ordered and path-dependent. It need not match another convention for ordering the channels. Strong monotonicity proves the individual upper bounds
\[
 \|E_j\|\le \sum_k e^{-\lambda(T-t_{k+1})}\|d_{k,j}\|.
\tag{5}
\]
The source also computes the linearized signed approximation
\[
 \widehat E_j=\sum_k D\varphi_{T,t_{k+1}}(v_0)d_{k,j},
\tag{6}
\]
exact for the linear case. For nonlinear cases this is not an exact identity or intrinsic tableau score; it requires actual local signed defects and derivatives of this particular flow. The point is to separate missing directional transport from missing local accuracy information.

For every actual stage array, the exact reconstruction and weighted output differ by \(\ell^\top r\), \(r=Y-\mathbf1y-h\widetilde A f(\widetilde c,Y)\). The source checks the independently enclosed identity (and compares each native and exact-expression output against the certified stored-map output). The semigroup, residual, telescope and consistency checks are enclosure overlaps/inequality compatibility; the underlying analytic identities and contraction inequalities are the proof. Method/policy comparisons of global norm intervals require disjoint outward bounds for strict verdicts; identical native endpoint state is a verified tie. Other display summaries use floating midpoints of intervals and are descriptive.

## 4. Results of the complete balanced panel

All 1,152 trajectories (nine tableaux, eight matched regimes, two step counts, four precisions, two output policies) completed, **11,520 native stage solves**. Every one of the 5,760 nonlinear exact reference pairs and coefficient-segment homotopies was certified. Native nonlinear termination: 5,225 tolerance, 535 stagnation, zero iteration cap; 5,760 direct linear solves. No discarded trajectories. Every one-step residual identity, exact-flow semigroup check and global telescope passed. The maximum certified coordinate enclosure width of reported local/transport quantities was \(1.23\cdot10^{-94}\); maximum final channel component radius \(2.63\cdot10^{-94}\). The local exact-root inverse-defect plus derivative bound was at most \(3.48\cdot10^{-96}\) (homotopy boxes use the separate verified \(<1/2\) criterion). These tiny reference enclosures do not make actual low-precision stage solves accurate.

**Propagation:** the median ratio of actual global error to the simple attenuated local norm sum was 0.0976, and 0.00364 in the stiff regime. Truncation alone: median 0.0341 overall and 0.00165 stiff. Propagation greatly suppresses and/or cancels local defects. Counting strict within-block method-pair global comparisons (same base, \(\eta\), mesh, precision, output policy and \(N\), including higher-order Radau controls), the descriptive no-fit scores were:

| Channel | Unsigned local sum concordance | Scalar attenuation concordance | Signed derivative propagation concordance |
|---|---:|---:|---:|
| Truncation | 1010 / 1152 | 1010 / 1152 | 1152 / 1152 |
| Coefficient/clock | 948 / 1152 | 952 / 1152 | 1152 / 1152 |
| Stage solve | 796 / 1152 | 797 / 1152 | 1152 / 1152 |
| Output arithmetic | 749 / 960 | 749 / 960 | 960 / 960 |
| Combined arithmetic | 748 / 1152 | 746 / 1152 | — |
| Total | 916 / 1116 | 918 / 1116 | 1115 / 1116 |

Unsigned sums and signed approximations here use the **actual** defects; these are not zero-shot predictions from a tableau. For nonlinear paths alone, relative discrepancy of the signed total linearization has median \(3.31\cdot10^{-4}\), 90th percentile \(0.00967\), but maximum \(0.944\). Linear case equality holds analytically and all enclosure checks passed. Neither linearization nor the scalar Lipschitz bound is a universally tight predictor for stiff coarse nonlinear steps.

**Output implementation:** compared separately advanced trajectories, stage reconstruction improves the norm of transported global arithmetic error in 198/576 matched pairs and worsens it in 378/576; median ratio 1.564. It is often worse in the mild regime (median 3.635; 14/144 better) yet slightly favorable in the stiff and stress regimes (ratios 0.976 and 0.970; 75/144 and 74/144 better). Gauss reconstruction uses signed endpoint extrapolation coefficients. Even for stiffly accurate schemes, stage reconstruction is not uniformly superior. Endpoint total error comparisons: 232 better, 338 worse, six exact ties; median ratio 1, P90 5.61. Truncation often dominates high-precision endpoints. At the *same actual stage array*, exact-expression reconstruction is closer to the stored step in 3,451/11,520 cases and farther in 8,069; native-expression reconstruction closer 4,179, farther 6,164, identical native outputs 1,177.

**Nonlinear stiffness changes the truncation scale:** at 113-bit arithmetic and two step sizes, the order-12 Lobatto-clock transition on the stress linear system has pathwise transported truncation norm \(3.37\cdot10^{-14}\) (4 steps) and \(5.38\cdot10^{-18}\) (16 steps); with radial cubic it instead has \(2.51\cdot10^{-5}\) and \(1.54\cdot10^{-5}\). This is a finite-step effective order of about 0.35 for that nonlinear regime, not a contradiction of its formal order 12. The higher-order Radau stress-nonlinear control also has low effective order (about 0.95). The linear scalar stability function alone cannot describe this joint variation. These are explicitly diagnostic families, not a general population or equal-work comparison.

The main conclusion is that for global numerical accuracy, signed local residuals, temporal transport, coefficient rounding, stage-solve residuals, and final output arithmetic must remain conceptually distinct. The derivative-aware propagation results show what knowing directions buys; they do not make oracle local defects or a problem-dependent derivative an intrinsic score.

## 5. Reproduction

Using Python with gmpy2 2.3.2 and SymPy 1.14, run:

    python -B rotating_global.py full > summary.replayed.json

The source performs no file writes. Progress is sent to stderr. The canonical full detailed JSON can be generated with `full --raw`; `summary.json` contains its SHA-256 plus compact aggregates and exact comparison counts. `tiny 0` is a small independent smoke run. The full execution uses fixed exact model parameters and no random fitting. Both mathematical and code audits passed independently; the audit confirmations are recorded in the canonical source receipt. This is not a Lean verification.
