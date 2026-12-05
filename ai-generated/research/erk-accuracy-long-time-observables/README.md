# Long-time RK accuracy: action, phase, and statistical observables

**Conclusion.** Local principal residual magnitude alone does not characterize long-time accuracy. Signed modified-vector-field defects, propagated through the action and phase of the actual ODE, predict the principal long-time drift far better. Periodic Hamiltonian drift and stable-cycle phase drift are mathematically different. On chaotic trajectories, an invariant or a time-integrated balance and an estimate of the invariant distribution are also different objectives. Pointwise trajectory discrepancies after decorrelation are not used.

## 1. Frozen long-time regimes

We use the same 18 previously verified published explicit RK outputs (orders 5–8), classical RK4 and the 3/8 rule, and six previously frozen exact short-rational near-optima in the four-stage order-four family. The last six are fixed-polynomial controls, not separate independent formula pedigrees. Every order condition and a failure at the next grade are replayed in exact rationals.

| Model | Long-time target | Provenance |
|---|---|---|
| Radial nonlinear Hamiltonian, \(\mathbf f=(1+I/2)J\mathbf y\), \(I=\|\mathbf y\|^2\) | Invariant disk-radius drift and amplitude-dependent angular frequency | Exact mathematical calibration: Hamiltonian \(I/2+I^2/8\). Unlike a linear oscillator, errors in radius change the angular frequency. |
| Nonlinear simple pendulum | Energy and normalized angle on a librating orbit | [Exact analytic pendulum solution](https://doi.org/10.1088/0143-0807/32/2/019), [Jacobi-function and period analysis](https://doi.org/10.1093/qjmam/hbac013). |
| Stuart–Landau stable nonlinear cycle | Radial bias and asymptotic/isochron phase | [Nonlinear amplitude equation, Stuart](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/abs/on-the-nonlinear-mechanics-of-wave-disturbances-in-stable-and-unstable-parallel-flows-part-1-the-basic-behaviour-in-plane-poiseuille-flow/B5A91F2ABD8B114DD10C94A9A8138CCC), [phase reduction with logarithmic isochrons](https://doi.org/10.1007/s00332-024-10053-3). |
| Lorenz and Rössler | Long-time means of predefined observables and integrated quadratic balances | [Lorenz 1963](https://doi.org/10.1175/1520-0469%281963%29020%3C0130%3ADNF%3E2.0.CO%3B2), [Rössler 1976](https://doi.org/10.1016/0375-9601(76)90101-8). |

Here \(J\) is rotation through \(\pi/2\) in the plane. Literal equations, rational initial data, grids, horizons, seed generator and observable list are frozen in `design.json` and `prepare.py`. This adds **long-time validation regimes**, not additional credits to the ordinary smooth ODE census. The radial problem is a deliberate exact calibration.

The three periodic models use 32, 64 and 128 steps per true period, observing at 1, 8, 32, 128 and 256 nominal periods. These are 234 main trajectories (not 1,170 independent problems), plus 18 selected high-precision trajectory replays, giving **1,260 checkpoint records**. Their actual step lengths are fixed dyadic rationals, so the exact reference phases are evaluated at the actual represented physical time, not a silently rounded multiple of a period. The main C++ arithmetic uses **64-bit significands** in extended long double (not IEEE binary64's 53-bit significand); selected replays use 113-bit significands. Separate products/additions and no FMA; no overflow/underflow tests. There were no numerical failures.

## 2. Modified-field propagation for phase and invariants

With the usual conventional signed B-series coefficient errors, write the formal modified vector field through two grades as

\[
\mathbf f_h
\coloneqq\mathbf f+h^p\mathbf d+h^{p+1}\mathbf m,
\qquad
\mathbf m=\mathbf d_{p+2}
-\tfrac12(D\mathbf f\,\mathbf d+D\mathbf d\,\mathbf f).
\tag{1}
\]

Here \(\mathbf d\) and \(\mathbf d_{p+2}\) are the signed differential contractions of the order-\(p+1\) and order-\(p+2\) local error coefficients. Expanding the flow of \(\mathbf f_h\) through order \(p+2\) proves (1). On rooted trees the two derivative terms extend a tree by one root and add a leaf at each vertex, respectively, with multiplicity. The exact signed coefficient transformation is the one already used in the two-grade study.

For the two circular models, the polynomial field has the form \(L\mathbf y+\|\mathbf y\|^2 N\mathbf y\) with fixed matrices \(L,N\). Hence all elementary differentials at \((1,0)\) are rational. The complete \(\mathbf d,\mathbf m\) contractions agree exactly, for all 26 tableaux, with an independently expanded direct rational RK polynomial step and the derivative correction in (1). Rotational equivariance gives \(D\mathbf d\,\mathbf f=\omega J\mathbf d\) on the true circle; it is also checked directly with the polynomial expansion.

### Hamiltonian phase is coupled to invariant drift

For an integrable periodic orbit let \(I\) be its invariant and \(\vartheta\) its normalized angle, with frequency \(\Omega(I)\). Perturb the vector field by \(\epsilon\mathbf d\); to first order along the unperturbed orbit the perturbed invariant and phase errors obey

\[
\dot{\delta I}=a(t),\qquad
\dot{\delta\vartheta}=\Omega'(I)\delta I+b(t),
\quad
a(t)\coloneqq\nabla I\cdot\mathbf d,\quad
b(t)\coloneqq\nabla\vartheta\cdot\mathbf d.
\tag{2}
\]

These are the derivatives with respect to \(\epsilon\) at zero. For a period \(P\), define

\[
A\coloneqq\int_0^P a(t)\,dt,\quad
B\coloneqq\int_0^P b(t)\,dt,\quad
C\coloneqq\int_0^P(P-t)a(t)\,dt.
\tag{3}
\]

After \(N\) periods, the first-order derivatives are

\[
\delta I=NA,\qquad
\delta\vartheta=NB+\Omega'(I)
\left(\frac{PN(N-1)}2 A+NC\right).
\tag{4}
\]

Apply the same formula separately to \(\mathbf d\) with multiplier \(h^p\), and \(\mathbf m\) with multiplier \(h^{p+1}\). A quadratic-in-time term arises *without* any numerical instability of the true orbit. Simply integrating the tangential local error misses it.

For the radial Hamiltonian \(I=\|\mathbf y\|^2\), \(\Omega=1+I/2\), and \(a,b\) are constant on the exact circle for each equivariant defect. In particular the phase contribution at time \(T\) is \(h^p(Tb+T^2a/4)\), with the analogous next-grade term.

There is an exact parity reason to retain the next grade. If an involution \(S\) reverses the field, \(\mathbf f(S\mathbf y)=-S\mathbf f(\mathbf y)\), induction on tree order shows

\[
F_t(S\mathbf y)=(-1)^{|t|}SF_t(\mathbf y).
\tag{5}
\]

At the radial initial point fixed by the reflection, every odd-grade differential is tangential and every even-grade differential is radial. Thus an even-order RK method has exactly zero principal invariant drift on this example; the next modified grade matters. An unsigned norm cannot identify which observable the leading residual affects.

For the pendulum \(q'=v\), \(v'=-\sin q\), take initial \((q,v)=(0,1)\). The energy and corresponding normalized phase are

\[
E\coloneqq v^2/2+1-\cos q,\qquad
\vartheta\coloneqq\frac{\pi}{2K(E/2)}
 F\bigl(\operatorname{atan2}(\sin(q/2),v/2)\mid E/2\bigr)
 \pmod{2\pi}.
\tag{6}
\]

Here \(K\) and \(F\) are the complete and incomplete elliptic integrals of the first kind. The exact orbit is \(q(t)=2\arcsin(\operatorname{sn}(t\mid1/4)/2)\), \(v(t)=\operatorname{cn}(t\mid1/4)\). The period is \(4K(1/4)\); the exact phase frequency at energy \(E\) is \(\pi/(2K(E/2))\). The solver tracks winding, so phase is not silently reduced modulo \(2\pi\).

Compute (3) on the analytic orbit at high precision, using exact tree derivative recursion for \(-\sin q\) and the analytic phase gradient. Reflection \((q,v)\mapsto(-q,v)\) makes the energy integral vanish at odd grade and the direct phase integral vanish at even grade; these parity zeros are imposed exactly. For even grade \(C=PA/2\); for odd grade use the sine-series integral of the periodic energy derivative. All method-specific period quadratures at 64 and 128 equally spaced nodes agree to maximum norm-scaled discrepancy **3.68 × 10⁻²²**; the computed values required by reflection parity to vanish were below \(1.41\times10^{-76}\) before imposing the exact zeros.

### Stable cycle: bounded radial perturbation, accumulating isochron error

The normalized Stuart–Landau example has \(I'=2I(1-I)\), \(\vartheta'=2-I\), and exact limit cycle \(I=1\). The isochron phase is \(\psi\coloneqq\vartheta-\tfrac12\log I\), with exact \(\psi'=1\). Consequently the first perturbative terms for a signed field defect are

\[
\delta I(T)=a\frac{1-e^{-2T}}2,
\qquad
\delta\psi(T)=bT,
\tag{7}
\]

where \(a=2d_x\), \(b=d_y-d_x\) at \((1,0)\). Apply the same expressions to the next modified grade. The stable amplitude bias does not grow indefinitely, unlike Hamiltonian invariant drift.

Equations (1)–(7) give first-order perturbative predictions at fixed horizon and sufficiently small step. They are not an assertion of convergence of the infinite modified series, or a uniform error theorem over horizons growing with inverse powers of the step.

## 3. Long-time periodic results

Here are actual invariant and **unwrapped** phase errors after 256 periods with 64 steps per period.

| Same-polynomial p4 methods | Classical RK4 invariant / phase | 3/8 rule invariant / phase |
|---|---:|---:|
| Nonlinear radial Hamiltonian | −1.7066e−4 / −.049401 | +4.7670e−5 / +.009999 |
| Nonlinear pendulum | −1.0911e−4 / +.013034 | −1.3108e−4 / +.015858 |
| Stuart–Landau | −1.4777e−5 / −.001511 | −8.0834e−6 / −.001259 |

All eight p4 control tableaux have precisely the order-four Taylor stability polynomial. The generic relative principal maxima tie. The two traditional tableaux' invariant drift even has opposite sign on the radial example, and their ordering reverses between the radial and pendulum cases. No polynomial-only or unsigned worst-tree score explains these differences.

For classical RK4 on the radial problem, the direct principal phase prediction at 256 periods is −.0036664, whereas including the two-grade action-frequency feedback predicts −.0491835, close to the measured −.0494007. For the 3/8 rule the direct principal contribution is negative (−.0027825) while the actual final phase error is positive; the two-grade feedback predicts +.0113784. The Hamiltonian action error approximately doubles between 128 and 256 periods, but the radial phase error increases by a factor of 3.72 for classical RK4. On Stuart–Landau the same method's invariant errors at these two horizons coincide to the displayed digits and its isochron error doubles.

To compare without giving an unlimited-horizon interpretation to a formal expansion, the following uses the **predeclared small-predicted-drift** diagnostic: the two-grade predicted invariant and phase magnitudes are at most .01 and .1 respectively. All unrestricted-horizon comparisons remain in the archived summary. Within a model, order, grid and time, compare method-pair log magnitude ratios. Weight constructor pairs and models equally; the p4 eight-method comparison is a single controlled family exercise. Log-ratio skill equals one minus squared prediction error divided by the equal-method-error baseline's squared log ratio. Zero predicted leading coefficients are not replaced by arbitrary positive numbers.

| Order | Relative max: invariant / phase skill | Signed two-grade modified field: invariant / phase skill |
|---:|---:|---:|
| 4 | 0 / 0 | .9221 / .9467 |
| 5 | .8008 / .6883 | .9086 / .9376 |
| 6 | .7309 / .5568 | .99985 / .99524 |
| 7 | .7759 / .4528 | .99964 / .94531 |
| 8 | .3216 / .3282 | .9410 / .9451 |

For p4 phase, retaining the two grades but dropping the action-frequency propagation term reduces skill from .947 to .203. Even-order principal-only invariant comparisons cover only about a third of the cases because the two Hamiltonian leading drifts vanish exactly. Orders seven and eight have only two independently published methods each. Selected 64/113-bit precision replays give maximum invariant and phase discrepancies 6.61e−18 and 1.99e−15. The declared primary magnitude floor was 1e−15; a more conservative 1e−14 sensitivity check gives p8 two-grade skills .9285/.9752, with negligible changes at lower orders. No precision-sensitive tiny error is treated as a certified exact zero.

These are substantial improvements in **problem-aware prediction**, not new intrinsic scores. Finite-step cancellation can still defeat two grades. For example the p5 Dormand–Prince radial invariant error at 256 periods/64 steps is −9.40e−6 against a two-grade prediction −1.36e−5, and its Stuart–Landau radial-bias sign differs from the predicted sign there. Higher grades can matter even when the overall perturbation is small.

## 4. Chaotic statistical observables: use finite-sample uncertainty

The Lorenz and Rössler models are the standard polynomial systems at their stated parameters. They are not new application structures. Eight frozen independent initial-state draws are used for each model and method. Burn-in is 64/128 time units and observation length 1,024/2,048 units per seed respectively. Compare three decreasing ERK step sizes and **independently implemented degree-16 Taylor series** at two smaller reference steps. The latter recurrence uses polynomial coefficient convolution, not the tested RK family.

All methods observe at the same physical times (spacing 1/4 for Lorenz, 1/2 for Rössler), using seven frozen observables \(x,y,z,x^2,y^2,z^2,xy\). Use eight blocks per seed but compute statistical dispersion on the whole seed, not on every autocorrelated observation or block. This is 960 complete method/seed trajectories plus 32 reference trajectories, yielding **7,936** block records; there were no numerical failures. Exact rational degree-16 Taylor polynomials at two seeds and both reference grids independently match the C++ evaluation within 6.93e−19; degree-16 and degree-24 polynomials differ by <7.03e−28 on those local checks. These checks do **not** certify individual long chaotic trajectories or the invariant measure.

The two independently refined reference ensembles already differ: the largest absolute paired whole-seed standardized mean difference among the seven observables is .77 in Lorenz and 2.12 in Rössler. These are descriptive standard-error diagnostics, not p-values or rigorous invariant-measure confidence intervals.

| Model | Largest / middle / smallest ERK step | Counts of the 140 method–observable differences exceeding 2 paired standard errors |
|---|---|---:|
| Lorenz | 1/16, 1/32, 1/64 | 21 / 10 / 13 |
| Rössler | 1/8, 1/16, 1/32 | 9 / 5 / 4 |

Counting these correlated tests does not estimate a population significance level. For each method we also measure its seven mean differences relative to the finer reference's whole-seed standard errors (a diagnostic with equal declared observable weights). At p5 the relative-max and conventional-norm pair-ranking concordances for this standardized mean distance are both just .528, with strongly negative log-ratio skill. The values do not improve monotonically on every step refinement, and the two reference refinements themselves illustrate the finite-sampling effect. Larger independent ensembles would be needed to distinguish small systematic invariant-distribution biases. There is no post-decorrelation pointwise comparison in this result.

## 5. A different exact diagnostic survives chaotic decorrelation

Quadratic **flow balances** can be measured without assuming a known invariant measure. For one component, augment the exact ODE by \(w'=2y_j f_j(\mathbf y)\), so \(y_j^2-w\) is an invariant. Write \(k_i\) for the RK slopes. For exact arithmetic, the one-step balance defect satisfies

\[
\begin{aligned}
\Delta(y_j^2)-2h\sum_i b_iY_{ij}k_{ij}
=h^2\sum_{i,l}(b_ib_l-b_i a_{il}-b_l a_{li})k_{ij}k_{lj}.
\end{aligned}\tag{8}
\]

This follows directly by expanding the square and subtracting the stage quadrature; the underlying observable need not be conserved by the ODE. Accumulate the right side in its algebraically reduced form using signed compensated summation (equivalently \(h^2[(\sum b_i k_{ij})^2-2\sum b_i (\sum_l a_{il}k_{lj})k_{ij}]\)). As a separate check, accumulate the actual stage quadrature and compare with the endpoint-square difference. Maximum absolute discrepancy between the two block-rate evaluations is 4.45e−16; the largest relative discrepancy between aggregate normalized balance vectors is 7.28e−9.

Substituting the rooted-tree expansion of the stage slopes gives the grade-\(n\) coefficient, summed over ordered tree pairs \(|t|+|u|=n\), with coefficient

\[
\frac{w(t)w(u)-w(t\#[u])-w(u\#[t])}{\sigma(t)\sigma(u)}
\tag{9}
\]

on \(F_t^{(j)}F_u^{(j)}\), where \(w\) is the elementary weight, \([u]\) extension, and \(\#\) rooted sum. In both polynomial chaotic models, for all 20 tested tableaux an independent direct rational stage-polynomial expansion proves that the coefficients below defect grade \(p+1\) vanish and verifies exactly the grade-\(p+1\), \(p+2\) expressions (40 checks).

To predict the modified-field balance rate, average the signed polynomial tree-pair contractions on **independent reference states**, sampled every two time units (4,096/8,192 states per reference resolution). For the next modified grade subtract half the derivative along the exact field of the principal balance coefficient, as follows by integrating the modified drift of the exact augmented invariant over one step. At a truly stationary distribution the mean derivative is zero; at finite sample it is not necessarily zero. Both the raw two-grade predictor and this corrected one are retained. Compare the observed and predicted three-component balance-rate vectors after dividing each coordinate by the corresponding mean square state from the finer reference. This reference scaling makes vector discrepancies comparable within the model, not an intrinsic tableau choice.

| Model and increasingly fine ERK step | Median relative vector discrepancy, principal only | Median relative vector discrepancy, signed two modified grades |
|---|---|---|
| Lorenz 1/16, 1/32, 1/64 | 1.221 / .514 / .236 | .729 / .204 / .081 |
| Rössler 1/8, 1/16, 1/32 | .937 / .615 / .319 | .685 / .339 / .152 |

The median is over the 20 fixed tested outputs, not 20 independent method families for every order. Large finite-step discrepancies still occur. The signed prediction improves broadly as the step is refined; the comparison is not a universal finite-time bound and does not identify invariant-measure bias. Across the published p5 family comparisons the relative tree max attains balance-magnitude log-ratio skill .790, the conventional principal norm .700, the quadratic-pair coefficient norm .666, and the two-grade modified balance prediction .812. At p6 they give .588/.685/.839/.901. This reinforces the distinction between signed, problem-conditioned balance estimates and generic scalar scores.

**Scope.** Classical local error order, long-time invariant drift, accumulated phase, integral balances, and statistical observables are all different targets. The period propagator and quadratic balance calculation give transparent model-aware explanations; they do not justify adding a universal signed-drift scalar to the problem-independent scorecard. Nothing here certifies invariant distributions, infinite-horizon shadowing, symplecticity of explicit RK, adaptive errors, or a numerical frequency distribution of real-world workloads.

## Replay

Set `RK_BENCHMARK` to the prior exact high-order tableau fixture (tables.py and published-tableaux.json) and `RK_P4_RATIONAL` to the preceding rational near-optima packet containing tableaux.py. Python dependencies: gmpy2, mpmath, NumPy. The C++ run uses GCC/quadmath and a platform with 64-bit extended long-double significands, checked at startup. IEEE double is not substituted silently.

    export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
    python prepare.py
    sha256sum -c DESIGN.sha256
    g++ -O3 -std=c++17 -ffp-contract=off -fno-fast-math solver.cpp -lquadmath -o solver
    g++ -O3 -std=c++17 -ffp-contract=off -fno-fast-math reference_check.cpp -lquadmath -o reference-check
    python run.py all --workers 3
    python run.py gather
    python modified.py
    python periodic_analysis.py
    python reference_check.py
    python balance.py
    python chaos_analysis.py

To regenerate the signed reference moments alone, `python run.py reference` supplies the uncopied reference samples in the disposable cache. The prior sample streams are also bound by small hashes. The summary scripts themselves replay from the compact archived periodic/error-block data and signed reference coefficients, without integrating any trajectory. This is ordinary exact-rational and numerical mathematical evidence, not a new Lean theorem or stage-bound advance.
