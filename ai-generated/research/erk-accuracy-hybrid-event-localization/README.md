# Event localization, reset maps, and Runge–Kutta accuracy

**Conclusion.** A high-order tableau does not define a high-order hybrid solver. Event detection, interpolation, root tolerance, and the state reset are independently important. This study tests actual event localization and repeated switching/reset, not just the error of an unresolved kink. The previously chosen smooth-error scorecard remains useful inside each smooth branch; adding a universal intrinsic “event accuracy” scalar is not justified.

## 1. Frozen independent mechanisms

| Model | Hybrid structure | Reference |
|---|---|---|
| Inelastic bouncing ball | Discontinuous velocity reset at a downward position crossing | [Hybrid zero-crossing model and simulation](https://escholarship.org/uc/item/9pb477q2). Constant gravity and restitution give exact impact times. |
| Time-dependent thermostat | Two continuous-state, hysteretic heating/cooling modes | [Two-mode hybrid thermostat](https://cdn.aaai.org/Symposia/Spring/1999/SS-99-05/SS99-05-017.pdf). The frozen variant has an explicit time ramp in its ambient/target temperatures. Each branch has a closed-form exponential solution. |
| Spring–block Coulomb stick/slip | Constraint release, slip, then static reattachment | [Nonlinear dynamics of dry friction](https://arxiv.org/abs/chao-dyn/9707004), [analytic stick-mode durations with constant belt velocity](https://www.sciencedirect.com/science/article/pii/S0022460X15004265). Exact periodic slip/stick branches. |
| Conical draining tank with threshold refill | Nonlinear smooth drainage punctuated by ideal instantaneous height reset | [Conical-tank Torricelli model](https://www.math.uwaterloo.ca/~sdalessi/EJP-2021Torricelli.pdf), [nonlinear water reservoir](https://doi.org/10.3390/hydrology7020023). Refill at a prescribed lower height is a deliberately idealized hybrid rule. |

The sources identify the mechanisms; the numerical parameters, threshold and reset conventions are literal dimensionless examples, not parameter fits. All equations, modes, thresholds, initial states, step sizes and finite horizons are in the frozen `design.json` and `models.py`. These are four new **hybrid validation mechanisms**, not four additional ordinary smooth ODE support signatures. Several individual smooth branches are close to earlier chain-visible systems. Repeated events, initial grid phases, precision or mesh levels never add application count.

All exact event schedules have finite dwell times, positive guard transversality in magnitude, and no Zeno accumulation on their tested intervals. For example, from an initial height 1 and upward velocity 1/4, the first impact is at \(1/4+\sqrt{33}/4\); restitution is 3/4. Subsequent flight durations form a geometric sequence, and the terminal time 7 precedes its accumulation point.

For the stick/slip problem, the release threshold is \(x=-3/2\). In the slipping branch use the relative position \(x\) and absolute velocity \(v\), with \(x'=v-1\), \(v'=-x-1/2\). At release \(x=-3/2,v=0\); hence

\[
x+1/2=-\cos s-\sin s,\qquad v=1+\sin s-\cos s
\tag{1}
\]

for time \(s\) since release. The first subsequent downward velocity zero is at \(3\pi/2\), where \(x=1/2\). Static reattachment is admissible, and the next stick duration is 2. This is an actual constraint-mode calculation, not smooth friction-regularization.

The conical height \(z\) follows \(z'=-1/(8z^{3/2})\). Its exact positive branch satisfies

\[
z(t_0+s)^{5/2}=z(t_0)^{5/2}-5s/16.
\tag{2}
\]

Reset height to 1 at \(z=1/4\). The initial height 9/16 gives exact first event time 211/320, and subsequent intervals 31/10. The chosen trial steps stay away from the empty-tank singularity.

For the nonautonomous thermostat, a single mode is \(z'=a(M+t/16-z)\), with \((a,M)=(1,3)\) or \((3/4,0)\). Write \(\beta=1/16\). Its exact flow is

\[
z(t)=M+\beta t-\beta/a+
(z(t_0)-M-\beta t_0+\beta/a)e^{-a(t-t_0)}.
\tag{3}
\]

The guard is \(2-z\) when heating and \(z-1\) when cooling.

### Independent reference enclosures

The analytic event times and final states are enclosed using exact rational interval arithmetic; square root, root extraction, exponential and \(\pi\) are rounded outward at 384 bits. For the thermostat, the root of (3) is bracketed by exact rational guard-sign bisection with directed exponential evaluations. Absolute next event time increases with the branch starting time: at fixed \(t\), the derivative of the branch solution with respect to \(t_0\) is \(-z'(t_0)e^{-a(t-t_0)}\), so the respective active guard increases with \(t_0\). Bracket the next root at both endpoints of the previous event-time interval and take the outer interval. The model's hot target remains above its upper switching threshold and its cold target below the lower threshold throughout this calculation. Thus event counts and mode sequences are independent of the numerical RK solver.

| Model | Exact events in horizon | Largest certified event/final state interval width |
|---|---:|---:|
| Bouncing ball | 4 | <2.43 × 10⁻¹¹⁵ |
| Thermostat | 7 | <1.24 × 10⁻⁷³ |
| Stick/slip | 4 | <3.05 × 10⁻¹¹⁵ |
| Tank refill | 2 | <2.54 × 10⁻¹¹⁶ |

The complete interval endpoints and analytic pre/post-reset states are archived in `analytic-reference.json`. A near-grazing or multiple-crossing calibration below is separate from these regular transverse physical examples.

## 2. Five different algorithms, one tableau at a time

The same tableau and direct Butcher arithmetic are used inside each branch; no trial stage switches mode. The macro grid starts at zero. After localizing an event, the solver applies the identical guard projection/reset and integrates the remainder of the current macro interval in the new mode. We compare:

1. **Grid delay:** detect a sign crossing, apply the reset at the trial endpoint.
2. **Linear:** interpolate between numerical branch endpoints and find the zero of that affine guard path.
3. **Hermite:** the ordinary cubic Hermite interpolant using endpoints and their branch derivatives. This uses two additional RHS evaluations per detected crossing and is **not** a specially derived RK dense-output formula.
4. **Re-step:** evaluate the *same* RK method for fractional trial steps from the left state, solving for its guard zero.
5. **Event oracle:** split directly at the independently calculated true event times, but integrate the smooth branches numerically and apply the same reset. It removes localization error by giving information not available to a general solver.

Hermite and re-step use the same safeguarded secant/bracket root routine, stopping at scalar guard residual or normalized bracket width \(2^{-150}\). The cost accounting counts each RHS evaluation, including rejected full trials and fractional re-steps. It does not count root algebra as an RHS evaluation. Implementations with FSAL, cached stages, custom continuous extensions or other root solvers can have different costs.

All calculations approximate exact arithmetic at 192 bits (separate products/adds, no FMA). Selected complete solves at 256 bits differ in the stored final state by less than 1.87 × 10⁻⁵⁷. Comparisons below the declared \(2^{-125}\) accuracy floor are not assigned convergence rates. This experiment does **not** try to tune root tolerances for ordinary hardware, or assert floating-point robustness in regimes with zero dwell time.

The one-event test uses the exact left state at \(\tau-\alpha h\) before the first occurrence of each transition kind, with \(\alpha=j/8\), \(1\le j\le7\). Four step sizes and 29 exact ERK methods (including eight extrapolation stress controls, Heun 2, classical RK4 and the 3/8 rule) furnish **24,360** complete policy records. Every lower order condition and a failure at the next grade are checked exactly. Twenty-one published/baseline methods over four complete hybrid trajectories and four refinements furnish **1,680** complete trajectory records. No code failures occurred. The local phase sweep is not a simulation of 7 independent physical initial conditions.

## 3. Why interpolation order is a separate issue

Let \(g(t)\) denote the scalar guard evaluated along the exact pre-event branch, with \(g(\tau)=0\), \(g'(\tau)\ne0\), and let the phase in the step be \(\alpha\). From the linear and cubic Hermite interpolation remainders, respectively, the leading timing errors (numerical minus true) are

\[
\begin{aligned}
\delta\tau_{\rm linear}&=-\frac{g''(\tau)}{2g'(\tau)}\alpha(1-\alpha)h^2+o(h^2),\\
\delta\tau_{\rm Hermite}&=\frac{g^{(4)}(\tau)}{24g'(\tau)}\alpha^2(1-\alpha)^2h^4+o(h^4).
\end{aligned}\tag{4}
\]

These formulas hold for the exact endpoint interpolants, and also for the sufficiently high-order numerical branch endpoints used here, because their endpoint and derivative errors contribute at higher order. They assume a simple root, not a sign-bracketing guarantee in an arbitrary step.

For the quadratic ball, writing \(v^-<0\) for the preimpact velocity, (4)'s linear formula specializes to the following **exact** timing difference for every exact-arithmetic ERK with order at least two:

\[
\delta\tau_{\rm linear}
=\frac{\alpha(1-\alpha)h^2}{2(v^-+(\alpha-1/2)h)}.
\tag{5}
\]

The signed chord timing prediction agrees at the recorded binary64 displays in all 812 ball/method/mesh/phase records. The cubic Hermite interpolant is exact on this quadratic motion, and re-step is likewise exact apart from the root tolerance and computational precision. On a linear stick release branch even the linear interpolant is exact to those limits. The other four transition kinds have genuinely nonzero interpolation errors.

For the published p5–8 methods the median finest-phase observed vs leading timing discrepancies in (4) are below 2.60% (linear) and 2.80% (Hermite), apart from the exact or vanishing-leading cases just described. The largest discrepancies over their phases are 3.95% and 4.25%, respectively. This is a direct explanation of timing error that does not need any newly fitted tree norm.

| Nontrivial phase-sweep transition | Grid-delay local timing order | Linear | Hermite | Re-step timing order, p5 / p6 / p7 / p8 |
|---|---:|---:|---:|---:|
| Tank refill | 1.000 | 2.000 | 4.002 | 5.954 / 6.916 / 7.882 / 8.795 |
| Thermostat heat-start | 1.000 | 2.000 | 4.000 | 6.017 / 7.516 / 8.010 / 9.012 |
| Thermostat heat-stop | 1.000 | 2.000 | 4.000 | 6.022 / 7.521 / 8.014 / 9.015 |
| Stick-slip reattach | 1.000 | 2.000 | 4.000 | 5.952 / 7.492 / 7.971 / 9.028 |

These are empirical last-two-mesh medians, not asymptotic theorem proofs. The two p6 published formulas with linear order seven are visible in the affine thermostat and slip branches, giving the intermediate p6 median near 7.5. For the ball the linear event order is exactly two; the high-order policies are below the floor. For stick release, linear/Hermite/re-step are all below the floor.

## 4. Actual repeated-event trajectory accuracy and cost

At the finest grid the following are median final-state RMS errors and median RHS evaluation counts over the **18 published p5–8 outputs**. State units are compared only within an individual equation.

| Model | Linear error / calls | Hermite error / calls | Re-step error / calls | Exact-event-time oracle error / calls |
|---|---:|---:|---:|---:|
| Ball | 3.34e−3 / 812 | <floor / 820 | <floor / 1001 | <floor / 812 |
| Thermostat | 4.79e−4 / 1393 | 6.16e−9 / 1407 | 1.92e−12 / 1694 | 5.96e−14 / 1393 |
| Stick/slip | 5.60e−4 / 1589 | 3.77e−8 / 1595 | 1.85e−10 / 1694 | 9.20e−11 / 1589 |
| Tank | 3.07e−6 / 8974 | 3.37e−10 / 8978 | 4.85e−15 / 9058 | 6.61e−21 / 8974 |

Over all grids and the 21 published/baseline methods, endpoint delay gives the wrong event count or final mode in **84** trajectories (63 ball, 21 thermostat), while all four localized/split policies recover the exact event counts and modes. The remaining grid-delayed runs may have the correct number of events but significant phase error. Delaying a reset also changes the subsequent path; one should not interpret every count discrepancy as a missed crossing of the original continuous branch.

The event oracle is a diagnostic, not a competing realizable solver. Nor need it minimize every signed final error because timing and branch discretization can cancel in other policies. In the nonlinear tank, the state immediately after each reset is *exactly* 1 for all policies, even the poorly timed grid delay. A post-reset state error of zero therefore says little about final-time accuracy. The same issue occurs with a threshold projection in the thermostat.

## 5. Role of the signed tree residuals when we re-step

For this algorithm the numerical fractional branch step has ordinary exact-arithmetic error. At true event time \(\tau\), let \(\mathbf e\) denote its local state error from the given exact left state. To first order,

\[
\delta\tau=-\frac{D_y g\,\mathbf e}{g_t+D_y g\,\mathbf f^-}.
\tag{6}
\]

The guard is composed with time and state here. This is obtained by expanding its root equation, not by choosing another tableau norm. The numerator can be computed from the signed rooted-tree coefficients through one or two grades, using the actual branch's elementary differentials. For the tank the scalar derivatives of \(-z^{-3/2}/8\) are explicit; the other three models have affine time-augmented branch Jacobians. Thus no numerical differentiation or error-model fitting enters this timing prediction.

Compare same-order distinct-construction-family pairs (omit actual ties in ranking; preserve positive magnitudes; no root-error floor replacement). Give each of the non-floor models equal weight, then equal weight to its transition kinds and the phase/mesh conditions. Log-ratio skill is one minus squared log-error-ratio prediction error divided by the equal-errors baseline's squared log ratio.

| Re-step local event timing, published methods | p5 | p6 | p7 | p8 |
|---|---:|---:|---:|---:|
| Maximum relative principal tree discrepancy | .8447 | .5735 | .2031 | −.2348 |
| Actual signed principal guard contraction | .9425 | .9652* | .5885 | −.0028 |
| Actual signed two-grade guard contraction | **.9833** | **.9996** | **.9010** | **.7541** |

*The single principal-grade p6 log skill covers just 44.44% of its positive actual pairs, owing chiefly to vanishing chain defects. The next-grade result has full coverage. Higher orders have only two independently published construction families each. The nonlinear tank alone gives relative-max skills .241/−1.490/.176/.124 and two-grade guard skills .9983/.9943/.8976/.7446. Only the latter uses the problem's guard and derivative data.

Two independent fixed-stability-polynomial comparisons on the nonlinear tank are especially informative:

- Classical RK4 versus the 3/8 rule share the order-four Taylor stability polynomial and the maximum relative principal defect. Nevertheless the 3/8 rule has smaller event-time error in **all 28** re-step phase/mesh comparisons, by median factor **1.3352**. The conventional norm scores .6845 in log-ratio skill, and the signed principal/next-grade predictions .9694/.99924.
- Dormand–Prince 65 (6) and Verner 65 (6) both have the degree-seven Taylor stability polynomial. The Verner output wins all 28 comparisons on the nonlinear tank, by median factor **1.1020**. Their maximum relative defects tie. The full signed two-grade timing estimate scores .99079.

On the affine branches the corresponding matched-polynomial methods have the same mathematical branch step; differences at vanishing arithmetic scale do not imply an event effect from those nonlinear trees. The nonlinear comparisons demonstrate actual tableau information beyond the polynomial when the event handling algorithm is capable of using it.

## 6. Guard/reset sensitivity is not a tableau quantity

With a transverse guard \(g(t,\mathbf y)=0\) and reset \(\mathbf y^+=\mathbf R(t,\mathbf y^-)\), let a small perturbation be applied before the event at the nominal event time. Substitute (6) when expanding the reset at the shifted event, then transport back to the original time along the post-event flow. The common-time state derivative is the saltation matrix

\[
D_y\mathbf R+
\frac{(\mathbf f^+-D_y\mathbf R\,\mathbf f^--\partial_t\mathbf R)D_y g}
{\partial_t g+D_y g\,\mathbf f^-}.
\tag{7}
\]

See [Kong, Payne, Zhu and Johnson](https://arxiv.org/abs/2306.06862). Formula (7) applies under the usual smooth-branch and isolated transverse-event hypotheses. It also shows why the size of a state-reset Jacobian alone does not determine event sensitivity.

For the inelastic ball with restitution \(e\) and gravitational acceleration 1 the matrix is

\[
\begin{pmatrix}
-e&0\\
-(1+e)/v^-&-e
\end{pmatrix}.
\tag{8}
\]

It can be very large near grazing, regardless of the RK order. The tank reset has zero ordinary reset derivative, but its common-time saltation factor is \(f^+/f^-=1/8\); its timing perturbations are not erased.

The separate `saltation.py` perturbs the analytic before-event state in fixed directions, solves the perturbed event analytically from the smooth branch, applies the correct reset and transports to the nominal time. It uses no RK solve. All six transition types validate (6)–(7) with decreasing perturbations; at perturbation \(2^{-28}\) the largest event-time derivative discrepancy is <1.12e−8 and the largest state-derivative discrepancy <2.96e−9. Stick release is tested along the tangent of its static constraint.

Finally an exact calibration defeats endpoint-only event detection even with a perfect branch integrator: take \(x(t)=(t-1/2)^2-\varepsilon^2\) and a latching flag that switches on at the first downward zero of \(x\). Every order-two or higher RK method integrates the polynomial branch exactly over the unit step. Both endpoints are positive for \(0<\varepsilon<1/2\), but the guard crosses twice and the correct latch is one. An endpoint sign detector leaves it zero. The first slope is \(-2\varepsilon\), so an additive guard error \(\delta\) shifts that root by \(\varepsilon-\sqrt{\varepsilon^2-\delta}\sim\delta/(2\varepsilon)\). At tangency there need not be a sign change at all. This is a mathematical calibration, not another real application count or a theorem about grazing impact continuation.

**Scope.** The sampled events were isolated and regular. General multiple-crossing search, adaptive error control, method-specific continuous extensions, near-sliding event chattering, event-time-dependent reset maps, Zeno treatment and actual finite IEEE root tolerances need separate studies. The results here justify treating event logic, interpolation and guard/reset conditioning as distinct problem/implementation choices, rather than proliferating intrinsic smooth RK scores.

## Replay

The only external numerical fixture is the earlier exact high-order rational-tableau packet (`tables.py` and `published-tableaux.json`). Set `RK_BENCHMARK` to that directory. Python with gmpy2/MPFR suffices.

    export PYTHONDONTWRITEBYTECODE=1
    python models.py
    python run.py freeze
    sha256sum -c DESIGN.sha256
    python run.py local --workers 2
    python run.py global --workers 2
    python run.py gather
    python saltation.py
    python analyze.py

The two compressed observation files retain the complete local and global scalar errors and policy costs, not duplicative raw state trajectories. `analyze.py` replays from these data without any ODE solves. The analytic interval references and exact order-condition coefficients remain separate from the empirical comparisons. This is ordinary mathematical and numerical validation, not a new Lean theorem, stage-bound result, or population-frequency estimate.
