# How many signed local-error grades matter?

This is a targeted follow-up on 13 already frozen primary formulations from the memory/electrodiffusion, analytic nonpolynomial, and transport/optimization holdouts. No new ODE, model signature, constructor, or data-informed parameter choice is introduced. The motivating anomaly was the order-nine logarithmic Cahn–Hilliard near-barrier case, where two signed grades sometimes gave a weaker finite-step prediction. The six tested depths are applied to **all** 52 already exact-order-checked methods and all 13 formulations, not just that failure.

## Exact mathematical quantities

For a method of order \(p\), let the exact local error vector at an initial state and step length \(h\) be
\[
 \mathbf E(h)\coloneqq
       \Psi_h(\mathbf y_0)-\varphi_h(\mathbf y_0),
 \tag{1}
\]
where \(\Psi_h\) is its exact-tableau RK map and \(\varphi_h\) is the true ODE flow (in the frozen chart and at the prescribed initial time). The signed Taylor approximation of depth \(d\) is
\[
 \mathbf S_d(h)\coloneqq
      \sum_{j=1}^{d} h^{p+j}\mathbf e_{p+j},
 \tag{2}
\]
where \(\mathbf e_n\) are the actual Taylor coefficients of (1), including all elementary differential signs and symmetry factors. This is a problem-conditioned error vector, not an intrinsic tableau norm.

Use the earlier exact intended tableau coefficient intervals, formal Taylor jets for the analytic or polynomial vector fields, and the previously validated true-flow endpoint certificates. Compute the coefficients through \(p+6\le18\) by truncated-series recursion directly on the true flow and the RK stages; do not enumerate rooted trees or approximate derivatives by finite differences. All 73,458 lower-grade vector components enclose zero. At each actual step, the interval-evaluated intended RK increment minus the independently certified true-flow increment encloses (1).

The two relevant comparisons are the relative **error-vector** tail
\[
 \frac{\|\mathbf E(h)-\mathbf S_d(h)\|_2}{\|\mathbf E(h)\|_2}
 \tag{3}
\]
and the same-order no-fit log error-ratio skill across distinct constructor families using the norm of (2) as predictor. RMS versus Euclidean makes no difference in either ratio, since the dimension is fixed within a case. These are distinct: ranking/ratio accuracy can conceal a poor estimate of the individual vector, especially if both methods err similarly or if an aggregate is dominated by larger error ratios.

Every vector box has exact rational squared-RMS bounds: if its component magnitudes lie in \([l_i,u_i]\), then its squared RMS is between the means of \(l_i^2\) and \(u_i^2\). Use Arb outward endpoints represented as exact dyadic rationals for those sums. Thus the squared ratio (3) has lower/upper rational bounds by dividing tail bounds by the opposite actual-error bounds. The printed square-root statistics are floating approximations of those bounds. The actual-error lower RMS is at least \(1.33\times10^{25}\) times the reference radius in all cases. The relative spread of any squared prediction norm enclosure is at most \(3.91\times10^{-106}\); narrow prediction intervals do not imply that a truncation of the signed series is accurate.

There are 6,084 intended method/state/step comparisons, all resolved (no numerical failure or excluded zero in the selected sample), and six depth estimates each. All models, states, steps and coefficients are pinned to the earlier packets. No MPFR low-precision arithmetic experiment is repeated here; (1)–(3) concern mathematical truncation only.

## Main evidence

Ratio skill uses the same equal-formulation and equal distinct-constructor-pair bucket weighting as before: compare the log2 predicted norm ratio with the log2 actual error norm ratio at each matching order, model, state and step. Within each parent-family pair and formulation take the mean squared deviations and actual squared log ratios; weight families equally within formulation and formulations equally. Skill is one minus the ratio of those aggregates. It is not population \(R^2\). Rank concordance omits truth ties and counts predicted ties as half.

Across the eight tested orders, each depth gives the following ranges of aggregate skills/ranks, **largest of the per-order 99th percentiles** of (3), and worst individual relative vector-tail upper bound:

| Signed grades retained | Ratio skill range | Rank range | Largest per-order P99 | Worst individual tail |
|---:|---:|---:|---:|---:|
|1|.388–.997|.812–.993|5.392|54.461|
|2|.9754–.99985|.9829–1|.6394|8.6835|
|3|.99683–.999999|.99972–1|.08538|1.03263|
|4|.999334–.99999999|.99145–1|.018916|.32660|
|5|.999943–.99999999995|1–1|.002956|.08857|
|6|.99999721–.9999999999999|1–1|.0003209|.02020|

The per-order percentile statistics simply describe the nested method/state/step records; they do not impart independent-sample probability weights. Order nine has only two distinct constructor families and its ranking fluctuations must be interpreted accordingly.

The second grade markedly improves aggregate ratio prediction, but is not uniformly accurate on individuals. The worst examples and full per-order distributions are retained. For example:
- Order six, TsitourasPapakostas6 on the reversible-electrode model, state 0, H/2: principal-only vector tail 54.461 times the actual error.
- Order five, Bogacki–Shampine on the exponential-memory model, state 2, H: two-grade vector tail 8.683 times the actual error. The median two-grade relative tail for order five is only .001005.
- Order nine, Tsitouras9 on logarithmic CH (near-barrier state 2, H): tails of depths 1–6 are approximately 2.746, 2.280, .9703, .3266, .08857, .02020. The order-nine log-CH constructor-pair magnitude skills improve .877,.764,.968,.993,.999407,.999971. Depth 2 is actually worse than depth 1 for this model's ratio skill. This is a genuine higher-grade effect at finite \(h\), not reference error or coefficient rounding.

Six grades are extraordinarily accurate on this finite panel, including all constructor rankings, but the worst vector tail is still about 2%. Neither the high aggregate skills nor the maximum here is a theorem for arbitrary workloads.

## A principled contextual diagnostic, with a strict limitation

The script also records the dimensionless signed cancellation quantity
\[
 \frac{\|\mathbf S_d(h)\|_2}
      {\sum_{j=1}^{d}\|h^{p+j}\mathbf e_{p+j}\|_2}
 \tag{4}
\]
and the next-term ratio
\[
 \rho_d(h)\coloneqq
       \frac{\|h^{p+d+1}\mathbf e_{p+d+1}\|_2}
            {\|\mathbf S_d(h)\|_2}.
 \tag{5}
\]
Both can be evaluated without a reference after the required derivatives/series are known, and involve no fitted weights. Cancellation (4) can become strikingly small: for order-six two-term sums the minimum is about .00491. In this panel (5) is often a useful empirical tail indicator. For depths 2–3, the median actual relative vector-tail upper divided by (5) is close to one for each order (the denominators differ, since (3) uses true error). However it is **not** a rigorous upper bound. For the frozen sample, the exact rational squared-ratio tests found zero cases with next-term ratio strictly below 1% but actual relative vector tail strictly above 10%, over all depths 1–5. Those thresholds are just a diagnostic, not a recommended tuning constant or universal stopping rule.

There is a simple mathematical reason no fixed number of additional Taylor grades, or the next term alone, supplies a universal finite-step certificate. For any fixed real tableau with clocks \(c_i\), consider the scalar nonautonomous polynomial ODE
\[
 y'=t^L\prod_i(t-c_i)^2,\qquad y(0)=0 .
 \tag{6}
\]
For the unit step every stage right-hand side vanishes exactly; the RK increment is zero, while the true increment is the strictly positive integral of this nonnegative nonzero polynomial on \([0,1]\). For a variable step starting at zero all Taylor coefficients of its local error through degree \(L\) vanish, and \(L\) can be arbitrarily large. This is an adversarial mathematical test, never an added application count. One can make the inspected sum nonzero and its next term zero as well: add a fixed lower-degree forcing term with nonzero quadrature error, and multiply the delayed polynomial by an arbitrary constant. The inspected coefficients are unchanged while the unit-step error becomes arbitrarily large. A rigorous adaptive stopping guarantee needs additional analytic remainder information.

The empirical conclusion is therefore narrower and more useful: retain the signed profile, not just a static positive norm; two grades are often an excellent inexpensive *relative to deeper jets* contextual baseline, but when finite-step accuracy of a particular pair matters, inspect deeper terms and cancellation. The exact cost depends on the RHS and automatic-differentiation strategy, so this packet does not claim that formal-jet evaluation is preferable to actual integration per step. An intrinsic tableau score still cannot capture problem-specific signs, higher-grade terms, coordinate charts or actual arithmetic.

## Reproduction

Run ./reproduce.sh [research-directory] (default parent). It verifies pinned source hashes, reconstructs the four transport reference families as needed and uses the saved certified references on the other nine, produces raw and summarized signed-depth observations, and checks their canonical hashes. No duplicated tableaux or raw caches need be committed. The full final deterministic replay independently matched the same raw and compact summary hashes.
