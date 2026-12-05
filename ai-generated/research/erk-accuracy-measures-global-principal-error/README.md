# Propagated principal error in a complete RK solve

A problem's principal local-error geometry need not describe its final error. Differential defects generated at different times are transported by the variational flow, can amplify or cancel, and should be accumulated as **vectors**, not as norms. This gives a simple problem-side explanation of why an intrinsic principal-error norm can rank methods only imperfectly even in exact arithmetic.

## 1. The global principal error operator

Fix an explicit RK method of classical order $p$, a smooth autonomous vector field, a true trajectory $y(t)$ on $[0,T]$, and an initial value common to the method and true trajectory. Use a fixed step $h$ with $T/h$ an integer. Let $\mathbf r$ be its signed relative principal rooted-tree defect vector. The matrix $L(t)$ has columns $F_t(y(t))/(t!\sigma(t))$ for trees of order $p+1$. The one-step exact-arithmetic defect at the true state is $h^{p+1}L(t)\mathbf r+O(h^{p+2})$.

Let $X(T,t)$ be the state variational propagator: a small perturbation at time $t$ becomes $X(T,t)$ times that perturbation at time $T$ to first order. Define

$$
M_T\coloneqq\int_0^T X(T,t)L(t)\,dt .
\tag{1}
$$

Then the numerical state at $T$ minus the true state satisfies

$$
y_h(T)-y(T)=h^pM_T\mathbf r+O(h^{p+1}).
\tag{2}
$$

This is the ordinary leading global error for smooth problems and fixed steps as $h\to0$ with fixed $T$. To see it directly, let $e_j$ be the error at $t_j$. Smoothness and consistency give the derivative of the numerical one-step map as $I+hDf(y(t_j))+O(h^2)$, uniformly along the true trajectory. Standard local-error accumulation with a Lipschitz bound gives $e_j=O(h^p)$. Expanding the numerical step about the true state then gives

$$
\frac{e_{j+1}}{h^p}
=(I+hDf(y(t_j)))\frac{e_j}{h^p}+hL(t_j)\mathbf r+O(h^2).
$$

The scaled error therefore converges with $O(h)$ discrepancy to the linear inhomogeneous variational equation $z'=Df(y)z+L(t)\mathbf r$, $z(0)=0$. Variation of constants gives (1)–(2). Nonautonomous smooth problems can be handled by augmenting the time variable.

For the squared principal final error in a stated state metric, the corresponding problem-side form is the Gram matrix of $M_T$ in that metric, rather than the time average of the local forms $L(t)^{\mathsf T}L(t)$. The normalized form may be zero/undefined if the leading error cancels identically; record this as a cancellation, not evidence of a universally exact method.

For example, on an affine linear problem only the chain column can be nonzero; on $y'=Cy$, commutation of $C$ with the exact flow gives the single column

$$
(M_T)_{\ell_{p+1}}=T e^{TC}C^{p+1}y(0)/(p+1)!.
\tag{3}
$$

For a purely time-forced quadrature equation $y'=\cos t$, summed over one period with $h=2\pi/N$, every RK quadrature with fixed abscissae and weights has exactly zero final increment for $N\ge2$: the cosines at uniformly translated nodes sum to zero. This example need not have small one-step error, so local geometry alone can even miss exact endpoint cancellation. It is a mathematical calibration, not another independent application in the benchmark.

## 2. Independent numerical validation on cached true trajectories

No tableau trajectories were rerun. We use the existing 15 polynomial reference cases (seven physical equation families) from the [higher-order benchmark](../erk-accuracy-measures-high-order-trajectory/). Compute the backward variational propagator from $X(T,T)=I$, $\partial_t X(T,t)=-X(T,t)Df(y(t))$. Use two time interpolants of the cached high-precision reference states: Hermite degree seven and nine, with derivatives from independently contracted elementary differentials. Integrate the propagator numerically (DOP853 with two tighter tolerances), use independent four- and eight-node Gauss–Legendre quadrature on each cached time interval, and accumulate all principal tree columns. Coordinate units are transformed at the output norm consistently with the benchmark. This is a numerical convergence comparison, not interval-arithmetic enclosure.

The largest relative operator discrepancy between the two computations on the 12 retained case variants is $2.23\times10^{-6}$. The largest including stress cases is $2.24\times10^{-4}$ (coarse HIRES transient). As additional validation, the independent closed-form linear-cascade computation (3) agrees for all nonzero principal magnitudes within the tolerance reported in linear-check.txt; zero principal coefficients produce zero propagated prediction. No finite-step linear-order gain is inferred from the convergence comparison.

For comparison with measured final truncation, exclude the benchmark's designated underresolved stiff stress variant, original coarse HIRES transient, and the deliberately unit-rescaled replica. Retain 12 cases in seven physical equation families, each at two time horizons; duplicate low-precision copies of the same exact-arithmetic error are collapsed. For each method at order $p$, compare the measured final error to $h^p\|M_T\mathbf r\|$ in the benchmark's physical-component RMS norm. Exclude exactly zero or insufficiently resolved principal magnitudes from magnitude ratios only; keep them as ranking ties where appropriate. Eight p6 case-horizon-method records have zero principal prediction because of extra linear order. Compute between-tableau-construction-family ranking accuracy with equal hierarchical weighting by physical family, case, horizon and tableau-family pair, matching the earlier local validation.

| Order | Median absolute log2 ratio, coarse mesh | Fine mesh | Fine mesh global-jet ranking | Initial-jet ranking | Maximum relative tree defect ranking |
|---:|---:|---:|---:|---:|---:|
| 5 | .588 | .267 | .945 | .927 | .934 |
| 6 | .759 | .429 | .971 | .859 | .820 |
| 7 | .334 | .167 | .940 | .821 | .857 |
| 8 | .726 | .381 | .929 | .804 | .685 |

The observed improvement of the magnitude ratios when halving $h$ supports the first global term in (2); it does not make the prediction exact at the measured finite steps. The ranking improvements are especially large at p6 and p8 in this small, pre-existing rational tableau sample. Neither the repeated horizons nor the starting regimes are independent equation families. More trajectories and method constructions remain necessary before extrapolating to wider workloads.

The normalized Gram geometry of the final propagated error also changes the coverage diagnostic. At grade nine, the 15 long-horizon propagated forms yield effective residual/shape coverages 7.181 / 6.006, versus 5.839 / 4.247 for their initial-state forms and 7.900 / 3.837 for their time-integrated local RMS forms. Thus simply reporting more local rank after averaging can miss actual distinctions in coherent final errors.

## 3. Scope

The operator (1) is a **problem-side** explanation and test of the truncation scorecard, not a new intrinsic tableau scalar. It is applicable to any principal residual vector and general smooth autonomous systems with a fixed step and final time. A common propagation mechanism also applies to small signed coefficient-induced local defects, though their joint step-size/precision hierarchy involves lower tree grades and nonlinear mixing. Independent arithmetic perturbations and their accumulation require a separate error model. Neither is established numerically by this packet.

For reference, the linear-propagator construction is independent of any method whose errors it later predicts, whereas computing the intrinsic relative defect vector uses only the tableau. This division makes it possible to analyze method-independent structural effects without fitting a particular application's residual weights.

## Reproduction

Use the previous `erk-accuracy-measures-geometry-coverage` packet as a sibling directory (or named `coverage` during development), and the previous finite-step packet needed by that packet. Use the high-order trajectory benchmark with its original cached true-flow states. If those are absent, reproduce the original truth cache using the benchmark's `trajectory.py truth`; for validation use its original trajectories, or regenerate via the benchmark's published scripts. Generate the preceding exact initial-state fingerprint file if the initial-jet comparison is desired.

```sh
python global_jet.py HIGHER_ORDER_BENCHMARK_DIRECTORY
python linear_control.py HIGHER_ORDER_BENCHMARK_DIRECTORY
python validation.py HIGHER_ORDER_BENCHMARK_DIRECTORY
```

Generated matrices and JSON are optional and need not be copied into the repository. The small text receipts report the verified test, not a Lean theorem or stage-count advance.
