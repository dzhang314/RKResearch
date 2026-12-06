# Certified transport, optimization and special-function holdout

Three source-traced mechanisms extend the frozen RK benchmark: periodic shallow-water height/momentum flux, an entropy-regularized transport dual gradient flow, and a Painlevé-II regular IVP with integrated log-determinant derivative. Two related formulations are included but receive no new mechanism credit: the exactly conjugate primitive-velocity shallow-water chart and a logarithmic Flory–Huggins constitutive variant of previously tested Cahn–Hilliard dynamics.

The catalogue records equations, fixed normalized parameters, states, step scales, branch guards and primary sources. These are mathematical finite ODE workloads, not fitted data, flood/shock simulations, actual transport data, or the Hastings–McLeod boundary-value solution. The shallow-water semidiscretization is our simple smooth periodic conservative centered flux with fixed Laplacian viscosity, not a reproduction of Audusse et al.'s hydrostatic reconstruction. The dual transport ODE is Euclidean gradient descent of the matrix-scaling exponential dual potential, not the alternating Sinkhorn iteration or its Wasserstein mirror-flow limit.

The unchanged conservative support audit recognizes all three new mechanisms as distinct noncolliding signatures, preserving the coordinate scaling/permutation replay (260→263). Although the primitive water chart also has a different accepted rational signature, it is explicitly the same underlying mathematical system and adds no count. The logarithmic material-law variant falls outside the existing affine-exponential grammar and adds no count. These are signatures and selected mechanisms, not a probability-representative sample; states, grids and arithmetic formats are nested tests.

## Independently certified references

Reuse the previously peer-audited degree-48 dyadic Taylor residual/tube reference certificate (analytic-nonpolynomial holdout) without changing its constants or acceptance tests. Arb midpoint jets through degree 35 plus interval-centered degree-36 derivative bounds give an exact rational sup residual. Interval Jacobian enclosure and rational Gronwall bound certify the solution throughout every physical segment, propagate endpoint uncertainty and validate the relevant branch. The exact compiled vector fields differ, not the certificate methodology.

All 45 local endpoints and all five global base-state endpoints passed (46 local physical segments and 80 global). Largest local radius 1.557×10⁻⁵⁷, largest global radius 8.917×10⁻⁷⁸. DOP853 endpoint discrepancies at most 4.32×10⁻¹⁶ are independent gross checks only. Symbolic model audit establishes shallow-water mass/momentum conservation, exact primitive/conservative conjugacy, OT additive-potential gauge invariant, Painlevé differential identity, and log-CH discrete mass/energy identities. Independent endpoint interval tests include:
- 10 matching physical-enclosure pairs between the two water charts (same exact initial physical state and horizon),
- 60 linear conservation checks across the models and charts,
- 10 Painlevé identity checks, with $r-v^2+tq^2+q^4=0$,
- 10 strict decreases in the independently enclosed log-CH discrete energy.

Reference raw hashes are deterministic; the run script can regenerate their entire certificates without archived raw tables or reference caches.

## Four primary formulations: 52 exact methods

Use the same pinned previously certified 52-method inventory (orders 4,5,6,7,8,9,10,12 and 3,7,10,5,7,2,6,3 construction families). Three initial states, H,H/2,H/4 local steps; global base-state horizon 8H, 8 or 16 steps. Primary equal-formulation/family-pair analysis includes the conservative water chart, OT flow, Painlevé IVP, and log-CH variant. The primitive chart is excluded from the pooled primary analysis. No additional independent method or underlying CH mechanism is counted.

All 1,872 intended local increments +7,488 low-format local runs (MPFR mantissas 11,24,53,113 bits), 416 intended global trajectories +1,664 low-format global runs passed all stage/output guards. All exact-once-rounded RHS comparisons resolved. For rational shallow-water and Painlevé fields the oracle evaluates exact rational RHS values; the log-CH oracle combines integer multiples of logarithms into a logarithm of a positive rational plus a rational term, so exact $\log 1=0$ cancellations are resolved exactly. Otherwise two Arb endpoints must round identically. This oracle is not a practical equal-cost algorithm and changes no other stage operations. The native implementation uses the literal source formulas. All initial states and step lengths are binary-exact here, so input leakage is zero. Intended and rounded high-precision increments/endpoints are independently enclosed by exact-tableau interval maps (largest discrepancies about 4.67×10⁻⁹⁵ local and 2.16×10⁻⁷⁴ global); minimum observed truncation/error-bound separation 1.52×10³² and 2.28×10⁴⁹. All 24,486 exact signed lower-order components contain zero. No unresolved coefficient/arithmetic-increment channels occurred.

Use the same no-fit log-error-ratio magnitude skill and rank concordance as the earlier panel, equal weights for formulations and distinct constructor-family pairs with matching state, step and precision. Magnitude skill 1 means exact ratio prediction, 0 equal-error baseline; negative is worse. It is not a population R². Static conventional and relative ("unscaled") norms, and signed formal-series predictors, are defined as in the referenced packet.

| Order | Conventional ℓ2 | Unscaled ℓ2 | Unscaled maximum | Signed principal | Signed two-grade |
|---:|---:|---:|---:|---:|---:|
|4|.220|.174|.000|.966|.999561|
|5|.841|.868|.855|.982|.999555|
|6|.816|.771|.792|.998251|.998132|
|7|.394|.276|.208|.413|.999536|
|8|.682|.576|.553|.999|.999660|
|9|.347|.359|.256|.734|.900|
|10|.729|.365|.390|.992|.999618|
|12|−.367|−2.493|−2.914|.600|.996691|

Principal-only is particularly weak at order 7, underlining the importance of signed higher-grade terms. Two-grade local rank concordance .9722–1, but its magnitude improvement is not universal (order 6 slightly decreases versus principal-only; order 9 has only one constructor pair and finite-step remainder matters). Unscaled ℓ2 wins this p5 comparison, conventional ℓ2 wins p6/7/8/10/12; no universal static-normalization superiority.

Precision-specific leading leakage grade/magnitude same-grade skill .909–.996 for orders 5–12, coverage .714–1. Signed leakage through grade 3 gets .999959–.9999998 across all orders. Native increment K0 arithmetic skills by order are .004,.319,.835,.910,.780,.900,.260,.031; contextual K improves some but not all. Oracle/native increment values differ on nearly every shallow-water, transport and log-CH case and .271–.344 of Painlevé cases; arithmetic rank concordance .694–.897 for multi-pair orders, .993 for the order-nine single pair. This matters for execution-specific error, while coefficient quantization and intended truncation are separate channels.

At 53 bits the fractions with arithmetic increment error exceeding truncation are 0,.092,.276,.717,.849,1,.988,1 across the eight orders. At 113 bits the fractions are zero up to order 9, .028 at order 10 and .102 at order 12. These are conditional on the frozen short smooth workloads and precision model, not all solves.

## What changing coordinates does even to the same physical problem

Let the physical state be $(\mathbf H,\mathbf m)$, where each water height is positive. The primitive chart $(\mathbf H,\mathbf u)$ maps to it by
\[
 \psi(\mathbf H,\mathbf u)\coloneqq
       (\mathbf H,\mathbf H\odot\mathbf u).
 \tag{1}
\]
The primitive ODE is obtained by the chain rule from the **same** conservative semidiscrete vector field; no different spatial operator, mesh, viscosity or field approximation. Symbolic identity $D\psi\cdot f_{\mathrm{primitive}}=f_{\mathrm{conservative}}\circ\psi$ is checked exactly. Both independently certified exact flows overlap in the same physical coordinates.

For local comparisons map the mathematical increment $\mathbf y+\boldsymbol\Delta$ back to the physical coordinates by exact rational products of stored binary data (do not add new postprocessing roundoff), then subtract the same physical starting state. Stored-state comparisons apply the same exact map to the actual rounded stored state. At the end of a global solve map its actual stored endpoint exactly. Thus physical errors are measured in the identical component RMS of height and momentum, not an arbitrary difference of norm conventions.

There is a simple explanation for the signed prediction. Suppose the primitive-chart local error has terms $h^{p+1}\mathbf e+h^{p+2}\mathbf e_2+O(h^{p+3})$. Since the exact endpoint is $\mathbf y+h f(\mathbf y)+O(h^2)$ and $2p+2\ge p+3$, applying (1) gives the first two physical error coefficients
\[
 \begin{split}
 \mathbf E_{p+1}&=D\psi(\mathbf y)\mathbf e,\\
 \mathbf E_{p+2}&=D\psi(\mathbf y)\mathbf e_2
       +D^2\psi(\mathbf y)[f(\mathbf y),\mathbf e].
 \end{split}
 \tag{2}
\]
The script instead evaluates the entire mapped formal Taylor series directly with intervals, a check not depending on this truncation argument. All 17,808 mapped lower-order components contain zero. The peer audit of (1)–(2) and the invariant proof below passed.

All 468 local method/case pairs (936 chart runs, 3,744 low-format chart runs) and 104 global method/mesh pairs (208 chart trajectories, 832 low-format chart runs) complete without guards failing. These are additional comparisons, not independent ODEs. Physical local truncation ratios primitive/conservative:

| p | Minimum | Median | Maximum | Method-ranking concordance between charts | Two-grade chart-ratio skill |
|---:|---:|---:|---:|---:|---:|
|4|.669|.940|1.54|1.000|.9999995|
|5|.571|1.006|4.65|.952|.9999981|
|6|.654|1.968|15.62|.810|.9999937|
|7|.517|1.519|45.76|.778|.9999803|
|8|.377|1.691|11.76|.817|.9999971|
|9|1.295|1.478|4.94|.444|.9999752|
|10|.607|1.646|287.12|.737|.9999978|
|12|.645|7.093|50.86|.815|.9999884|

At the global endpoint the median ratios are .930,.929,2.315,1.077,1.171,1.463,1.434,1.922. The single order-nine constructor pair reverses its ranking under both global meshes. No chart always gives smaller truncation for all methods/cases. Arithmetic increment ratios at 53 bits likewise change (local per-order medians 1.074–1.393, individual values both below and above one). Signed two-grade predictions reproduce physical chart-ratio changes very closely, including cases where static principal norms cannot change at all. Here the chart-ratio skill directly compares $\log_2$ of the observed primitive/conservative ratio and its predicted ratio on every matched method/case, equally weighted; it is not the constructor-pair statistic of the primary table.

The conservative chart preserves its linear total momentum exactly under every RK tableau in exact arithmetic. In the primitive chart the same quantity is quadratic:
\[
 I(\mathbf H,\mathbf u)=\sum_i H_i u_i
       =\tfrac12\mathbf y^{\mathsf T}S\mathbf y .
\]
For any RK method, with stage derivatives $\mathbf f_i$, the invariance condition $DI(\mathbf Y_i)\mathbf f_i=0$ gives the exact drift
\[
 I(\mathbf y_{n+1})-I(\mathbf y_n)
       =\frac{h^2}{2}\sum_{i,j}
       (b_i b_j-b_i a_{ij}-b_j a_{ji})
        \mathbf f_i^{\mathsf T}S\mathbf f_j .
 \tag{3}
\]
Indeed substitute $\mathbf y_n=\mathbf Y_i-h\sum_j a_{ij}\mathbf f_j$ into the linear term of the quadratic expansion, then symmetrize. This is standard quadratic-invariant/symplecticity defect, not a new stability notion. All 468 local and 104 global exact primitive RK momentum drifts are rigorously nonzero in this panel (the sums of Arb-enclosed mapped momenta exclude their initial values); conservative intended sums contain zero as expected. Both charts preserve linear total height in exact arithmetic. At finite precision both can incur momentum drift from operation rounding; whole-state physical error and invariant error are not interchangeable. For the tested order-four 53-bit local cases the median stored momentum errors are approximately $4.34\cdot10^{-18}$ vs $1.60\cdot10^{-13}$ in conservative and primitive charts.

## An elementary exact finite-step chart counterexample

Take the physical translation $x'=1,\ z'=0$ on $\mathbb R^2$, initially $(0,0)$. For any polynomial $g$, the smooth global shear $(x,z)\mapsto(x,w=z+g(x))$ has inverse $z=w-g(x)$. In this chart the ODE is $x'=1,\ w'=g'(x)$. A consistent RK method at step $h=1$ advances $x$ exactly to one, and its mapped physical $z$ error is just
\[
 \sum_i b_i g'(c_i)-\int_0^1g'(x)\,dx .
 \tag{4}
\]
Classical RK4 and the three-eighths method have the same order-four stability polynomial, but their quadrature errors on $X^4,X^6$ are $(1/120,23/672)$ and $(1/270,53/3402)$ respectively. Thus:
- For $g'(X)=X^6-(115/28)X^4$, the classical method is exact and three-eighths has error $5/13608$.
- For $g'(X)=X^6-(265/63)X^4$, three-eighths is exact and the classical method has error $-5/6048$.

The rational calculation is replayed by verify_chart_example.py. This is one fixed trivial physical flow with two legitimate coordinate representations, reversing the physical finite-step accuracy ordering of two methods with identical linear stability. It is a counterexample to a universal coordinate-independent ranking, not to using a specified physically meaningful chart. In general RK B-series are affine-equivariant, not equivariant under arbitrary nonlinear coordinate changes. The shallow-water experiment confirms this matters with ordinary physical charts, not only a deliberately engineered shear.

## Reproduction

Run ./reproduce.sh [research-directory] (defaults to the parent). Its pinned source inputs are the prior analytic certificate/model/run and exact method inventory plus support-census tools/ledgers. The script regenerates all reference, primary and chart observations, structural audit and exact shear arithmetic, then verifies canonical raw/summary hashes and deterministic receipts. The two independent full read-only runs and reference checks passed. No need to put duplicate method tables, caches or all generated observation gzip files in Git: source, expected summary and audit receipts suffice to regenerate all of them.
