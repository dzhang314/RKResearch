# A tableau score for an unresolved, continuous slope change

**What changes at an event?** Classical order conditions assume a smooth vector field on the whole step. If its first derivative jumps *inside* the step, a fifth- or eighth-order method may instead have a second-order **local** error there. This packet isolates the leading constant for a unit change in slope, not a broad replacement for smooth-problem error measures or an estimate of event frequency. The bare example and both autonomous comparisons have exact solutions. For event-aware integration see [Shampine and Thompson, 2000](https://doi.org/10.1016/S0898-1221%2800%2900045-6).

## Definition and derivation

Write cᵢ for the row sums of A. Run one step of length h from zero on y′=(t−uh)₊, where 0≤u≤1 is the unknown event phase, and x₊=max(x,0). The exact increment is h²(1−u)²/2, and the RK increment is h²Σᵢ bᵢ(cᵢ−u)₊. Thus, with error defined as *numerical minus exact*,

    K(u) := Σᵢ bᵢ(cᵢ−u)₊ − (1−u)²/2 ,
    K∞   := max_{0≤u≤1} |K(u)|.

For every finite tableau this is the *sharp* worst error divided by h² for this normalized family. For quadrature rules on [0,1] exact on linears it is the second Peano kernel (up to the sign convention); the explicit ramp identity needs no within-step node assumption. Negative weights and out-of-step nodes are allowed. Between consecutive nodes the formula is quadratic. Evaluate at all cᵢ inside [0,1], at 0 and 1, and at 1−Σ_{cᵢ>u}bᵢ if that point lies in the current open interval. This computes the exact maximum using rationals when the tableau is rational. It is a property of the induced quadrature rule (b,c), not the internal coefficients once the row sums are fixed. There is no tuning parameter.

**Example.** Classical four-stage RK4 gives K∞=1/24 at u=1/2. The four-stage 3/8 rule gives 1/72 at u=1/3 and 2/3. Although their stability polynomials coincide, the worst unresolved ramp error is three times as large for classical RK4. This comparison is only about this error mechanism.

## Two independent state-triggered comparisons

1. **One-way linear reservoir.** p′=−1+(−p)₊, p(0)=uh. The crossing is at uh with slope −1; for d=(1−u)h the endpoint is exp(−d)−1.
2. **Elastic unilateral contact.** x′=v, v′=−1+(−x)₊, v(0)=−1+uh, x(0)=uh−(uh)²/2. The contact occurs at uh with velocity −1. The endpoint is (cos(d)−1−sin(d), −sin(d)−cos(d)). The scored component is velocity. No impact/reset of the state occurs.

To see why the same function predicts both: at stage i the reservoir pressure or contact position is h(u−cᵢ)+O(h²). The positive-part map is 1-Lipschitz, so its contribution to the derivative is h(cᵢ−u)₊+O(h²), uniformly for u∈[0,1]. The exact contribution over the step is h²(1−u)²/2+O(h³). Since the tableau is consistent, the constant −1 integrates exactly. The signed crossing error in the stated component is therefore **h² K(u)+O(h³)**, uniformly in phase for each fixed tableau. This covers boundary phases and out-of-step evaluations as well. With a known event time one can split the step and deliberately integrate the two smooth branch extensions; this removes this particular obstruction. No event detector was tested.

## Numerical checks and scope

26 independent rational-tableau entries (18 published formulas plus 8 extrapolation controls, orders 5–8); four step lengths (1/8, 1/32, 1/128, 1/512), 31 interior phases plus each analytic maximizer. A 208-bit MPFR replay verifies each signed ramp error, arbitrary phase, to within 10⁻⁴⁹ after division by h². Measured *sampled* phase maxima for the two autonomous problems divided by h² agree with the exact peak extremely closely:

|h|contact: median / largest relative discrepancy|reservoir: median / largest|Spearman rank correlations (contact, reservoir)|
|---:|---:|---:|---:|
|1/8|0.346% / 14.37%|3.26% / 9.34%|.99795, .99914|
|1/512|0.0032% / 0.225%|0.0511% / 0.156%|.99966, .99983|

Range of K∞: 0.0046717 (Verner 8) to 5.75714 (Euler extrapolation 8); the complete rational results, maximizers, all 26×3×4 cells and split controls are in the accompanying compressed JSON. The finiteness of the phase grid is not a numerical calculation of the exact rational kernel peak. Prospective testing on generic non-reducing multivariate events is still needed. These are controlled model problems, not evidence of application prevalence; the sign, direction and magnitude of the slope jump and whether it is resolved matter. This does not assess discontinuous vector fields, impacts with resets, grazing contact, solutions sliding on a switching surface, event-time error or accumulation of many crossings.

## Replay

Use the sibling [exact-tableau fixture](../erk-accuracy-measures-high-order-trajectory/). With Python, gmpy2, NumPy and SciPy run:

    OPENBLAS_NUM_THREADS=1 python -B kink.py
    gzip -dc kink-results.json.gz | cmp - kink-results.json

The input generation and exact extrema are independent of the two empirical comparisons. Fixing round-to-nearest and MPFR precision makes the replay repeatable; tiny last-bit summary changes in NumPy are not a change in the underlying score.

See [independent physical crossing holdouts](PHYSICAL-CROSSINGS.md) for the general transverse-event argument, phase RMS, and four further tested scenarios.
