# Removable analytic singularities and RK roundoff: a classical membrane ODE

This frozen numerical workload uses Hodgkin and Huxley's classical unforced four-state membrane ODE in the original 1952 voltage convention. The membrane voltage and three gate fractions evolve under voltage-dependent transition rates; no stimulation design, parameter fitting, or biological optimization is performed. The catalogue cites the original rate and current-balance formulas and Table 3 coefficients. The numerical issue is the removable analytic expression at two rate arguments equal to zero, which is distinct from the previously tested two-state phenomenological excitability systems.

Five deliberately selected nested states include both removable points, a state one 11-bit voltage ulp from each, and a control away from them. These are stress regimes, not independent application counts or sampled physiological data. The original mathematical mechanism contributes exactly one new accepted analytic support signature under the existing signed coordinate/time rescaling and permutation replay (263→264); no prior signature collision. The affine-exponential representation is interpreted by its analytic removable extension at the exceptional real points.

## A validated primitive at the removable point

The common scalar factor is
\[
 g(x)\coloneqq
 \begin{cases}
 x/(e^x-1),&x\ne0,\\
 1,&x=0.
 \end{cases}
 \tag{1}
\]
It is a smooth real analytic function everywhere, not a singular ODE. A stable identity is
\[
 g(x)=\left(\int_0^1e^{sx}\,ds\right)^{-1}.
 \tag{2}
\]
The denominator is positive for every real \(x\). For a formal nilpotent perturbation \(z\) of an interval-enclosed real constant \(x_0\), the coefficient of \(z^j\) in the denominator of (2) is
\[
 H_j(x_0)=
 \sum_{m=0}^{\infty}\frac{x_0^m}{j!m!(m+j+1)}.
 \tag{3}
\]
This follows by integrating the exponential series termwise; for any finite interval the series is absolutely convergent. The same coefficients are the derivative jets \(H^{(j)}(x_0)/j!\). If \(R\) bounds \(|x_0|\) and \(M+2>R\), a shared upper bound on the omitted tail of (3) past \(M\), valid for every \(j\ge0\), is
\[
 \frac{R^{M+1}}
 {(M+1)!(M+2)\bigl(1-R/(M+2)\bigr)}.
 \tag{4}
\]
Indeed dominate every term by \(R^m/(m+1)!\) and bound its consecutive ratio by \(R/(M+2)\). The bound is exact rational. Evaluate the finite sums in outward Arb interval arithmetic, add symmetric interval errors (4), compose with the nilpotent part, then invert after strictly certifying constant-coefficient positivity. This encloses the requested analytic derivative coefficients even when the constant interval crosses zero. Far from zero the ordinary interval quotient is also valid, and used as an optimization.

The validated primitive received independent mathematical peer audit. Calibration at zero checked 49 exact rational inverse-series coefficients (using convolution of \(1/(j+1)!\)), 39 derivative coefficients across an interval straddling zero against independently evaluated point jets, and seven point values. All passed.

## Why actual arithmetic can be radically different

Use binary MPFR mantissa precision \(q\) and unit roundoff \(u=2^{-q}\), with no exponent underflow in these experiments. For a nonzero exactly represented argument \(x\), the stable evaluation of (1) by a correctly rounded \(\operatorname{expm1}(x)\), followed by division, satisfies
\[
 \frac{|\widehat g-g|}{|g|}
       \le \frac{2u}{1-u}.
 \tag{5}
\]
Indeed the computed denominator and division each have relative errors \(\delta_1,\delta_2\) of magnitude at most \(u\), so \(\widehat g/g=(1+\delta_2)/(1+\delta_1)\). At zero use the exact value one.

In contrast, evaluating \(\exp(x)\) first and then subtracting one gives an absolute rounding error of order \(u\) in the denominator even when its true magnitude is of order \(|x|\). The relative cancellation factor grows like \(u/|x|\). This is an execution issue in the RHS and cannot be deduced from the RK tableau.

One can see the problem exactly for positive dyadic \(x=u\) at \(q\ge3\). Since \(u<e^u-1<3u\), binary round-to-nearest sends \(e^u\) to \(1+2u\), and the literal quotient is exactly \(1/2\), although \(g(u)\to1\). Its relative error therefore tends to \(1/2\) even as the precision grows. At either sign of \(x=u/2\) the computed denominator is zero: above one the half spacing is \(u\); below one it is \(u/2\), and \(1-e^{-u/2}<u/2\). The exact analytic value at either nonzero argument is finite.

The script checks 80 exact dyadic primitive evaluations across 11,24,53,113 bit formats and both signs at ten exponent scales. All stable values satisfy the **rigorously enclosed** bound (5). The guarded literal expression fails on 24/80 nonzero arguments because its computed denominator is zero (six per format). At positive \(x=u\), its relative error is approximately .499878,.499999985,.5,.5 at the four respective precisions. Stable maximum relative errors are approximately \(4.89\cdot10^{-4},5.96\cdot10^{-8},1.11\cdot10^{-16},9.63\cdot10^{-35}\), far smaller. These scalar probes are diagnostic, not new ODEs.

## Certified ODE references and exact signed-series comparison

Reuse the previously peer-audited degree-48 dyadic Taylor residual/tube reference certificate with the validated analytic primitive (2)–(4). The certificate bounds the normalized polynomial residual by interval-enclosed derivatives and real Taylor's theorem, obtains a state-Jacobian box Lipschitz constant, propagates exact rational Gronwall error radii and checks every gate guard. All 15 local and one global reference endpoints pass, with 15 and 16 physical segments respectively. Max local radius \(4.164\cdot10^{-73}\), global radius \(3.062\cdot10^{-53}\); independent DOP853 gross RMS difference at most \(2.132\cdot10^{-14}\) in this mixed-scale system. No numerical solution is used as proof of the reference bound.

Use the same 52 already checked exact intended tableaux and exactly rounded coefficients from the prior published panels (orders 4,5,6,7,8,9,10,12). Step lengths \(H,H/2,H/4\) with \(H=1/256\); global base-state horizon \(8H\), 8 or 16 steps. Inputs exactly representable in each tested format. All intended increments/endpoints and rounded-coefficient high-precision maps are checked against independent exact interval tableau evaluations; largest discrepancies about \(2.55\cdot10^{-94}\) local, \(9.62\cdot10^{-94}\) global. Minimum truncation/error-bound separation \(6.07\cdot10^{43}\) and \(1.30\cdot10^{21}\).

All 780 intended local increments +3,120 low-format runs, and 104 intended global +416 low-format trajectories pass all guards. All exact-once-rounded RHS oracle values resolve (voltage component exact rational; gate components validated analytic intervals), and no coefficient/arithmetic-increment channel hits the error floor. All 7,420 exact signed lower-grade components enclose zero. This is one new underlying ODE, not 780 distinct mechanisms.

The same no-fit pairwise log-error-ratio skill (larger is better) supports the signed two-grade predictor but no universal static norm:

| p | Conventional ℓ2 | Unscaled ℓ2 | Unscaled max | Signed principal | Signed two-grade |
|---:|---:|---:|---:|---:|---:|
|4|.107|.168|.000|.999563|.99999996|
|5|.892|.919|.932|.999765|.99999985|
|6|.770|.699|.762|.999232|.99999956|
|7|.688|.682|.695|.959782|.99999751|
|8|.224|.238|.296|.996716|.99999958|
|9|−.987|−.941|−1.240|.972081|.99994360|
|10|.764|.522|.542|.979695|.99997983|
|12|−.176|.206|.132|.623355|.99685271|

Two-grade rankings agree exactly on the frozen cases; order 9 still only has one family pair. Signed grade-three coefficient-leakage prediction also gives .999801 or better. Native stable arithmetic remains only weakly predicted by static K0 for most orders; exact-once-rounded versus native stable outputs differ on 97.4–98.2% even with the robust primitive. These are execution- and workload-conditioned results, not population statistics.

## Matched comparison with a cancellation-prone RHS

The primary native implementation uses expm1 and the exact limit at zero. The second implementation uses exp followed by subtraction, but also the exact value one at zero; hence we do **not** sabotage it with an avoidable literal 0/0 at the removable point. At nonzero arguments a computed zero denominator is a retained failure. All other RK and RHS operations, coefficient rounding, inputs, step grids and guards are the same. For arithmetic error compare against the same 320-bit stable rounded-coefficient increment/trajectory. Native stable error magnitudes are checked to match the primary comparison exactly. No additional guard failures occur along these particular ODE trajectories: quantized voltage states have sufficient spacing that the guarded literal denominator is nonzero whenever the argument is nonzero.

All 3,120 local and 416 global paired low-format computations complete. The table shows median **literal/stable arithmetic increment** ratios. Gate-only RMS separates the three dimensionless gate components; raw component RMS includes voltage and can mask errors in these smaller states. The two precisions shown provide clear contrasts, with all four recorded in the receipt.

| Initial regime | Whole increment q11 | Gate RMS q11 | Whole increment q53 | Gate RMS q53 |
|---|---:|---:|---:|---:|
|exact m-rate removable point|1.17|38.4|1.02|42.8|
|one q11 ulp from m-rate point|29.6|398.2|19.0|357.3|
|one q11 ulp from n-rate point|1.92|37.0|2.49|85.5|
|exact n-rate removable point|1.13|32.1|1.57|67.9|
|away control|1.00|1.00|1.00|1.005|

For the one-ulp m-rate state, the gate ratio medians at 24 and 113 bits are also 313.6 and 356.9; corresponding whole increment ratios 19.6 and 16.9. This is not a low-precision-only phenomenon. Every local increment differs between implementations on the two one-ulp states at all four precisions. Method-pair arithmetic-error rank concordance between the two implementations is .617–.933 across the orders, with equal distinct-constructor-pair weighting. Stored-state total error ratios can remain nearly one because final addition or truncation dominates. Thus neither a raw whole-state norm nor a total endpoint error by itself reliably reveals the specific execution error.

Global endpoint median arithmetic ratios are one at all four precisions (many stored trajectories agree), but individual cases can differ enormously. An independent focused replay identifies Fehlberg8, 113 bits, finer mesh, as the largest ratio:
- Stable arithmetic endpoint RMS \(3.6271\cdot10^{-33}\).
- Guarded literal RMS \(5.7311\cdot10^{-22}\), about \(1.58\cdot10^{11}\) times larger.
- A nonzero exprel argument in that literal trajectory is about \(8.06\cdot10^{-17}\); evaluating the two formulas at exactly the same argument differs relatively by \(5.10\cdot10^{-19}\), many orders above unit roundoff. The actual total solution error need not differ by the same ratio because it includes truncation.

The global outlier diagnostic uses no different biological model parameters or changes to the integration method. It records the exact dyadic primitive argument and same-argument arithmetic values.

This example illuminates a distinction essential for an RK scorecard: coefficient sensitivity, signed mathematical truncation and stability-region geometry are tableau properties or context-conditioned mathematical quantities; realized floating arithmetic also depends on how the same smooth RHS is evaluated. A removable singularity in a formula can dominate components of execution error even at very high precision. A tableau-only descriptor cannot promise to rank such executions independently of the evaluation convention.

## Reproduction

Run ./reproduce.sh [research-directory] (default parent). It verifies pinned source and method data, regenerates the validated primitive/reference and all primary/paired outputs, exact structural audit and focused outlier, then verifies canonical raw and summarized hashes. All scientific formulas, expected receipts and executable code are included; raw regenerated observations need not be duplicated in Git. The final numerical replay is deterministic. One new mechanism, five nested stress states, no biological optimization.
