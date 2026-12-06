# Numerical accuracy and stability of the exact minimum-stage ERK11 method

This is an independent numerical-property study of the literal 17-stage exact real order-eleven tableau from [erk11-seventeen-double-real](../erk11-seventeen-double-real/README.md), whose order proof supports the sharp real stage minimum. We use its exact coefficient prescription and certified algebraic root, not a re-fit of the decimal table. Nothing in this study replaces its existing exact existence proof or lower bound.

## Rigorous coefficient representation and the one unresolved tiny entry

The source's interval contraction already establishes the unique real root of its eight rational equations. We evaluate the same rational circuit with outward Arb arithmetic, using two successive Krawczyk enclosures with exact rational inverse midpoint Jacobians. The root-box radius is reduced to at most \(2.018\cdot10^{-227}\); the physical coefficient radius is at most \(1.131\cdot10^{-206}\).

Four initially unresolved zeros follow directly from the rational circuit. On the sixth (zero-based) mixed head row the numerator for column 1 is the sum of
\[
-\tfrac34w(w^2-6w+4),\qquad
m\,[-\tfrac34w^2(w-2)],\quad
m=-\frac{w^2-6w+4}{w(w-2)},
\]
which cancels identically. The associated front polynomial in column 1 is identically zero, as verified from the source head data. Every later adopted row is built from donor coefficients and the null row with no components on the inactive coordinates 1–5. Finally the terminal payout and nonzero output weights use precisely the same active support. Therefore physical entries \((6,1),(14,1),(15,1),(16,1)\) are exactly zero.

One further entry \((11,10)\) remains enclosed around zero, with magnitude at most \(4.492\cdot10^{-217}\). We do **not** infer that this real algebraic coefficient is exactly zero. It is the final possible product in its physical stage-row accumulation. Every other coefficient has a unique certified rounding at the precisions used. For this single entry, we retain the entire interval of possible correctly rounded coefficients, and use zero only as a numerical surrogate.

Despite that unresolved coefficient identity, all measured floating-point outputs are certified. At each tested accumulation, before the last product, let \(s\) be the already rounded row sum in the relevant state coordinate. The magnitude of the final rounded product, for every coefficient in its certified rounding interval, has an exact upper bound \(M\) by monotone rounding at the interval endpoint. If \(s\ne0\) and \(2M\) is less than its smaller adjacent floating-point gap, the next addition rounds back to \(s\). If the product is exactly zero, it has no effect. The same check could be done at the state addition if necessary. In every observed nonzero case, the first simpler row-sum check sufficed.

The 1,170 high/format-specific direct-Butcher steps for the 17-stage method contain 15,193 such nonzero margin checks and 17 exactly zero product bounds, with no unresolved state addition. The smallest ratio of permitted half-gap to possible perturbation exceeds \(2^{396.86}\). By induction the entire stage values, right-hand sides, output increments, stored outputs and stage-validity flags are identical for every actual rounded coefficient in the interval, not just for our surrogate. An independent implementation check compares every surrogate execution with the unchanged direct-Butcher reference implementation. Signed low-grade coefficient-error predictions use the full rounded-coefficient intervals. Static path sums printed at the surrogate are explicitly numerical representatives; the exact first nonzero storage leakage grade is unaffected, since it is grade one and involves only \(\mathbf b\).

The exact ordinary-order theorem remains the source theorem. As an independent interval check, all 3,047 lower raw relative order residual intervals contain zero (maximum radius \(2.753\cdot10^{-128}\)); all 4,766 grade-twelve residual intervals exclude zero.

## Four certified stability measures and intrinsic principal coefficients

| Measure | 17-stage method |
|---|---:|
| Maximum tableau entry magnitude | 92.3875678631 |
| Conventional principal L1 | 0.0004208824656 |
| Conventional principal L2 | 0.00004348333804 |
| Conventional principal max | 0.00001613017348 |
| Relative principal max | 16.7237638604 |
| First relative scalar chain residual | −12.9783412784 |
| Negative-real reach | 4.032498719061034 |
| Imaginary-axis reach | 1.4545146059300706 |
| Left half-disk radius | 1.4545146059300706 |
| Tangent-disk radius | 2.016249359530517 |

The four geometry measures have independent interval polynomial sign certificates. The negative-real endpoint \(L\) is the isolated first solution of \(R(-L)=-1\); all Bernstein coefficients of the derivative \(dR(-x)/dx\) are negative on the entire interval from zero to the upper bracket, so no earlier crossing occurs. The first potentially nonzero imaginary squared-modulus coefficient is at degree twelve, and is negative, approximately \(-5.4189135395\cdot10^{-8}\). Factor \(v^6\), \(v=y^2\), from \(|R(iy)|^2-1\). The remaining polynomial has positive derivative through its isolated first positive root; Bernstein coefficients certify this strictly. The square root of the root \(v\) is the imaginary reach \(H\).

The left semicircle of radius \(H\) has squared-modulus defect polynomial in \(x=\cos\theta\in[-1,0]\). At \(x=0\) it vanishes by definition of \(H\). After division by \(x\), every Bernstein coefficient of the quotient is strictly positive on \([-1,0]\). Therefore the semicircle is stable; its imaginary diameter is stable by the imaginary polynomial result. The maximum modulus principle gives the half disk, and no larger half disk can be stable. This proves the half-disk radius is exactly \(H\).

Similarly at \(r=L/2\) the tangent-circle boundary is \(z=r(e^{i\theta}-1)\); its squared-modulus defect polynomial vanishes at \(x=\pm1\). The quotient by \(1-x^2\) is strictly negative throughout \([-1,1]\), again certified by every Bernstein coefficient. The maximum modulus principle gives the tangent disk; a larger one contains an unstable negative-real point. Hence tangent radius is exactly \(L/2\). All four sign proofs use a single entire Bernstein segment, not a sampled grid.

## Matched numerical comparison

Compare the literal 17-stage tableau with the earlier exact internal 20-stage offmesh formula, 23-stage weighted reverse formula and 25-stage signed reverse formula. The latter three are the original uncorrected rational tableaux verified in the [equal-stability-polynomial high-order packet](../erk-accuracy-equal-stability-polynomial-high-orders); their pinned coefficient file is reused, not duplicated. The 23- and 25-stage formulas share a construction pedigree. These are four internal construction outputs, not four independent external publications.

Use the five previously frozen geometric-continuum model mechanisms, six initial states per mechanism and three dyadic steps, with their existing independent reference endpoints. This gives 360 new records and 4,680 intended/format-specific MPFR steps; no new ODE-mechanism count. The maximum rigorous absolute discrepancy between the exact algebraic 17-stage step and the binary320 intended result is below \(3.644\cdot10^{-96}\). The 17-, 20- and 25-stage methods pass all 90 validity checks at binary significand bits 11,24,53. The 23-stage weighted formula passes only 39/90 at q=11, although all at 24,53. 

Intrinsic conventional L2 and largest entry magnitude sharply distinguish these internal constructions:

| Tableau | Conventional L2 | Max entry magnitude |
|---|---:|---:|
| 17-stage exact real | \(4.3483\cdot10^{-5}\) | 92.39 |
| 20-stage offmesh | \(1.9810\cdot10^{-4}\) | 108 |
| 25-stage signed reverse | \(2.8442\cdot10^{-5}\) | 81 |
| 23-stage weighted reverse | 208.8934 | 121472.27 |

The median of per-mechanism median matched ratios at q=53 (17-stage method as numerator):

| Denominator | Exact intended truncation | Coefficient storage | Arithmetic | Total increment |
|---|---:|---:|---:|---:|
| Offmesh20 | .01912 | 1.003 | 1.807 | 1.539 |
| Signed25 | .29570 | .3672 | .6448 | .6543 |
| Weighted23 | \(1.281\cdot10^{-7}\) | .001768 | .002588 | .002669 |

The current sharp minimum-stage order-eleven method is therefore **comparatively well behaved among these particular existing internal alternatives**, unlike the extremely cancellation-prone order-twelve upper20 witness. It has smaller median intended truncation than all three controls and better actual q53 increment accuracy than the signed25 and weighted23 controls. Its q53 accuracy is somewhat worse than offmesh20 despite much lower exact truncation. These are local matched-step comparisons, not equal-cost adaptive-solver or externally published-method superiority claims.

Across the 270 min17-versus-prior paired truncation rows, conventional L1 magnitude skill .80146 and rank .94444; relative L1 .82803/.94444; signed principal .88689/.96389; signed two-grade .93704/1. Across all cross-pedigree pairs (450 rows), conventional L1 .76130/.92963, relative L1 .78788/.92963, signed principal .90430/.94815, two-grade .93356/1. Magnitude skill uses the equal-error baseline for log ratios and is not fitted regression \(R^2\) or PCA variance. Signed low-grade coefficient leakage remains highly predictive on valid pairs (skill .99997); conditioning/ranking statistics are conditional on the direct-Butcher implementation. As noted above, the min17 operation outputs themselves are rigorously invariant to the single unresolved tiny coefficient.

The results emphasize that minimum stage count is not intrinsically good or bad for accuracy. The numerical performance depends on the actual tableau; both the sharp real order-eleven method and the much worse order-twelve near-minimal construction deserve separate stability, truncation and finite-precision profiles.
