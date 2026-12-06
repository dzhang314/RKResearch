# The current accuracy scorecard, after the fixed-work validation

The existing [synthesis](../erk-accuracy-scorecard-synthesis)
and [native-arithmetic update](../erk-accuracy-native-anchored-output/scorecard-update.md)
remain the recommended definitions. The last two packets give
a useful additional distinction between intrinsic errors and
actual work-limited solution accuracy.

1. Keep the signed principal rooted-tree residual vector and
   its maximum absolute relative (unscaled) residual as the
   simple default generic truncation magnitude. Conventional
   and relative Euclidean norms remain optional summaries of
   the same profile. At equal RHS budget the existing relative
   score times \(h^p\) has no-fit paired log-error skill .798
   versus .761 for the conventional Euclidean norm and .243
   for \(h^p\) alone; excluding internal witnesses gives .723,
   .557 and .007. This is evidence for the simple default,
   not a universal ranking: p9 is a negative transfer and
   conventional wins the p10 magnitude comparison. No
   canonical test ODE singles out one normalization over all
   other ODEs.
2. Keep the linear order and first nonzero linear Taylor
   discrepancy, determined by the stability polynomial.
   On the independent affine endpoint replay at fixed work,
   the same-linear-order leading score has skill .984 and
   concordance .982. Same-\(R\), same-step methods tie
   exactly on affine systems but can differ greatly on
   nonlinear systems.
3. Keep the precision-specific **first affected grade and
   signed leading residuals** of the mathematical stored
   tableau. At equal grade the leading storage score times
   \(h^{k-1}\) has external-family endpoint skill .903/.881
   at 24/53 bits. The first-grade residual has the exact
   limiting interpretation of a time rescaling, and the
   runtime step's conversion shares its leading flow-tangent
   direction. Their signed effects can cancel. Do not turn
   step conversion into an extra tableau score; its value
   also depends on the step/work schedule. The full higher
   residual profile is still needed after leading cancellation.
4. Keep the direct-Butcher small-step arithmetic-energy
   diagnostic only with its stated implementation and
   arithmetic model. This is not a universal endpoint score:
   fixed-work actual arithmetic log skill is negative,
   whereas anchored-output formation demonstrably improves
   actual native increment RMS without changing median
   stored trajectory endpoint error. For concrete work or
   solver choices, test actual arithmetic and total error
   separately rather than multiplying intrinsically
   unrelated quantities.

Along with order, stage count and the four agreed
absolute-stability-region measures this is still a suitably
small reporting ensemble. There is no justified universal
weighted total. In the new short-horizon fixed-work panel,
all measured intended-map truncations improve at higher work, but
increasing the cap from 64 to 1024 RHS evaluations worsens
actual total error in 53.58% of 53-bit and 85.74% of
24-bit MPFR weighted comparisons. The p11
minimum-stage and p12 upper-bound constructions likewise
separate exact mathematical existence from useful actual
numerical accuracy.

The signed time-shift analysis explains a precise redundancy
of two sources in endpoint geometry; it does not establish a
universal number of PCA/ICA factors. The previously reported
PCA fractions are compression of one sampled error matrix,
whereas the no-fit pair-log skills above measure prediction
against equal-error baselines. Neither is a fraction of
actual worldwide numerical-work variance.

**Remaining priorities:** independent high-order pedigrees
with matched polynomial/closely competing residuals; longer
and genuinely adaptive fixed-cost/accuracy trajectories;
stiff, nonnormal, refined, nonautonomous and event-dependent
regimes with independent references; actual application
observables and wall-time/memory tradeoffs. The current
structural inventory and finite panels are curated mechanisms,
not a probability sample of numerical work. More nearby
states, grids or implementation variants should not be
counted as new mechanisms. No new default score or scheme
has been adopted.
