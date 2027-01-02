# Do absolute path gaps predict observed rounding errors?

The [tall-path theorem](../canonical-rk-realization/TALL-CANCELLATION.md) controls cancellation in arbitrary tree weights. That is an algebraic worst-case statement, not an empirical claim about roundoff in ODE solves. We test the latter independently using 20 pre-existing verified tableaux (10 of order 5, 7 of order 10, 3 of order 12) from 12 broad constructor families and 24 application formulations spanning 14 domains. This is a broader holdout than the earlier order-12 storage panel, not 24 new independent equation types: two spatial models each have two grid sizes. The 20 domain-holdout and four nonpolynomial-holdout models, their first states and their step sizes are reused verbatim. No parameters or methods are selected by performance. There are 1,920 same-method endpoint comparisons at 11, 24, 53 and 113 MPFR significand bits.

## Measures and experimental decomposition

Compute the absolute path coefficients \(u_j=|\mathbf b|^T|A|^j\mathbf1\) from the intended high-precision tableau. Compare the maximum paid amplification \(\max_{0\le j<p}(j+1)!u_j\), the full absolute path sum \(\sum_{j=0}^{s-1}u_j\), the largest absolute row sum \(K\), the output norm \(B=\|\mathbf b\|_1\), and the previous format-specific arithmetic energy proxy \(K_0\). For coefficient storage, also compare the exact rounded first-order residual \(r_1=|\sum_i\hat b_i-1|\) and a short low-grade residual proxy
\[
             r_1+ h r_2+h^2 r_3 ,
\]
where \(r_j\) is the maximum factorial-relative rooted-tree residual at grade \(j\). The latter uses the actual step size and a deliberately truncated three-grade profile; it is not a new intrinsic scalar.

Each run takes eight steps at the pre-existing model step size. The 320-bit intended tableau is compared with its independently frozen coefficient rounding, both run at 320 bits. The native low-precision solve uses the same stored coefficients; initial-state rounding is separately isolated. The 448-bit replay of each intended trajectory agrees with the 320-bit result to absolute error below \(10^{-80}\). This is a numerical precision check, not interval certification of exact algebraic endpoints. The target is **rounding relative to the same method**, not total error relative to the exact ODE flow and not matched RHS work. All 1,920 trajectories are finite.

## Results

The following are cross-family pairwise rank concordances, averaged over domains (ties in a score count as one half; equal observed errors are omitted). Orders are compared separately at identical ODE, step size and precision.

| Order | Storage: B | Storage: first residual | Storage: three-grade proxy | Storage: paid path max | Arithmetic: B | Arithmetic: paid path max | Arithmetic: K0 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | .531 | .878 | .911 | .581 | .505 | .514 | .510 |
| 10 | .630 | .842 | .785 | .556 | .476 | .507 | .467 |
| 12 | .856 | .544 | .906 | .557 | .519 | .561 | .561 |


For the pooled (not domain-balanced) log-error-ratio no-fit skill, the three-grade proxy achieves .860, .862 and .962 for storage-only error at orders 5, 10 and 12 respectively. The first residual alone achieves .783, .936 and −.178 on its restricted positive-score subset; it has exact zeros and the latter numbers are not directly comparable on identical pairs. The maximum paid path measure yields negative skill at all three orders for storage and arithmetic, severely so at orders 10 and 12. The previous K0 arithmetic proxy gives pooled rank concordance .516, .486, .549 and no-fit skill −.125, −.181, −.081. No candidate is a reliable ranking of observed arithmetic error on this panel.

Arithmetic error exceeds coefficient-storage error in 1,838 of 1,920 comparisons. Median arithmetic/storage error ratio, grouped by order and precision, ranges from 6.37 to 34.39. Hence even the good low-grade storage predictions do not transfer automatically to overall computed rounding error. In this finite-horizon setting arithmetic includes rounding the updated state, which can dominate differences among otherwise well-conditioned tableaux.

The robust conclusion is to retain absolute path cancellation as a structural/worst-case quantity, not as a point predictor of actual roundoff. For storage specifically the exact low-grade residuals are the most promising quantitative diagnostic on these data; the arithmetic ranking remains unresolved. The three order-12 methods provide only three pairwise comparisons per problem, not strong evidence of a general high-order ranking. Future tests should separate accumulation-error scaling, stage arithmetic, and output cancellation on independent higher-order families rather than tuning the path score to this panel.

Reproduce with `python broad_path_storage.py` (requires gmpy2 and the already archived model/tableau files). The gzip contains every comparison, the underlying cancellation profiles and existing score metadata.
