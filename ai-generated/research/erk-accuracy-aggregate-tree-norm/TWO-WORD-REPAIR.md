# Sparse repair with two-word coefficient storage

An exact repaired coefficient $z=b+d$ may not be representable in the original binary format. The first stored word and its low residual are

$$H\coloneqq\operatorname{RN}_q(z),\qquad J\coloneqq\operatorname{RN}_q(z-H).$$

Keep $H\mathbf K_i$ and $J\mathbf K_i$ as separate products in the output. If $u=2^{-q}$ is unit roundoff and the relative rounding-error bounds apply without exponent-range exceptions, then

$$|z-(H+J)|\le u\min(|d|,u|z|).$$

In fact the original $b$ is representable, so nearest rounding gives $|z-H|\le |d|$, as well as $|z-H|\le u|z|$. Apply the relative rounding-error bound to $z-H$. The result is coordinatewise and works for every sparse output repair, with one extra word for each changed coefficient whose low word is nonzero. For the two-moment repair this costs at most two extra products and additions per output component; extra RHS evaluations are unnecessary. Recombining the two words at the original precision before multiplying loses the benefit. This bound controls representation, not arithmetic errors in the dot product. The abstract inequality under the three stated nearest/relative bounds is Lean-certified by `two_word_bound` on 4.34.1, 4.36.0 and 4.37.1.

The bound was independently checked using two rounding implementations (exact rational nearest-even and mpmath), on 312 cases: 64 distinct rational RK2 parameters, Kutta3, classical RK4, 3/8-rule, and Euler extrapolation orders 2–12, at q=11,24,53,113. Maximal absolute error on the two moment conditions improves on one-word recasting in 288 cases, ties in 24, and never worsens in this sample. The count differs from an earlier independently generated 312-case panel (292/20/0) because the RK2 parameter grids differ.

## Matched order-twelve trajectories

Use the same 225 control trajectories as the [two-moment](TWO-MOMENT-REPAIR.md) and [affine output](AFFINE-OUTPUT.md) studies. For each stored tableau compare the one-word recast and two-word split, each with either the same serial output dot or a dot that computes the exact product sum of the represented binary inputs and rounds once. The latter is an oracle for accurate accumulation, not a speed or same-precision compensated-algorithm claim. All stage computations and ordinary step updates remain unchanged. For storage-only measurements execute the encoded coefficients at 1024 bits.

The two-word encoding reduces the maximum of the first two normalized residuals in all 15 method/precision combinations, often by more than a factor of $2^q$. One midpoint case has exact zero defects. All 15 pairs use two extra words. The two-word storage-only endpoint error improves in 188 of 225 cases; it worsens in 37 (signed cancellations and higher-grade errors still matter).

| Total-error comparison (first method relative to second) | Wins | Losses | Ties |
|---|---:|---:|---:|
| Two words vs one word, same serial dot | 25 | 19 | 181 |
| Two words vs one word, same exact-product-sum dot | 34 | 13 | 178 |
| Two words, exact-product-sum dot vs serial dot | 68 | 40 | 117 |
| Two words, exact-product-sum dot vs affine output | 36 | 27 | 162 |
| Two words, exact-product-sum dot vs first-stage anchoring | 37 | 23 | 165 |

The matched accumulation arms isolate representation from the dot computation. Two extra words improve preservation of the correction very substantially, but the endpoint advantage is small in the presence of truncation and other arithmetic errors. This is no basis for a general default change or for a new scalar score. The comparison against affine output changes both representation and accumulation. The exact-product-sum oracle has no claim to production cost; its mathematical extra coefficient count is two, not a timing measurement.

Reproduce with `python two_word_repair_probe.py` and examine `two-word-repair-p12.json.gz`.
