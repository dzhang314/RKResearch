# Sparse minimum-L1 correction of arbitrary finite order conditions

For fixed $A$, every desired elementary weight is a linear constraint on the output vector. Let $M$ contain the corresponding Butcher weight vectors as rows, and $\mathbf r$ be the residual vector (target minus current output). Consider the exact minimum correction

$$\min\{\|\mathbf d\|_1:M\mathbf d=\mathbf r\}.$$

If feasible, this value is unchanged by any equivalent choice of order-condition rows or normalization. It has no fitted weights, thresholds, or selected norm on the residual coordinates. It describes the size of the necessary coefficient adjustment rather than the predicted ODE error. The special case of the first two conditions has the [explicit two-extreme-clock solution](TWO-MOMENT-REPAIR.md).

## Sparse attainment over ordered fields

**Theorem.** Over any ordered field, a feasible problem has a minimizer supported on linearly independent columns of $M$. In particular at most $\operatorname{rank}M$ coefficients need change.

**Proof.** Take any feasible correction. If the columns in its nonzero support are dependent, choose a nonzero vector $\mathbf v$ supported there with $M\mathbf v=0$. Choose its sign such that

$$\sum_{i:d_i\ne0}\operatorname{sgn}(d_i)v_i\le0.$$

At least one nonzero $v_i$ has the opposite sign to $d_i$ (otherwise the sum is strictly positive). Set

$$\lambda\coloneqq\min_{i:d_iv_i<0}\left|\frac{d_i}{v_i}\right|.$$

All signs remain unchanged or reach zero on the segment from $\mathbf d$ to $\mathbf d+\lambda\mathbf v$. The latter correction is feasible, has no larger absolute norm (the difference equals $\lambda\sum_i\operatorname{sgn}(d_i)v_i$), and has strictly smaller support. Repeat until the surviving columns are independent. There are finitely many such supports and each admits at most one solution of the linear constraints. Taking the least norm among those solutions gives a global minimizer. No appeal to compactness or completeness of the field is needed. The zero-residual solution has empty support.

## Short optimality certificate

For a row vector $\mathbf y$ such that $\|M^T\mathbf y\|_\infty\le1$, every feasible $\mathbf d$ satisfies

$$\mathbf y^T\mathbf r=\mathbf y^TM\mathbf d\le\|\mathbf d\|_1.$$

Thus a feasible correction and dual row with $\mathbf y^T\mathbf r=\|\mathbf d\|_1$ certify the exact optimum. This inequality and its equality consequence are Lean-certified over linear ordered commutative rings (Lean 4.34.1, 4.36.0 and 4.37.1), without using division. The sparse-attainment argument is now also Lean-certified on all three pins in the same module, `RKCert.ReviewedNative.OutputRepairDual` (theorems `shrink_support`, `reduce_support`, `minimum_attained`, and `minimum_attained_sparse`). The last theorem states independence in the equivalent kernel form: a vector supported on the surviving coordinates that is annihilated by $M$ must be zero. The Lean proof uses the relative direction $v_i/d_i$ (defined as zero at zero coordinates), so the reduction follows from one minimum of a finite set and a sum of absolute values. It requires neither a real-closed field nor an Archimedean field. All six theorem axiom audits use only the standard Lean axioms.

The rational implementation in `sparse_output_repair.py` uses a signed-column primal simplex with Bland pivots. It starts from an independent column basis, flips signs to make its coefficients nonnegative, and compares dual costs for both signs of every column. Each returned result is independently checked against the primal identities, all dual bounds and equality of costs. The implementation assumes full row rank; dependent rows must be removed after testing consistency. An independent exhaustive search over all bases matched all 120 small rational problems.

## Grade-three storage repair

The order-three rows are $\mathbf1^T,\mathbf c^T,(\mathbf c^{\odot2})^T,(A\mathbf c)^T$ with targets $1,1/2,1/3,1/6$. Apply exact minimum-L1 correction to these four constraints on each of the 15 rounded order-twelve tableaux (five constructors, three precisions) from the [two-moment panel](TWO-MOMENT-REPAIR.md). All have full row rank. All 15 certified optima change four coefficients, requiring between 2 and 32 exact simplex pivots, and all lower-order residuals through grade three vanish. The exact correction cost is monotone with the number of constraints; here it is between 1 and 47.6 times the two-moment cost. The algebraic Feagin and Ono families require 19–48 times the earlier cost, unlike the midpoint families (1–2.05 times), reflecting differences in the fixed-stage constraint geometry.

Repeat all 225 storage-only trajectories with the new exact corrected output. Relative to the two-moment optimum, median storage error ratios are:

| Method | q24 | q53 | q113 |
|---|---:|---:|---:|
| Feagin12-nearby | .0157 | .0121 | .0156 |
| Ono12 | .0201 | .0183 | .0259 |
| Euler | .0145 | .00975 | .00663 |
| Midpoint | .00248 | .00599 | .00312 |
| Alternative midpoint | .0318 | .0438 | .00524 |

The correction improves 224/225 storage-only comparisons. One Ono12 case at q53 worsens; there is no universal error monotonicity. These comparisons isolate coefficient storage, not the arithmetic cost of implementing a correction or same-format realizability. In particular exact binary order three is generally obstructed, so the corrected rational weights are an analytical diagnostic rather than an assertion that they fit the original format. The previous [affine output experiment](AFFINE-OUTPUT.md) showed that large storage-only improvements need not reduce total computed error.

Reproduce with `python sparse_output_repair.py` (independent optimality controls) and `python sparse_repair_probe.py` (the 225 trajectories). The compressed results contain all 15 exact primal-dual certificates and higher-grade residual magnitudes.
