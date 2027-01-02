# Minimum absolute coefficient repair through order two

Fix the stored stage matrix, with abscissae $\mathbf c=A\mathbf1$, and stored output vector $\mathbf b$. Suppose that the minimum and maximum abscissae $L,U$ are distinct. The defects to be repaired are

$$r_0\coloneqq1-\mathbf b^T\mathbf1,\qquad r_1\coloneqq\tfrac12-\mathbf b^T\mathbf c.$$

Among all exact output corrections $\mathbf d$ satisfying $\mathbf d^T\mathbf1=r_0$ and $\mathbf d^T\mathbf c=r_1$, the least possible $\ell^1$ norm is

$$\min\|\mathbf d\|_1
=\frac{|Ur_0-r_1|+|r_1-Lr_0|}{U-L}
=\max\left(|r_0|,\frac{|2r_1-(L+U)r_0|}{U-L}\right).$$

It is achieved by changing just two coefficients with abscissae $L,U$ by

$$d_L\coloneqq\frac{Ur_0-r_1}{U-L},\qquad
d_U\coloneqq\frac{r_1-Lr_0}{U-L}.$$

The formula concerns absolute, not relative, perturbations. It allows previously zero weights to become nonzero, does not impose signs, and requires no new stages.

## Proof

The two displayed changes have the required sum and first moment. For any feasible correction,

$$
\begin{aligned}
|Ur_0-r_1|+|r_1-Lr_0|
&=\left|\sum_i(U-c_i)d_i\right|+\left|\sum_i(c_i-L)d_i\right|\\
&\le\sum_i [(U-c_i)+(c_i-L)]|d_i|\\
&=(U-L)\|\mathbf d\|_1.
\end{aligned}
$$

The bound is attained by the displayed correction, and the second expression for its value follows from $|x|+|y|=\max(|x+y|,|x-y|)$. This works over any ordered field. The bound, exact optimum and attainment are certified in the Lean module `TwoMomentRepair`. If the clocks coincide, the second constraint is either redundant or infeasible because the two moment rows are proportional.

When the consistency condition is already satisfied, the optimum reduces to $2|r_1|/(U-L)$: a transfer of mass between the two most separated abscissae. This is an exact, parameter-free measure of the smallest perturbation needed to remove the two low-grade storage defects, distinct from the absolute sizes of those defects. It does not assert minimum impact on all higher-order weights; [tail rigidity](../canonical-rk-realization/ROOTED-TAIL-RIGIDITY.md) shows that changing a nonleaf weight necessarily changes arbitrarily high-order weights over a domain.

## Numerical controls

Repeat all 225 matched storage-only order-twelve cases from [ALGEBRAIC-STORAGE-P12.md](ALGEBRAIC-STORAGE-P12.md). Apply the optimum to each independently rounded rational tableau using exact rational arithmetic and execute the corrected coefficients at 1024-bit precision. For each of the 15 method/precision pairs, exact tree residuals through grade four verify that grades one and two vanish.

The repair improves on first-stage anchoring in 221 of 225 storage-only comparisons. The four reversals occur at q113, demonstrating that higher-grade signed cancellations still matter. Median error ratios relative to first-stage anchoring:

| Method | q24 | q53 | q113 |
|---|---:|---:|---:|
| Feagin12-nearby | .00380 | .00588 | .00409 |
| Ono12 | .00327 | .00320 | .00227 |
| Euler | .00189 | .00315 | .131 |
| Midpoint | .00586 | .000168 | .161 |
| Alternative midpoint | .00353 | .00236 | .0281 |

This is a storage-only diagnostic. The correction may require more coefficient precision than the original storage format, and a finite-precision implementation of the two-moment correction can have arithmetic costs and errors not measured here. In particular these results are not a claim that it is always possible to restore order two within the same binary format, or that the new correction should replace the implementation default. They show that, conditional on exact enforcement of the first two order conditions, storage loss in this controlled panel is predominantly associated with those conditions rather than with higher-order defects.

Reproduce with `python two_moment_repair_probe.py`; the complete panel and exact repair costs are in `two-moment-repair-p12.json.gz`.

The [affine residual implementation](AFFINE-OUTPUT.md) avoids explicitly storing the corrected coefficients, but its additional arithmetic does not reliably improve total error.

A [two-word representation](TWO-WORD-REPAIR.md) retains the correction to much higher storage accuracy using at most two extra coefficient words; actual arithmetic comparisons still do not establish a universal benefit.
