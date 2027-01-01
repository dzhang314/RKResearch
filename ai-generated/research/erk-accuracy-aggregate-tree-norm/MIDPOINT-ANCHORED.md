# Correcting consistency leakage in high-order midpoint methods

The earlier [anchored-output study](../erk-accuracy-consistent-output-difference-form)
and [native validation](../erk-accuracy-native-anchored-output) show
that a consistent explicit RK method admits a first-stage anchored
representation of its output without new evaluations. Here we test
the same intervention on the high-order midpoint family, for which
[storage-only error](MIDPOINT-STORAGE.md) is dominated by consistency
leakage.

Keep every rounded stage entry and every output coefficient except
the first unchanged. Instead of independently storing that coefficient,
compute the increment as

\[
 h\left(\mathbf K_1+\sum_{i>1}\widehat b_i(\mathbf K_i-\mathbf K_1)\right).
\]

Its mathematical first coefficient is \(1-\sum_{i>1}\widehat b_i\).
Every nonleaf Butcher weight vector vanishes at the zero first row,
so all elementary weights of order at least two are unaffected.
This is now Lean-certified in `ZeroRowOutput.lean`: the nonleaf
invariance holds for any zero row over commutative semirings,
and the explicit consistency correction over commutative rings.
No positivity or field hypothesis is used.

## Uniform coefficient perturbation bound after anchoring

In the notation of [MIDPOINT-STORAGE.md](MIDPOINT-STORAGE.md),
the stage error contribution is unchanged and is bounded by
\(u|h|F K(e^\rho-1)\).
The direct output perturbation becomes the weighted difference of
perturbed stage slopes from the common first slope. Since
\(A\ge0\), with row sum \(c_i\), each perturbed stage differs from
the initial state by at most \((1+u)|h|F c_i\). Thus its slope
difference has norm at most \((1+u)\rho F c_i\).

Every unweighted branch is second order and has nonnegative
output coefficients, so

\[
 \sum_{i>1}|b_i|c_i=K/2.
\]

Indeed, each branch contributes its absolute combination weight
times its first quadrature moment, 1/2, and the one shared
origin contributes zero. Combining gives an order-independent
one-step bound for exact execution with anchored storage,

\[
 \|\widetilde y_{n+1}-y_{n+1}\|
 \le u|h|F K\bigl(e^\rho-1+(1+u)\rho/2\bigr).
\]

For fixed F,L and small h this is O(uh²), rather than O(uh),
with no additional growth in the order for the bounded-K grids.
The same argument applies to autonomous augmentation of
nonautonomous equations. This is not an arithmetic-roundoff
bound and is not a new intrinsic tableau score.

## Controlled comparisons

The same 900 grid/problem/precision cases are replayed with
anchored output and no other arithmetic changes. The corrected
mathematical weights are executed at 512 and 1024 bits; the
anchored representation also matches that mathematical map at
1024 bits up to the checked numerical reference uncertainty.
Independently compute exact residuals through grade four:
all 60 corrections make the first residual zero and preserve
every higher residual exactly.

| Order | Median storage ratio | Median arithmetic ratio | Median combined ratio |
|---:|---:|---:|---:|
| 12 | .0249 | .909 | 1.000 |
| 16 | .0265 | .570 | .460 |
| 20 | .0356 | .459 | .306 |

Ratios compare anchored against direct execution. Storage-only
error improves 888/900 times; arithmetic-only error improves
628/900 times. Actual total errors improve in 374 cases,
worsen in 64, and tie at recorded precision in 462. Some
of the ties occur in the high-precision truncation-dominated
regime. The order-12 median total ratio remains exactly 1 at
each precision. At order 20, the median total ratios are .346,
.248, .374 and 1.000 at 24, 53, 113 and 256 bits respectively.
These results are consistent with the earlier lower-order native
experiments: output formation can improve without necessarily
changing the final stored state.

The absolute order-two defect (the normalized residual for the
two-vertex tree) now predicts storage-only error ratios, with
no-fit R² .988, .975 and .993 across the three orders. Taking
the maximum of the first four normalized residuals after
weighting by the corresponding powers of the step size gives
.996, .984 and .992. The latter is not a format- or problem-
independent tableau score, because it uses the chosen step size.
The output norm B gives .686, .700 and .874. This confirms the
importance of retaining the signed low-degree residual profile
rather than equating coefficient storage errors with coefficient
magnitude. The appropriate lowest residual changes when the
output representation forces earlier residuals to vanish.

The experiment extends earlier implementation tests to a
higher-order and higher-cancellation constructor family. It is
not a claim of universal arithmetic improvement. Reproduce
with `midpoint_anchor_probe.py` and `midpoint_anchor_analysis.py`.

The [signed forcing and clock controls](STORAGE-CLOCK-CONTROLS.md)
give an exact binary24 ranking reversal outside the midpoint family,
including a case where anchoring worsens storage-only endpoint error.
