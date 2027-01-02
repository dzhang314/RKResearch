# Compensating the state update: fixed-horizon validation

The [local decomposition](BROAD-LOCAL-ROUNDOFF.md) shows that the final
state addition overwhelms the arithmetic error in the increment. Does
compensating that addition improve actual trajectories and recover the
predictive power of the tableau energy scores?

## Controlled experiment

Reuse all 20 frozen order-5, 10 and 12 tableaux, 24 existing ODE
formulations in 14 domains, and precisions 11, 24, 53 and 113. Keep
each original eight-step horizon fixed; compare 8 steps of length h and
32 steps of length h/4. The reference is the 320-bit evaluation of the
same method and step grid, not the exact ODE flow. Arithmetic-only
errors compare to the identical rounded tableau and starting state
evaluated at 320 bits; combined rounding errors compare to the original
320-bit intended tableau and starting state. Both use the endpoint
maximum norm divided by unit roundoff.

Change only the final state addition using standard Kahan compensated
summation, or only the output dot product using the exact dyadic
accumulation oracle from the preceding study, or both. Specifically,
for each component keep one correction word k, initially zero, and
apply in the working precision:
```
v = increment - k
z = y + v
k = (z - y) - v
y = z
```
The stage inputs use the ordinary single-word y, not y-k. The reported
endpoint is likewise the single-word y. No extra field evaluations are
needed; the exact-dot variant is an oracle rather than a runtime
comparison. The same stored coefficients, RHS code and stage arithmetic
are used in all four variants. All 1,920 eight-step plain reference
comparisons reproduce the preceding panel exactly.

## Results

Each row is a paired comparison of Kahan compensation alone versus
ordinary state addition (without the exact-dot oracle). Lower is better.

| Order | Steps | Arithmetic wins / ties / losses | Median arithmetic error ratio | Median combined rounding ratio |
|---:|---:|---:|---:|---:|
| 5 | 8 | 689 / 239 / 32 | .510 | .514 |
| 5 | 32 | 859 / 89 / 12 | .245 | .243 |
| 10 | 8 | 457 / 166 / 49 | .594 | .599 |
| 10 | 32 | 575 / 82 / 15 | .259 | .261 |
| 12 | 8 | 191 / 74 / 23 | .655 | .667 |
| 12 | 32 | 257 / 25 / 6 | .260 | .258 |

Ratios exclude zero baseline errors; wins and ties include them.
At the finer grid compensation reduces arithmetic error in
1,691 of 1,920 comparisons, ties 196 and loses 33. The combined
rounding error improves in 1,690 of 1,920 comparisons; these are not
truncation-error comparisons. Exact-dot accumulation alone usually makes
no difference to the stored endpoint. Combining it with Kahan gives
median arithmetic ratios .241, .245, .246 on the finer grid, versus
.245, .259, .260 for Kahan alone.

Despite this large numerical improvement, neither K0 nor the simple
stage-energy score reliably predicts endpoint arithmetic error: all
pooled no-fit log-ratio skills remain negative. Domain-balanced
cross-family rank concordance for the combined intervention on the finer grid
is near chance (
.451–.537). The strong previous
local-increment rankings cannot be promoted to endpoint predictions
simply by compensating the final update. Remaining single-word endpoint
quantization, feedback through the rounded state and time, and the
signed accumulation of local errors are not captured by these scores.

This is evidence in favor of compensated updates when roundoff is
limiting, not a universal monotonic theorem, a performance benchmark,
or a new tableau score. It reuses the same application and constructor
families rather than adding independent validation cases. The order-12
cohort has only three constructors. The full 3,840 paired records are
in `broad-compensated.json.gz`; reproduce with
`python broad_compensated.py`.
