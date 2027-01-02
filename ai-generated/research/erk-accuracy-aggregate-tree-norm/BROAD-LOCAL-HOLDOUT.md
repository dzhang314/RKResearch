# Independent orders and spatial mechanisms: local roundoff measures

The [previous local experiment](BROAD-LOCAL-ROUNDOFF.md) showed that
controlling output accumulation makes the Euclidean norm of the output
weights on nonzero stage rows a useful predictor of stage-induced
increment arithmetic. We now test the **same scores without fitting**
on all previously unused orders in the frozen rounded-tableau archive.

The first holdout comprises 32 further methods: three of order 4,
thirteen of order 6, five of order 7, nine of order 8, and two of order
9. They use the same 24 ODE formulations, precisions 11, 24, 53 and 113,
eight local evaluations, and equal-domain cross-constructor comparison
as the preceding experiment. There are 3,072 new method/problem/format
comparisons (24,576 local evaluations), not 3,072 independent problems.
Some constructors recur across orders; the holdout tests new outputs
and orders, not a disjoint source literature.

## Results for independent orders

| Order | Methods / families | K0 ordinary increment rank / no-fit skill | Stage energy exact-dot rank / no-fit skill | State addition dominates |
|---:|---:|---:|---:|---:|
| 4 | 3 / 3 | .565 / -.032 | .562 / -.010 | 288/288 |
| 6 | 13 / 10 | .711 / .810 | .720 / .858 | 1,152/1,248 |
| 7 | 5 / 5 | .871 / .830 | .900 / .876 | 318/480 |
| 8 | 9 / 7 | .752 / .912 | .774 / .965 | 737/864 |
| 9 | 2 / 2 | 1.000 / .938 | 1.000 / .989 | 110/192 |

The exact-dot oracle improves local increment RMS in 2,647/3,072
comparisons. The stage-energy score beats the simpler absolute output
sum in ranking every tested order except the two-constructor order-9
cohort, where they tie. The no-fit magnitude skill, however, can be
dominated by a small number of methods with very large signed output
weights. To make that limitation explicit, restrict comparisons
descriptively to methods whose exact absolute output sum is at most
two. This is a sensitivity analysis, not a new threshold definition.

| Order | Exact-dot stage-energy rank | No-fit skill |
|---:|---:|---:|
| 4 | .562 | -.010 |
| 5 | .722 | .432 |
| 6 | .615 | .028 |
| 7 | .666 | .114 |
| 8 | .615 | -.209 |
| 10 | .687 | -.692 |
| 12 | .789 | -1.165 |

No order-9 cross-family pair survives because one has absolute output
sum greater than 23. The restricted table includes the earlier
orders 5, 10 and 12 for comparison. In particular, the impressive
pooled skill values at orders 6–9 are largely due to recognizing
cancellation-prone outputs. The smaller-scale differences between
otherwise well-conditioned methods are not predicted nearly as well.
Retain the score as a useful coarse local diagnostic, not a precise
fine-grained ranking or an endpoint accuracy measure.

## Spatial holdout

Independently test the original 20 methods on the five previously
frozen spatial ODE models in the
[high-dimensional catalogue](../erk-accuracy-high-dimensional-holdout/).
These are genuinely different mechanisms rather than mesh refinements:
nonlocal porous diffusion (48 states), forced thermoelastic
wave-diffusion coupling (96), Broadwell kinetic transport (192),
driven kinetic Fokker–Planck diffusion (72), and forced
Fourier–Galerkin vorticity flow (48). Use their original starts and
step sizes. Evaluate the archived polynomial rows, computing each
unique monomial once and summing in canonical key order; round each
coefficient to the working precision. This is not a comparison of
alternative spatial discretizations or a hardware implementation claim.

There are 400 RMS records (3,200 local evaluations) over the same four
formats, with no new fitting.

| Order | K0 ordinary increment rank / skill | Stage energy exact-dot rank / skill | Stage energy restricted to absolute output sum ≤ 2 |
|---:|---:|---:|---:|
| 5 | .775 / .746 | .931 / .974 | .890 / .933 |
| 10 | .767 / .467 | .948 / .870 | .925 / .298 |
| 12 | .650 / .322 | 1.000 / .765 | 1.000 / .165 |

The stage energy remains useful even on the restricted spatial
holdout, notably order five. Order twelve has only three methods and
only 20 restricted cross-family pairs, so perfect ordering there is
not a reliable universal estimate. The state-addition term dominates
in 397/400 records; the improved dot product reduces increment RMS
in 317/400. The same energies have strongly negative no-fit skill
for the full local error. Therefore good performance on the increment
does not imply a useful full-state or endpoint prediction.

These two independent validations strengthen the distinction:
a simple tableau-only energy is informative about the arithmetic
of increment formation with a specified implementation, particularly
large cancellations and the spatial panel, but the relevance and
resolution of that measure depends on the error channel and the
problem family.

Reproduce with `python broad_local_roundoff.py holdout` and
`python broad_local_roundoff.py spatial`. Both use the same driver,
frozen tableau archive and summaries as the previous local panel.
The default invocation was independently rerun and reproduced the
entire previous compressed archive byte-for-byte. The new data are
in `broad-local-roundoff-holdout.json.gz` and
`broad-local-roundoff-spatial.json.gz`.
