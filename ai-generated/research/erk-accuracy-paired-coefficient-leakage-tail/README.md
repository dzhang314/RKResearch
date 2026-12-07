# Correlated coefficient-conversion error certificate without tree enumeration

[Theory](THEORY.md) gives a signed local estimate with a rigorous remainder proportional to the actual coefficient perturbation. Compare the **exact mathematical** maps of an intended RK tableau and its stored representation, not the exact flow or the result of floating-point stage arithmetic. Two independently certified map remainders typically do not retain the small coefficient difference when subtracted.

The key is to compute the intended stage series and the scaled difference together. The paired scalar algebra, representing x and x+uv, has product

\[
 (x,v)(y,w)=(xy,xw+vy+uvw).
\]

Here \(u=2^{-q}\) in the storage application, and the paired coefficients contain the actual known scaled conversion differences. At u=0 this is ordinary directional differentiation. Unlike treating two independent errors, the unresolved scaled stage difference has a mixed derivative bound involving the base tail times the retained perturbation, plus a first derivative bound on the difference tail itself. A polynomial vector field can be substituted into the retained signed stages completely, so the enriched scaled output polynomial is exact through degree N+1. The unresolved actual conversion error on |h|<=r is at most \(uJ(|h|/r)^{N+2}\). For bounded scaled coefficient differences and a strict base analytic margin, J remains bounded as u tends to zero. Obtaining the scaled input coefficient differences still requires their own exact rounding/certification; this is not a claim of q-independent coefficient-reconstruction cost.

The same proof extends to analytic implicit RK branches under simultaneous nonnegative supersolution inequalities. It certifies the analytic stages continuing the zero-step state, not arbitrary distant implicit roots or iteration convergence. A second extension uses real weighted Taylor remainders for finite-smoothness fields: bound the scaled composition remainder by the directional-derivative integral of the finite difference, with one additional derivative order of the field. This avoids assuming analytic convergence. A C-infinity flat control exhibits nonzero coefficient conversion error although all signed formal local leakage coefficients vanish at the initial point. The explicit analytic, implicit supersolution and real weighted tail arguments were independently audited.

The independent rational verifier uses a quadratic scalar field and a classical RK4 perturbation sequence, with six scales (including the u=0 directional limit), seven retained degrees and three radii. All 126 exact coefficient-mass inequalities and smaller-step bounds pass. It also tests a one-stage implicit midpoint branch at the same six scales: exact simultaneous supersolution inequalities, independent formal coefficients through degree 31, and 18 exact branch endpoint intervals using integer square-root enclosures. A further nonpolynomial control uses the exact rational order-two tableau with a21=2/3, b=(1/4,3/4), and f(y)=exp(−y) at zero. Its actual binary scaled coefficient change is ±1/3. Independent rational alternating-exponential interval checks validate the paired Taylor remainder at 72 cells, including q=256 and 512. All paired intervals have upper/lower norm ratio ≤1.01 already at slope degree two, whereas the independent bound never achieves it at q≥113 through slope degree eight. These are mathematical controls, not new application counts.

## Archived polynomial validation

[Design](DESIGN.md) freezes the three autonomous formulations from the prior [memory and electrodiffusion holdout](../erk-accuracy-memory-electrodiffusion-holdout/): exponential-memory GLE, periodic ionic electrodiffusion, and nonlocal aggregation gradient. The two nonautonomous forms are excluded to avoid making an independent clock-storage claim. All 51 distinct intended tableau representations (orders 4–12, one exact RK4 alias removed), three states per formulation, three step sizes and four significand precisions (11,24,53,113) are used. These 5,508 proposed local records reuse existing benign ODE structures and do not increase the application census. No new true-flow trajectory or numerical ODE reference is computed.

At each fixed degree N=2,4,6,9,12, three certificates use the same enriched signed polynomial:

1. Paired correlated tail at the actual step radius.
2. Paired tail calculated at the largest archived radius, then scaled by the exact power for each smaller step.
3. Sum of independent intended and represented stage-remainders, divided by u.

This isolates the correlation-preserving benefit instead of changing the center or comparison target. All methods use the existing l1 coefficient bound and Euclidean RMS state norm. The direct independent reference is an Arb enclosure of both finite mathematical RK maps, subtracted and divided by u. The exact leading-grade zero checks and the archived signed grade-three and actual conversion magnitudes are separately replayed.

All 5,508 records are valid. The replay makes 5,508 independent direct-interval and archived actual-magnitude checks, 5,508 archived three-grade signed predictor checks, and 86,250 lower-grade coefficient zero-containment checks. Across all depths and three certificates there are 82,620 interval comparisons: 81,756 completely contain their independent reference interval. The other 864 overlap only at the independently verified numerical floor (relative reference width ≤2^-200 and certificate width ≤2^-190). These occur when a low-stage finite polynomial step has an exact or negligibly small omitted tail; the paired bound can be narrower than the separately evaluated reference. There is no disjoint or useful-width noncontainment case. The mathematical containment theorem is not inferred from these numeric comparisons.

Number of norm intervals with upper/lower ratio at most 1.01, **paired / largest-radius reuse / independent**, out of 1,377 records at each precision and depth:

| Retained degree | q11 | q24 | q53 | q113 |
|---:|---:|---:|---:|---:|
| 2 | 716 / 684 / 59 | 728 / 696 / 0 | 706 / 672 / 0 | 707 / 675 / 0 |
| 4 | 1344 / 1344 / 824 | 1334 / 1334 / 161 | 1327 / 1327 / 0 | 1331 / 1328 / 0 |
| 6 | 1377 / 1377 / 1310 | 1377 / 1377 / 931 | 1377 / 1377 / 0 | 1377 / 1377 / 0 |
| 9 | 1377 / 1377 / 1377 | 1377 / 1377 / 1316 | 1377 / 1377 / 551 | 1377 / 1377 / 36 |
| 12 | 1377 / 1377 / 1377 | 1377 / 1377 / 1371 | 1377 / 1377 / 1137 | 1377 / 1377 / 37 |

At degree four every paired interval already proves a positive norm lower bound; at degree six **all** 5,508 paired intervals are within 1%, even when using just the single largest-radius tail. In contrast, the independent sum at degree six cannot resolve any binary64 or q113 record to that ratio. At degree twelve only 37 q113 records resolve to 1% using the independent tails. These are repeated comparisons of the same frozen model/format records, not independent new problem samples.

The size of the improvement has precisely the expected scale. At N=6, the range of the three individual model medians of paired tail / independent tail is:

| q | Median ratio range |
|---:|---:|
| 11 | 6.31×10^-4 – 1.05×10^-3 |
| 24 | 6.37×10^-8 – 1.05×10^-7 |
| 53 | 1.40×10^-16 – 2.15×10^-16 |
| 113 | 1.25×10^-34 – 1.80×10^-34 |

These are model-median ranges, not a pooled median. They verify that a certificate for a finite perturbation should retain the perturbation scale in its unresolved remainder. There is no need to raise the retained degree merely because u is much smaller than the ordinary truncation error.

A cache of exactly the same outward coefficient norms across the three radii reduces repeated computation; the complete independently replayed GLE shard after this refactor has byte-identical raw SHA256. The complete original three-shard replay and exact independent verifier are recorded in expected.json.

## Scope and replay

This is a contextual certificate for a supplied field, initial state, actual coefficient representation and step range, not a proposed universal static score or deterministic roundoff model. The exact finite-pair recurrence can itself be evaluated at a single step; the signed series is useful when grade information or one bound reusable over a step interval is wanted. No claim is made that this is the fastest single-step implementation. The validation is polynomial and explicit; implicit and real-smooth extensions are mathematical results with the rational branch regression, not general numerical solver studies.

Run `bash reproduce.sh /path/to/RKResearch/ai-generated/research` with the pinned sibling sources, Python 3, gmpy2 and python-flint. Interval arithmetic is at 448 bits. The routine compares canonical per-model raw hashes and the independent rational verifier receipt to compact expectations, without storing duplicate multi-megabyte raw data. Optionally pass `--out` directly to the script to retain a generated receipt or use `--models` to replay one complete model shard. This is exact mathematics and certified numerical replay, not a Lean-native proof.
