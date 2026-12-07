# Signed interaction of local RK error channels

The separate truncation, coefficient conversion, input conversion and arithmetic errors are vectors. Their norms are useful diagnostics, but adding those norms or taking their root-sum-square is not an identity for the actual total error. This reanalysis quantifies when such magnitude-only aggregation works on existing matched local data, without any new ODE solves.

**Conclusion.** Given the four *actual observed* component magnitudes, root-sum-square performs well for coarse magnitude comparison across this archive: its within-order pairwise log-ratio skill is .9846 and its rank concordance .8992. It is less trustworthy when two channels have comparable magnitudes: rank .7869, although it rises to .9524 when the true between-method total contrast is at least a factor two. Most rank misses are therefore modest comparisons, but substantial reversals occur. There is no mathematical basis for assuming these channels are independent random directions. This supports keeping the independent diagnostic columns and using signed, problem-conditioned error information when a close method comparison matters. It does not imply a new intrinsic score or a fitted aggregate.

## 1. Mathematical distinction

[THEORY.md](THEORY.md) derives the sharp polygon lower bound and triangle upper bound given only the four nonnegative component norms. Both are attainable in dimension at most two. If t denotes the actual total norm and c_i the four component norms, then

\[
 \max(0,2\max_i c_i-\sum_i c_i)\le t\le\sum_i c_i.
\]

Also,

\[
 \frac{t^2}{\sum_i c_i^2}-1
 =\frac{2\sum_{i<j}\langle\boldsymbol\epsilon_i,\boldsymbol\epsilon_j\rangle}{\sum_i c_i^2}.
\]

This single normalized cross term can be calculated from truly matched archived component and total magnitudes. It does not identify individual pairwise angles, a covariance matrix, or a random-error model. The corresponding exact geometric identities motivate the numerical reanalysis; the reported archive norms themselves are floating numerical observations, not exact reconstructed vectors. Even an ideal zero-mean conditional arithmetic noise model would retain the deterministic cross terms of truncation and the two conversions.

## 2. Frozen data and comparisons

Use the same 15 previously archived matched local formulations and 51 distinct ordinary tableau catalog entries as [the scorecard revalidation](../erk-accuracy-scorecard-revalidation/README.md). The geometric/continuum and external high-order formula measurements share exactly the same underlying five model/reference protocols and are joined without counting their formulations twice; the high-dimensional and memory/electrodiffusion panels supply five each. The method repertoire varies by panel. Each observed local quantity is a physical Euclidean RMS **increment** difference, and the four vectors are the successive differences from true to intended, stored coefficients, stored initial input, and actual computed increment. Their sum is the observed total increment error. Independently aggregated medians and global stored-state errors are not admitted.

Here native means the ordinary RHS evaluation in MPFR at the active significand precision with the archived separate operation policy and unrestricted exponent range, not a native IEEE/FMA hardware experiment. The primary direct-RHS arithmetic panel has 18,765 valid matched cells (6,255 at each of q11, q24 and q53), and 66,660 same-order/different-family comparisons. The q113 memory-only panel (2,295 cells) and once-rounded exact-RHS geometric/external panel (10,800 cells) are kept separate. The latter reuses the same deterministic channels and only changes the arithmetic vector/total; these are not independent extra populations. There are no new formulation counts. The loader retains the prior invalid/floor/out-of-catalog and exact-alias exclusions. No matched native triangle violation is detected at displayed precision; largest relative excess in the q113 controls is 1.68×10^-16, consistent with numerical magnitude reporting and well within the declared 5×10^-12 tolerance.

For a cell compare actual total to three **oracle** magnitude aggregations: maximum component norm, root-sum-square (RSS), and sum. “Oracle” means the four component magnitudes are already measured, not predicted from a tableau. Compare their ratios on matched same-order, same-state, same-step and same-format pairs across different constructor families. As before, the log-ratio skill baseline predicts equal errors; rank gives half credit to ties. Repeat observations are nested beneath domain, subtype, structure, model, order, constructor family (or family pair), source and, for cell summaries, formula. Weight groups rather than treating every method/state/precision row as an independent ODE.

The predeclared balanced subset requires the two largest component magnitudes to be within a factor two of each other. This is not a fitted threshold. A secondary material-comparison diagnostic uses actual total between-method ratio at least two, explicitly conditioning retrospectively on the observed target, not choosing a prediction rule. No slopes or aggregation parameters are fitted.

## 3. Actual magnitude interactions

Weighted 10th, 50th and 90th quantiles of actual total / RSS:

| Protocol | All cells | Balanced cells | Weighted balanced fraction |
|---|---|---|---:|
| Native common formats | .8321 / 1.0000 / 1.1241 | .6439 / .9801 / 1.1982 | 34.18% |
| Once-rounded RHS, geometric/external | .7249 / 1.0000 / 1.1966 | .5968 / .9738 / 1.2814 | 46.16% |
| q113, memory panel | 1.0000 / 1.0000 / 1.0000 | No qualifying cells | 0% |

RSS is within a factor two of the observed total on 98.05% of weighted native cells and 94.16% of their balanced subset. The corresponding oracle-RHS values are 97.00% and 93.59%. The native weighted normalized cross term has median −2.08×10^-8 and mean −.0132 (balanced median −.0394, mean −.0376). In the balanced subset, 55.73% have negative aggregate cross terms; after dropping any one whole domain this fraction lies in 54.45–57.01%, and after dropping any one constructor family in 55.19–56.40%. Small aggregate mean cancellation is not evidence that the vectors are probabilistically independent.

The native balanced fractions at q11, q24, q53 are 46.21%, 45.07%, 11.25%. Among the comparatively rare balanced q53 cells, total/RSS quantiles broaden to .5386/.9736/1.3096 and only 91.90% are within factor two. The q113 panel has no balanced cells but is not literally all truncation-dominated: a few especially small-truncation high-order cases are arithmetic-dominated. It demonstrates the easy unbalanced regime, not independence of error directions.

The lowest positive native total/RSS cell is the embedded Tanaka–Muramatsu–Yamashita order-seven output on the third GLE state at largest step, q24. Its component magnitudes are

| Channel | Observed RMS |
|---|---:|
| Truncation | 2.2298×10^-9 |
| Coefficient conversion | 1.30085×10^-5 |
| Input conversion | 0 |
| Arithmetic | 1.30110×10^-5 |
| Total | 1.02874×10^-6 |

The RSS is 1.83986×10^-5, about 17.88 times the actual total. The two large terms must substantially cancel; the measured norms alone do not reveal their exact angle.

## 4. Does the interaction matter to method comparison?

| Native subset | Pair count | Max skill/rank | RSS skill/rank | Sum skill/rank |
|---|---:|---:|---:|---:|
| All | 66,660 | .9841/.8635 | .9846/.8992 | .9783/.8779 |
| Both balanced | 12,304 | .9624/.7603 | .9637/.7869 | .9632/.7433 |
| Actual total ratio ≥2 | 32,151 | .9881/.9893 | .9879/.9890 | .9832/.9821 |
| Both balanced and actual ratio ≥2 | 3,166 | .9629/.9441 | .9631/.9524 | .9637/.9527 |

The once-rounded RHS balanced RSS result is .9605/.7972 (11,779 pairs), and .9583/.9463 for the 3,298 balanced pairs with a true contrast of at least two. Dropping each whole native domain in turn gives balanced RSS rank .7765–.7989; dropping each constructor family .7601–.8477. Thus the decline in concordance is not dominated by one particular domain or method family. The high skill numbers concern the magnitude of logarithmic ratios, not PCA explained variance and not zero-shot prediction by the intrinsic scorecard. The material-contrast subsets are deliberately retrospective.

A concrete native comparison illustrates that the remaining reversals can be meaningful in relative terms. On the logarithmic LP central-path formulation, fifth archived state, largest step, q53, both following order-six methods have balanced channels (magnitudes in units of 10^-18):

| Channel | Dormand–Prince 65(6) | Tanaka–Kasuga–Yamashita–Yazaki 6A |
|---|---:|---:|
| Truncation | 1.7212 | 1.9977 |
| Coefficient conversion | .3500 | .3071 |
| Input conversion | .1505 | .1505 |
| Arithmetic | 1.3451 | 1.5128 |
| RSS | 2.2174 | 2.5291 |
| Actual total | 3.1643 | .3629 |

Maximum, RSS and sum all rank the first method better from its component magnitudes. Actual total ranks it **8.719 times worse**. With the once-rounded RHS arithmetic the same pair reverses by 13.066 times. These are small absolute errors in the specified units and a retrospective strong-reversal illustration, not a universal practical advantage of the second tableau.

## 5. Practical implication

RSS of well-estimated local component magnitudes is a defensible rough display for this sampling regime, especially if one channel dominates, but it is neither exact nor a new intrinsic property. The four diagnostic channels should remain separate. To compare a difficult pair or a crossover regime, use the signed error contractions or validated finite-step estimates (such as the [signed local-tail certificate](../erk-accuracy-signed-local-tail-certificate/README.md)), with the actual conversion and arithmetic conventions specified. A fitted universal weighted total would hide rather than resolve this geometric ambiguity.

## Replay

Run `bash reproduce.sh /path/to/RKResearch/ai-generated/research`. The script reuses and pins the published importable scorecard loader, hashes all source archives, and computes nested no-fit statistics, deletion sensitivity, factor-two materiality checks and concrete reversal witnesses. Only the compact expected receipt is stored; optional `--out` emits the derived raw statistical receipt. Python 3.12 and NumPy 2.3.5, one BLAS thread. No ODE solving or Lean-native claim.
