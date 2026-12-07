# From local increment errors to accumulated stored-state errors

This is the global extension of [the local signed-channel analysis](README.md). It does not solve another ODE or count another application. It asks two separate questions:

1. Given the **actual** four error magnitudes at a trajectory endpoint, how well do maximum, root-sum-square and sum describe their vector total?
2. Can the already observed local increment magnitudes, or a shorter accumulated endpoint error, predict the relative size of the eventual stored-state errors?

The first is an oracle aggregation diagnostic, not intrinsic prediction. The second tests transfer of measured information. The [polygon bounds and aggregate inner-product identity](THEORY.md) apply to each common endpoint norm exactly as to the local norm; the two targets must not be pooled.

## Coverage and matching

The [memory/electrodiffusion](../erk-accuracy-memory-electrodiffusion-holdout/README.md) and [high-dimensional](../erk-accuracy-high-dimensional-holdout/README.md) archives contain all four matched successive final-state vector magnitudes: intended minus true endpoint, stored coefficients minus intended, trajectory with stored initial state minus same-coefficient trajectory with exact initial state, actual computed endpoint minus high-precision endpoint with the same stored coefficients and initial state; the final observed total is actual minus true. Source code establishing these differences and the starting states is pinned. The first panel has horizon 8H and step H or H/2 in q11/24/53/113; the second has horizons 2H and 8H, same two meshes, q11/24/53. Their physical RMS norms and underlying dimensionless variables are retained. Here ordinary arithmetic is the active-format MPFR calculation, not hardware IEEE/FMA.

The common-format horizon-8H panel contains 2,070 cells on ten existing model formulations (1,530 memory/electrodiffusion plus 540 high-dimensional), with 7,050 same-order/different-family method comparisons. The q113 memory panel has 510 cells, 1,860 comparisons; the high-dimensional horizon-2H panel has 540 cells, 1,470 comparisons. The method repertoires differ by source and the exact QD4=classical RK4 alias is removed. No missing matched references, invalid or numerical-floor trajectory rows occurred in the selected catalog. The archive geometric/external panel has no available complete global channel decomposition here, and no once-rounded RHS global total is supplied; neither is imputed.

For every horizon-8H global cell, select precisely the local increment measurement from the same initial state (state/regime zero), model, method, mesh divisor and format. All 2,580 such matches exist. Do not compare their absolute magnitudes as interchangeable quantities: the local target is an increment, the global target the stored final state. Compare their dimensionless interaction ratios, balance and dominant-channel identities, and within-order method error ratios.

## Global error-vector interaction

| Protocol | Weighted balanced fraction | Total/RSS quantiles (10%, 50%, 90%) | RSS log-ratio skill / rank |
|---|---:|---:|---:|
| Matched initial local, common formats | 30.92% | .8726/1.0000/1.1167 | .98684/.89377 |
| Global 8H, common formats | 4.18% | .9730/1.0000/1.0402 | .99599/.96595 |
| High-dimensional global 2H | 18.21% | .9439/1.0000/1.0365 | .99921/.89375 |
| Global 8H, q113 memory | 0% | 1.0000/1.0000/1.0000 | 1.00000/1.00000 |

Balance means the two largest component magnitudes are within a factor two. Accumulated endpoint errors on this panel are much more often dominated by a single channel than the first increment. At 8H the RSS is within a factor two on 99.71% of weighted native cells, compared with 98.64% of their matched local counterparts. There is still cancellation: in the globally balanced cells the weighted negative cross-term fraction is 66.0%, and RSS quantiles .8505/.9938/1.1970; the smallest positive native global total/RSS is .30894 (the formula labeled TsitPap8-embedded on Bouc–Wen at q24, horizon 8H, largest step).

Method-level balanced comparisons are sparse: only 71 pairs at horizon 8H (RSS skill .98238, rank .90754) and 29 having a true total contrast of at least two (rank one for all three oracle aggregations). At 2H the high-dimensional panel has 180 both-balanced pairs, RSS skill .65556 and rank .74342; none has a true contrast of at least two. At q11 its balanced RSS skill is negative (−.15558), despite all individual totals being within factor two of RSS. The small actual between-method ratios are much harder to predict than the gross magnitude scale. This is descriptive support, not a universal claim that global cancellation is negligible.

The following joint weighted balance table compares exactly matched initial-increment and horizon-8H cells:

| | Global unbalanced | Global balanced |
|---|---:|---:|
| Local unbalanced | 66.09% | 2.99% |
| Local balanced | 29.73% | 1.19% |

Largest-channel identity is unchanged on 76.09% of cells. Arithmetic dominance rises from 47.88% locally to 69.95% globally. Input conversion is the largest increment contribution on 19.22% of the weighted local cells, but on none globally; all such cells switch to arithmetic dominance. This is an empirical endpoint-vs-increment distinction, not a universal propagation rule. At q11 and q24 arithmetic is the largest global contribution on 98.36% and 92.75%; at q53 only 18.74%, where truncation is largest on 80.65%. In the selected matched q113 first-state/mesh subset truncation dominates all local and final-state cells; this does not contradict the broader earlier local q113 panel, which includes later states and finer steps and some arithmetic-dominant cases.

## Local information is not a global error score

Use the *actual previously observed local error magnitudes* to predict the ratio of global endpoint error magnitudes for two same-order, different-family methods on the identical model, step, format and horizon. There is no fitted rescaling; the predictors use ratios so the different output targets' overall scale cancels. Compare local maximum, RSS, sum and even the observed local total against the global RSS oracle.

| Predictor | All 7,050 pairs: skill / rank | q11 rank | q24 rank | q53 rank |
|---|---:|---:|---:|---:|
| Local maximum | .61445/.72418 | .6512 | .6252 | .8964 |
| Local RSS | .62145/.72340 | .6334 | .6353 | .8975 |
| Local sum | .62861/.71500 | .6480 | .5982 | .8956 |
| Actual local total | .60991/.72672 | .6327 | .6515 | .8939 |
| Global RSS (oracle) | .99599/.96595 | .9358 | .9641 | .9935 |

Even perfect knowledge of the actual first-step total does not determine the accumulated-error comparison. In q24 the local-RSS global log-ratio skill is −.74516 and actual-local-total skill −.76052 (worse than predicting equal error magnitudes). For q53 local RSS skill .88409 reflects more truncation-dominated cells; q113 local RSS skill/rank .97161/.96589, still not exact. Held individual native domains' local-RSS rank ranges from .6344 to .8393; held constructor families from .5235 to .9251, while true global RSS held-domain rank .8976–.9933. These are fixed no-fit group diagnostics, not statistical confidence intervals.

Material contrasts are easier: among the 2,284 native pairs with actual global total ratio at least two, local RSS rank .96677 and actual local total .96334, while global RSS ranks all correctly. Conversely, in the 825 pairs where both **local** cells are balanced, local RSS-to-global rank .56337 against true global RSS .94745. One must distinguish coarse method screening from selecting a nearly tied tableau.

The same issue occurs between two **accumulated** endpoint regimes. For the five high-dimensional models, compare the exact same 540 cells at 2H and 8H. Balance falls from 18.21% to 2.38%, and the largest-channel identity remains the same on 99.15%. Yet predicted later method rank from actual earlier total is only .69772 (earlier RSS .68889), versus actual later RSS .97490. At q11 earlier-actual skill/rank −1.32677/.47024 and earlier RSS −1.04782/.51220; at q53 earlier actual .99652/.98690. All 380 pairs with true later contrast at least two rank correctly even by earlier magnitude. High pooled log skill (.97124 for early actual total) does not by itself establish reliable ordinary-roundoff rankings.

## Implication and replay

The accumulated-error channel is not just a static local error vector with the same empirical weighting. Propagation, repeated stage arithmetic, stored-state additions and the initial representation effect can alter the dominant source and method ranking. RSS remains a useful coarse display **if the relevant component magnitudes are actually available**; these data do not justify a universal fitted overall score or replacing separate truncation/known-format leakage/arithmetic diagnostics. Use contextual propagated signed estimates or actual trajectory validation when modest method differences are consequential.

[GLOBAL-DESIGN.md](GLOBAL-DESIGN.md) records the frozen scope. Run `bash reproduce-global.sh /path/to/RKResearch/ai-generated/research`; it imports the already-replayed local cross-channel core and pins both that source and its expected receipt. The result includes all nested statistics and signed interaction summaries, materiality strata, transfer results and exact source hashes; only the compact expected raw checksum is committed. No new integrations, ODE count, hardware benchmarks, or Lean-native proof claim.
