# An independent Earth-application stratum for explicit RK accuracy

**Question.** Do the three proposed channels (smooth truncation, coefficient quantization, arithmetic roundoff) survive a different choice of application fields and subfields? This is a conditional benchmark of local fixed-step errors, not a statistical sample of real-world software usage.

## Independent equations, not independently counted phases or grids

| Field | Primary equation families and provenance |
|---|---|
| Ocean, sea ice, and climate | [Stommel thermohaline overturning](https://doi.org/10.3402/tellusa.v13i2.9491), [two-layer surface/deep heat exchange](https://doi.org/10.1175/JCLI-D-12-00195.1), [seasonal sea-ice enthalpy](https://doi.org/10.1029/2011JD016164) ([nondimensional equations A1–A3](https://tc.copernicus.org/articles/10/1631/2016/tc-10-1631-2016.pdf)), [Daisyworld atmosphere/biota feedback](https://www.jameslovelock.org/biological-homeostasis-of-the-global-environment-the-parable-of-daisyworld/). |
| Land and groundwater hydrology | [Green–Ampt moving wetting front](https://doi.org/10.1017/S0021859600001441) ([modern formulation](https://www.hec.usace.army.mil/confluence/rasdocs/ras1dtechref/latest/overview-of-optional-capabilities/modeling-precipitation-and-infiltration/green-ampt)), vertical Darcy–Richards flux in unsaturated soil with [van Genuchten retention and conductance](https://doi.org/10.2136/sssaj1980.03615995004400050002x), [SUPERFLEX M4 saturation-partitioned runoff and fast storage, Eqs. 5–10](https://gmd.copernicus.org/articles/14/7047/2021/gmd-14-7047-2021.html). |
| Ecosystem biogeochemistry | [Shallow-lake P recycling](https://doi.org/10.1016/S0165-1889(02)00070-2), [Streeter–Phelps river oxygen deficit](https://udspace.udel.edu/server/api/core/bitstreams/6f57c427-5f4f-4435-9d8c-87e3c8c02a66/content), [RothC soil pools](https://www.rothamsted.ac.uk/media/9/download) ([continuous-time implementation](https://github.com/cran/SoilR/blob/master/R/RothCModel.R)), [Klausmeier plant/water pattern PDE](https://doi.org/10.1126/science.284.5421.1826), [pelagic nitrogen/phytoplankton/zooplankton/detritus Eqs. 4–7](https://iris.unitn.it/bitstream/11572/376921/1/L%C3%B3pezMoreira_etal_JL2021.pdf#page=6). |
| Solid Earth and landscape | [Rate/state friction](https://doi.org/10.1029/JB088iB12p10359) with quasi-static spring loading and the [aging law](https://cdfm.stanford.edu/sites/g/files/sbiybj22196/files/media/file/segall1995_0.pdf); [Roering et al. critical-slope sediment transport, Eqs. 8–9](https://doi.org/10.1029/1998WR900090); [Whipple–Tucker stream-power incision](https://doi.org/10.1029/1999JB900120) on a fixed convergent drainage network. |
| Atmospheric processes | [Chapman photochemistry](https://web2.lemoyne.edu/giunta/chapman.html): oxygen photolysis, ozone production and photolysis, bimolecular destruction. This field still has only one subtype here. |

`earth_atlas.py` gives the exact experiment for every row: source, equation, parameters, units/scaling convention, initial state, step, branch restrictions, and comparison group. Mesh discretizations and most parameters are illustrative nondimensional tests, not reconstructions of fitted sites. Three formulations (two-layer heat exchange, river OD, linear soil-carbon pools) are deliberately marked as linear/affine structural controls. They are different applications, not automatically three previously unobserved mathematical structures. The same applies to two starts and two grids. Additional fields are still needed; this is not 200 independent ODEs.

`earth_local.py` reuses the separate atlas's explicit Butcher stepping and interval Taylor reference machinery rather than making a second competing implementation of the data generator. Two states 2h apart on each physical solution; h and h/2; binary significands 11, 24, 53; 26 rational tableaux of orders 5 through 8. The 4,992 comparisons isolate one-step *increments* (not final rounded state) into exact truncation, coefficient rounding, initial rounding, and reduced arithmetic. Smooth branch and positivity assumptions are checked at the function evaluations. All 4,992 finite, none at the reference floor. Maximum per-coordinate RMS reference discrepancy: 8.88e-34 between independent degree/precision/step refinements, 4.45e-16 against binary64 DOP853. Neither is an interval-arithmetic error bound.

## Predicting relative accuracy, not counting trials as independent

Aggregate states and meshes inside each model–method–precision cell. Compare only different tableau constructor families at the same formal order. Prediction ties get half credit; observed ties are excluded. Each pair of distinct constructor families has equal weight at each precision, then each structural group, subtype, broad field, and (for pooled estimates) application study is given equal weight. The independent pooled comparator has 48 of the initial 50 application forms, removing the explicitly declared Goodwin/Lotka–Volterra and loss-dimer/NLS aliases. The Earth sample contains the affine controls above as explicit test conditions. The comparison is between the same methods on new equations, not 64 independently sampled *methods*. In particular only two conventionally published methods of each of orders 7 and 8 are present.

| Among ten published order-five formulas (nine families) | 16 Earth applications | Both source tranches balanced |
|---|---:|---:|
| Relative maximum principal tree discrepancy → truncation | .929 | .927 |
| Chain defect alone → truncation | .929 | .927 |
| Symmetry-normalized principal tree ℓ2 → truncation | .893 | .891 |
| Rounded first order condition → coefficient error | .907 | .900 |
| First, then second condition as a lexicographic pair → coefficient error | .909 | .912 |
| Sum of absolute output weights → arithmetic error | .653 | .680 |
| Absolute path majorant → arithmetic error | .629 | .662 |

The first two scores happen to induce **identical rankings** on these ten particular methods. No claim of redundancy follows: compare the [independent fixed-stability-polynomial experiment](../erk-accuracy-measures-application-atlas/) or the deliberately contrasting families in the [earlier structural validation](../erk-accuracy-measures-structural-validation/). Among the four published p6 methods, chain and relative-max ranking also tied (.850 pooled), but only 17% of the positive-error pairs admit a nonzero-chain log ratio. The full relative max covers 100%; its weighted average absolute log10 ratio discrepancy is .531 versus 1.24 among the chain's evaluable pairs. The two positive-only subpanels differ, so these figures are not a paired superiority test.

Whenever both first-order coefficient leakages are exactly zero in the published p5 set, the next-order leakage ranks all available comparisons correctly. These are **just three method-pair×precision combinations** (two at 11 bits, one at 53, all Higham–Hall vs Cash–Karp), each repeated across the same 64 model experiments. Equal *nonzero* first-order leakages do not have this clean implication: the second residual ranks only .586 of these comparisons correctly. Thus the perturbation hierarchy has a clear conditional interpretation, not a blanket lexicographic precision guarantee.

## How many directions?

The matrix has 26 tableau rows; responses are within-order relative rankings and, separately, standardized log2 magnitudes. The independent units are the model and the constructor family; three precisions are repeated measurements within a model. Weight truncation, quantization, and arithmetic equally, splitting precision weight only inside its channel. Center and scale columns within formal order; equalize within-order constructor-family weights and the two source tranches. These choices are deliberately stated: PCA is not invariant to a weighting or error representation.

| All 26 methods, both sources | First 3 variance fractions | Cumulative | Cross-source/family prediction skill, ranks 1 / 2 / 3 / 4 |
|---|---|---:|---|
| Within-order ranks | .595 / .132 / .078 | .805 | .527 / .637 / .717 / .729 |
| Within-order log2 errors | .729 / .123 / .045 | .897 | .607 / .785 / .835 / .847 |

Here “prediction” means **matrix completion**: the held-out method family has measurements on the other source; all columns from the held-out source are missing for that family. Skill is one minus held-out weighted squared error relative to a zero within-order-centered prediction. It is not a cold-start forecast for an untested tableau. Holding out one broad field in lieu of an entire tranche gives similar skills (rank-3 .723 for ranks, .839 for log errors). The third direction improves prediction even though only two leading rank eigenvalues exceed their individual 95th percentile under 199 independent per-model within-order method-label permutations (the same permutation is used for all features of that model). These percentiles are diagnostics, not calibrated corpus-wide significance levels. With order five alone, three directions are not always enough: log-magnitude cross-source/family skill improves from .669 at rank 3 to .828 at rank 4. Few tableaux, including only two published higher-order pairs, and finite fixed-step local data do not determine a universal dimension.

## Negative result: ranking ordinary arithmetic roundoff

`constant_roundoff.py` tests the direct Butcher output sum on the standard scalar constant field y′=x. For a positive q-bit binary significand x, let d(x) be the sequentially rounded dot product of the rounded weights with x, minus their exact dot product with x. Normalize by 2^(1−q) x, distinguish coefficient rounding from arithmetic, and average across all q-bit significands in [1,2). The RMS and supremum define ideal functionals of the output weights and a *specified implementation*. The test enumerates all significands at 11 bits, samples 8,192 without replacement at 24 and 53 bits (largest of two replica RMS relative differences 4.34%); the finite-sample maximum there is **not** the true supremum. Other candidates were ℓ2(b), ℓ2 of the nontrivial prefix sums, their root-sum-square, and number of nonzero weights. The implementation excludes multiply-add fusion, subnormals and overflow.

None reliably ranks well-conditioned methods. On the pooled 64-case published p5 panel, constant-field RMS .640, ℓ2(b) .677, prefix RMS .608, |b|₁ .680. Among comparisons where both tableaux have nonnegative weights (hence |b|₁=1), the same scores are .522, .494, .512, and .500. The best of the tested constant-field summaries on this subset (.527 for mean absolute error) is near chance. The simple absolute weight sum still catches cancellation; **do not add** these alternatives as general default scalars from this evidence. Nothing here asserts that internal-stage roundoff is impossible to assess on a specified implementation and problem.

## Replay

Use Python ≥3.10 with gmpy2, NumPy and SciPy. From the packet set TABLES to the sibling `erk-accuracy-measures-high-order-trajectory`, ATLAS to `erk-accuracy-measures-application-atlas`, and OUT to a writable scratch directory. The raw per-model streams are regenerated, not duplicated in Git.

```sh
python earth_atlas.py                         # inspect full experimental manifest
python earth_local.py --tables-dir "$TABLES" --atlas-dir "$ATLAS" --out-dir "$OUT" --jobs 3
OPENBLAS_NUM_THREADS=1 python earth_analysis.py --scores "$TABLES/scores.json" --earth-dir "$OUT" \
  --other-dir "$ATLAS" --output "$OUT/summary.json" --permutations 199
python constant_roundoff.py --table-dir "$TABLES" --earth "$OUT/earth-aggregates.json.gz" \
  --other-dir "$ATLAS" --output "$OUT/constant.json" --draws 8192
```

To rerun just the cross-comparison without generating ODE data, copy the supplied 43 KiB `earth-aggregates.json.gz` into OUT. The optional independent polynomial `jet_validation.py` requires the full regenerated `trajectories.json.gz` and `jet-fingerprints.json`, not just their compressed aggregate results. The underlying per-model streams are SHA-256 bound in this Earth aggregate.
