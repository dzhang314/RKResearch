# Can a few tableau-only scores rank *unseen* methods on *unseen* problem domains?

**Yes for two specific questions, not for all three.** On ten published fifth-order tableaux from nine constructor families, the maximum relative principal defect ranks truncation correctly in 90.9% of cross-family comparisons; the first rounded order condition ranks coefficient error correctly in 90.0%. The sum of absolute output weights ranks local arithmetic error correctly in 67.1%, and ties whenever the two tables both have nonnegative output weights. A learned combination of all three scores supplies no reproducible gain. No constructed mixture or extrapolation counts as an independent method in these numbers.

## A new holdout, including genuinely spatial ODEs

The original 16-model Earth and 48-model cross-application tranches were retained. We then added ten previously untouched source formulations, in three internally stratified domains. None is a new parameter setting of a model in the original local accuracy panels. This is a new *convenience sample of formulations*, not an unbiased sample of workloads; the cumulative [cross-source structural census](../erk-accuracy-measures-structure-census/) addresses deeper possible aliases.

| Within-domain subtype | Equation and provenance |
|---|---|
| Turbulent atmospheric boundary | Sharp convective mixed-layer entrainment: volume growth couples the inversion jump and temperature. [Lilly, sharp-top budgets](https://journals.ametsoc.org/view/journals/atsc/59/23/1520-0469_2002_059_3340_eimlpi_2.0.co_2.xml). |
| Atmospheric droplet growth | [Petters–Kreidenweis κ-Köhler equilibrium](https://acp.copernicus.org/articles/7/1961/2007/), combined with [diffusion-limited condensational radius growth](https://pyrcel.readthedocs.io/en/stable/user_guide/sci_descr/). |
| Atmospheric particle aggregation | Conservative Brownian coagulation across six mass bins. [Gelbard–Seinfeld aerosol dynamic equation](https://doi.org/10.1016/0021-9797(79)90289-3); the particular finite-bin truncation is supplied here. |
| Atmospheric thermodynamics | [MetPy moist-lapse equation](https://unidata.github.io/MetPy/latest/api/generated/metpy.calc.moist_lapse.html), with a specified constant-latent-heat Clausius–Clapeyron closure; independent coordinate is pressure. |
| Viscous ice-sheet flow | [Bueler et al. isothermal shallow-ice equation](https://doi.org/10.3189/172756505781829449), Glen exponent three, finite-volume thickness evolution. Not a repeat of thermodynamic sea-ice enthalpy. |
| Marine geophysical entrainment | [Morton–Taylor–Turner integral buoyancy-flux system](https://doi.org/10.1098/rspa.1956.0011) in a stratified water column; independent coordinate is height. |
| Ocean geometric acoustics | [BELLHOP ray equations](https://oalib-acoustics.org/website_resources/Rays/GeneralDescription.pdf), written for the ray angle in a smooth stratified sound-speed profile. |
| Relativistic stellar structure | [Oppenheimer–Volkoff hydrostatic mass/pressure equations](https://doi.org/10.1103/PhysRev.55.374), illustrative linear EOS; off-center radial IVP, not a global neutron-star model. |
| Stellar wind acceleration | [Parker isothermal wind](https://doi.org/10.1086/146579), regular supersonic branch, not a sonic-point crossing calculation. |
| Optical transfer | [Janett et al. four-component polarized radiative transfer](https://doi.org/10.3847/1538-4357/aab3d9); smooth position-dependent propagation matrices that do not commute. |

`spatial_atmosphere.py` emits every equation, constant, closure, initial condition, step size, source and selection rationale. Local MPFR methodology matches the other tranches, including separated coefficient, initial and arithmetic errors and independent reference checks. All 3,120 new cutouts (26 p5–8 tables × 2 states × 2 steps × 3 precisions) completed, with zero reference-floor hits. Maximum RMS difference across Taylor reference refinements 1.914e−31 and against a binary64 DOP853 solve 5.685e−14 (the Kelvin-temperature problem); neither is a certified numerical error bound. Retain the 28 KiB aggregate, not fresh copies of its per-model streams. The local arithmetic channel measures the computed *increment*, not final-state rounding or accumulated global error.

## Crossed prediction design

There are 44 distinct between-constructor *method* pairs and 36 distinct *constructor* pairs. Data are medians within a model–method–precision cell. A test fold excludes **all results** for either tested constructor family, and every outcome from the held-out whole application source (alternatively whole broad field). For instance, to predict Cash–Karp versus Fehlberg on a new source, no training datum is from that source, Cash–Karp, or Fehlberg. The seven remaining families provide training pairs. The predictors are computable from the tableaux, whose static score ranks in this fixed published inventory are known; neither method needs even one training ODE. This is **not** the earlier matrix-completion procedure. We compare only published p5 because an analogous p7/p8 study would have only two independent published methods.

For a method pair, predict the sign of the observed difference using the difference in intrinsic-score midranks. The fixed score for each channel requires no fitting. To permit a richer comparison, fit zero-intercept, unregularized least squares to the signs of training pairs, with no tuned parameters; test only the sign out of sample. The three scores are maximum relative tree defect, absolute output-weight sum, and first rounded order-condition defect **at the tested precision**. The six-score diagnostic adds the conventional principal ℓ₂ norm, absolute path majorant, and second rounded order-condition defect. True ties are excluded, predicted ties receive half credit. Weight nested ODE source, domain, subtype and structure equally; never count precision, nearby states, or related formulas as independent fields. To avoid hidden pooling, here are the measured probabilities of correct comparison:

| Predict truncation / quantization / arithmetic | Old 64 formulations, crossed source/families | All 74, crossed source/families | All 74, crossed broad domain/families |
|---|---|---|---|
| Prescribed one score per channel | .927 / .900 / .680 | .909 / .900 / .671 | .909 / .900 / .671 |
| Fitted three-score combination | .914 / .870 / .690 | .907 / .872 / .667 | .909 / .873 / .662 |
| Fitted six-score combination | .800 / .836 / .660 | .780 / .842 / .662 | .780 / .847 / .651 |

On the **ten new equations alone**, prescribed scores achieve .874 / .900 / .653. At fixed p5 the chain-defect ranking happens to agree with the relative maximum in this published panel; see [the matched-pedigree counterexample](PEDIGREE-MIXTURES.md) before interpreting the .909 as evidence for a universal nonlinearity measure. Deleting each constructor family from the final evaluation gives .883–.928 for truncation, .878–.916 for quantization, .625–.690 for arithmetic. These are sensitivity ranges, not statistically representative population confidence intervals. Negative results concern these declared predictors and these local ODE computations; they do not preclude better geometry-conditioned error estimators.

## Why ordinary arithmetic remains hard to rank

If the simple arithmetic score merely misses a universal ranking, an *empirical* ranking of the same methods learned from the other ODE studies might do better. `predictability.py` estimates the winning method for every pair from all other sources, **at the same arithmetic precision**. This is easier than cold-start because the compared methods themselves have been observed in training.

* All ten published methods: the majority winner transfers in .665 of arithmetic comparisons versus .934 for coefficient quantization and .909 for truncation.
* Among six methods with nonnegative output weights, the learned ranking of arithmetic error transfers only .493, while quantization transfers .977. These methods are Butcher 5, Bogacki–Shampine 5, Cash–Karp 5, and the fifth-order members of Dormand–Prince 65, Verner 65 and DVERK 65. Across the three individual held-out studies the positive-weight arithmetic result is .484–.499. Pooling precisions rather than respecting the format reduces quantization transfer from .934 to .777 across all ten, an empirical reason to index that score by format.

What if nothing changes but **where this same ODE is evaluated**? Start two integration steps further along the same reference solution, at the same step size and the same precision. For the six positive-weight methods, the earlier versus later pairwise ordering agrees in **.985** of truncation comparisons and **.997** of coefficient comparisons, but only **.496** of arithmetic comparisons. Halving the step at the very same state gives .989, .991, and .509 respectively. Both states are ordinary deterministic calculations, not independent draws of random noise. This is evidence against a universal *fine ordering of local realized arithmetic errors* in this cohort. It is not evidence against worst-case conditioning, distributions of arithmetic error across states, reliable gross-cancellation flags, or separate long-horizon global measures.

## Replay

Recommended dependencies and source packets are as in the main Earth README. The canonical initial 50-model atlas snapshot is used here, dropping its two declared scientific aliases.

```sh
# Here TABLES and ATLAS are the sibling high-order-trajectory and application-atlas packet dirs.
python spatial_atmosphere.py --manifest > /tmp/spatial-cases.json
python spatial_atmosphere.py --tables-dir "$TABLES" --atlas-dir "$ATLAS" \
  --out-dir /tmp/spatial --workers 3
# In lieu of regenerating the new raw simulations, use the supplied spatial-aggregates.json.gz.
OPENBLAS_NUM_THREADS=1 python coldstart.py --scores "$TABLES/scores.json" \
  --earth earth-aggregates.json.gz --atlas-dir "$ATLAS" \
  --extra /tmp/spatial-cases.json spatial-aggregates.json.gz --output /tmp/cold.json
OPENBLAS_NUM_THREADS=1 python predictability.py --scores "$TABLES/scores.json" \
  --earth earth-aggregates.json.gz --atlas-dir "$ATLAS" \
  --extra /tmp/spatial-cases.json spatial-aggregates.json.gz --output /tmp/transfer.json
# Optional: needs local raw caches from running each of the three tranches.
python regime_reliability.py --scores "$TABLES/scores.json" --atlas-dir "$ATLAS" \
  --earth-dir /tmp/earth --spatial-dir /tmp/spatial --output /tmp/within-case.json
```
