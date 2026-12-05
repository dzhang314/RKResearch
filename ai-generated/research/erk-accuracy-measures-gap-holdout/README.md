# Independent structural holdout: changing the numerical mechanism

We chose 21 equation formulations to fill gaps in the first application atlas **before** computing their errors. Nine broad domains are represented. The 18-mechanism validation panel contains several structurally different subtypes within computational mathematics, materials/fluids, structural mechanics, circuits, and ecology. A logistic sensitivity system, continuous Newton applied to the SPD matrix square root, and a manufactured time-dependent linear system are additional comparisons, not independent votes in that panel. They still receive the complete numerical validation.

The compact catalogue gives the literal RHS, initial data, scales, step lengths, why each case was included, and an original or supporting source. Numerical examples are normalized; they are not parameter fits. The new computations include smooth-rank matrix projection vs unconstrained factor learning, positive-simplex entropy descent, arclength continuation through a fold, nonholonomic mechanics vs friction memory, circuits with elastic or flux-memory feedback, a moving Stefan front, capillary thin-film mobility, geometric mesh curvature, reversible monomer clustering, habitat occupancy vs saturating mutualism, adapted traffic flow, a Kaldor-type economy, and benign restricted three-body celestial motion. Switching regimes and continuum spatial error are not being tested.

## Tests and independent truth

26 rational p5–8 tableaux × 21 equations × two nearby flow states × two meshes × MPFR 11/24/53 bits = **6,552** valid local comparisons. Zero failed; none of the measured high-precision truncation increments was at the reference-uncertainty floor. We separated high-precision true-flow discrepancy, rounding of the tableau, input-state rounding, arithmetic after those two conversions, and total error using the same direct-Butcher conventions as the first atlas. A second experiment measured **1,344** high-precision local errors for two same-stability-polynomial p5 families (eight members per family). Repeated meshes, states, and precisions never add extra structural families.

Taylor degree/precision and step-halving comparisons differed by at most 1.30×10⁻³¹; independent double-precision DOP853 differed by at most 6.02×10⁻¹⁶. We additionally checked high-precision references to independent analytic solutions in four structurally distinctive cases, with largest discrepancy 9.66×10⁻⁵⁸ in the local RMS metric:

- For **matrix Newton**, XX′+X′X=M−X², hence X(t)²=M+exp(−t)(X₀²−M). Take the principal SPD 2×2 square root. Initially [X₀,M]≠0, so scalarizing the Sylvester equation as X′=(M−X²)/(2X) is invalid.
- For **Fisher–Rao KL descent** the probabilities are proportional to πᵢ[pᵢ(0)/πᵢ]^{exp(−t)}. This checks both the normalization term and the logarithm.
- For the **time-dependent noncommuting linear** system y₂(t)=exp(2t)/2 and y₁(t)=exp(−t)+t exp(2t)/2. Time is the solver clock.
- For the **coupled logistic second variation**, differentiate the exact logistic trajectory with respect to its starting value, twice. This checks that a quadratic first-variation term drives the second variation.
- An additional regular-polygon initial condition for the evolving-curve RHS follows r(t)=sqrt(1−2t), discrepancy 7.11×10⁻⁵⁸. The main numerical comparison uses a **nonregular** polygon, not 12 copies of the radial scalar problem.

## Empirical outcome

The 18-mechanism panel first averages within subtypes and then equally across domains. On the 10 published p5 methods, the Euclidean principal tree coefficient norm has average within-equation Spearman correlation .940 with local truncation, compared to .941 for both the normalized worst tree and the chain. Those last two have identical method ranks on that particular panel. On all 12 baseline p5 methods the Euclidean score correlates .919, versus .926 for those two. These are not estimates of how often each application occurs.

Fixing the entire polynomial in each six-stage fifth-order family eliminates all discrimination from the chain. Across this same held-out panel, the principal tree ℓ₂ scores still correlate **.807 at α=1/720 and .551 at α=1/1000** (worst relative tree: .807 and .569). For each equation, take the median across its four local comparisons of the worst/best errors within that block: across equations the typical ratio is **17.0×** and **8.9×**, with largest ratios **103.9×** and **66.1×**. This is further evidence for nonlinear error invisible to the stability polynomial, not a universal endorsement of ℓ₂ or worst-relative normalization.

The precision-specific consistency defect |Σ round(bᵢ)−1| times 2^q had correlation **.908** with coefficient-only errors in the 10 published p5 methods, versus **.025** for Σ|bᵢ|. For arithmetic-only errors that latter measure correlated .479. Cheaply computable cancellation flags and coefficient conversion predict different error sources, and neither implies high accuracy on every ODE. Results for all orders, all 21 cases, outlying domains and each target are in validation.json.gz; the full individual matched observations are included in matched-local.json.gz. Small p7/8 samples are not strong comparative evidence.

## Incremental structural ledger

Together with the separate 10 spatial/atmospheric tests, the cumulative audit moves from 284 to **315 tested formulation entries**, with 297 candidates after declared alias merges. Under the prior exact rational-support rules, 192 representatives can be classified, with **141 polynomial + 38 proper rational = 179 distinct signatures**. The 105 remaining candidates are deliberately unclassified. Do not read 315 as “315 independent mechanisms,” or 179 as an invariant under arbitrary nonlinear changes of coordinates. An algebraic formula for matrix Newton is genuinely interesting, but is credited in the existing continuous-Newton lineage. The covariance varies with the domain and rank families; the numerical protocol, information source and empirical signal are separate from the symbolic fingerprint.

## Replay

Run the following in this directory with Python, NumPy, SciPy, SymPy and gmpy2, placing the earlier three small benchmark packets in their sibling canonical locations:

    OPENBLAS_NUM_THREADS=1 python -B gaps_local.py --jobs 3
    OPENBLAS_NUM_THREADS=1 python -B gaps_analysis.py
    python -B census_increment.py --previous ../erk-accuracy-measures-structure-census --spatial PATH_TO_SPATIAL/catalog.json

The local scripts use the archived catalogue directly. The only arithmetic primitive added to the first atlas is log, implemented using (log f)′=f′/f in time jets. Reference branch guards reject nonpositive film, radius, singular value, SPD states or invalid friction direction. Each underlying .json.gz cache can be regenerated; it is not stored twice. The incremental census records every additional row and its source/alias/reason for nonclassification. To replay without a separate spatial packet, use spatial-manifest.json.gz (derived metadata, not trajectories). The SHA256 manifest covers this compact packet.
