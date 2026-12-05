# High-order explicit RK error measures on independent trajectories

**Scope.** A fixed-step, direct-Butcher-form experiment, not a method ranking for all ODEs and not evidence for new stage bounds. Twenty-six exact rational tableaux, orders 5–8, are applied to **11 distinct RHS families**, in 21 designs. Initial states, component units, time-step changes, parameters, endpoint horizons, and spatial resolutions are *not* additional structures. The sampling is purposeful, not a workload probability distribution.

## Why this test matters

A method can give an accurate result in exact arithmetic yet lose precision from rounding its coefficients or from arithmetic while taking a step. Here those effects are measured separately, not inferred from total error. The most useful negative finding is at order five: the chain-only principal error and maximum relative principal tree residual gave *the same ranking* on these 12 methods, even on nonlinear ODEs. They both correlated about 0.845 with final truncation error across the 11 equal-weight domains, 0.905 on the nonlinear autonomous subset. This is a **method-sample confound**, not evidence that a nonlinear ODE depends on the scalar stability polynomial. The scores differ numerically, but agree in ranking. Tableaux that deliberately separate these predictions are needed. Limiting to the ten published p5 formulas gives 0.831 for both (0.906 for the nonlinear autonomous subset). Overall p5 rank correlation for tree ℓ2 was 0.785. At p6 the relative maximum and chain scored 0.655 and 0.620; at p8, 0.327 and 0.164, with only four methods and just two independent published ones: exploratory numbers only.

At order five the actual binary coefficient consistency loss |2^q(sum(round_q b)-1)| correlated 0.686 with *one-step coefficient-only increment error*, against 0.476 for sum |b|. Its rank correlation is only 0.588 on the ten published methods. For the different target of first-increment arithmetic-only error, sum |b| was a modest 0.548 (published-only 0.456); a full absolute-path majorant did not surpass it (0.510 and 0.387). None is a universal roundoff ranking. On the finer mesh at the longer horizon, with stress/repeated-control designs excluded and domains given equal weight, arithmetic-only error exceeded high-precision truncation in 99.8% of successful 11-bit endpoints, 77.8% at 24 bits, and 0.87% at 53 bits. These percentages describe the *chosen* step sizes/horizons, not an implementation theorem or universal crossover precision.

**Accounting.** 6,552 method/grid/precision/horizon endpoint records were attempted (two horizons of a run are correlated); 6,300 completed, 252 have a recorded failure and time/first affected component-run. Of those, 126 are coarse HIRES (all at the longer horizon), 120 are Kaps with deliberately oversized stable-mode steps, four are Burgers and two forced Riccati. The finer follow-up HIRES grid (h=1/64, 1/128) has all 312 endpoints. Every one of 312 SIR physical/unit-scaled paired records agreed exactly after undoing the power-of-two unit change. MPFR has wide exponent range; q=11/24/53 match significand precisions, **not** IEEE exponent limits/subnormal behavior.

## Coverage census

| Structural model | Why included / limits |
|---|---|
| Kepler two-body | Conservative inverse-square Hamiltonian, two different elliptical orbits, phase accumulation; DETEST D family equations at new dyadic initial data. |
| Euler rigid body | Nonlinear quadratic, two invariant quadrics, two proximity-to-separatrix regimes; Jacobi sn/cn/dn analytic reference. |
| Kaps relaxation | Nonlinear invariant slow manifold with tunable transverse stiffness; includes separately reported stability stress. |
| Lorenz 1963 | Atmospheric convection truncation, quadratic chaotic-parameter regime, two initial conditions. Endpoints are at T=1 and T=4, not long-time invariant-measure testing. |
| SIR compartment kinetics | Conserved population/irreversible mass transfer; same equation/IC with 2²⁰ ratio between coordinate units, counted once. |
| HIRES | Eight-component, nonlinear plant photomorphogenesis; original constants and canonical initial data, early transient only (T=1,4 **not** canonical full interval). |
| Periodic viscous Burgers | Nonlinear conservative convective flux and viscosity, central spatial differences on 32/64 cells; reference solves that discrete ODE, not the continuum PDE. |
| Compartment cascade | Defective nonnormal autonomous linear Markov chain with absorbing final compartment; dimensions 12/24. The only autonomous affine model family in this packet. |
| DETEST A3 | Scalar linear *in the state*, periodic coefficient; phase-zero canonical equation/initial data plus phase shift; not affine in the clock-augmented state. |
| Forced Riccati | Genuine state nonlinearity and explicit time dependence; manufactured analytic trajectory (not claimed as measured physics). |
| Prothero–Robinson | Nonautonomous linear-in-state model with exact oscillatory solution and fast decay; stage-time/stiffness stress. |

All cases, labels, windows, constants and step sizes in cases.json. Terms “conservative” and “dissipative” distinguish invariants, smoothing and phase-volume as applicable, not mutually exclusive bins. Missing: strongly constrained DAEs, shocks/non-smooth RHS, very large discretizations, long-term chaotic statistics, adaptive stepping, implicit methods and actual application frequencies.

## Experiment and validation

For each tableau, grid and q compare five trajectories in the same physical state coordinates: reference flow; 192-bit solve with exact rational coefficients and original initial data; 192-bit solve with q-rounded coefficients; same latter solve after rounding the initial state; and direct q-bit arithmetic with the rounded data. Successive vector differences isolate truncation, coefficient, initial-data and arithmetic effects; their sum is the total error, but **their norms need not add**. Rational-to-MPFR high-precision conversion remains rounded, not symbolic. Rounding of constants and arithmetic inside the RHS belongs to the arithmetic effect. One-step increment errors are also compared *before* adding the state. Nonautonomous systems use the stage clock t_n+h c_i, summing each tableau row for c_i in the active arithmetic. No FSAL reuse, output embedding, compensated sum, adaptive step, or extended accumulators. Stop when a state is nonfinite or a dimensionless component exceeds 2^40 (this cutoff is many orders beyond every reference state); blanks are failures, never zero errors.

Analytic references were reevaluated at 176/240 bits. For nonlinear polynomial cases, time-series integration independent of these 26 tableaux was run with both the degree raised and the reference step halved. A separate FP64 DOP853 implementation checked sampled states to max RMS 6.6×10⁻¹¹ (Lorenz). Maximum high-precision refinement difference was **4.03×10⁻⁴¹**, on Burgers-32; smallest positive measured high-precision first-step truncation error was 2.29×10⁻¹⁸. Refinement agreement is not a rigorous enclosure. Quantized coefficients are stored as exact dyadic rationals before 192-bit solves. The state norm is RMS in dimensionless coordinates, equivalently undoing declared component units. Across trials, summarize ordinal comparisons within a fixed order and case/grid/precision/horizon rather than pool incompatible units. Mean of within-domain median Spearman correlations gives equal weight to each application domain, not each mesh; exclude stress Kaps-96, coarse HIRES and duplicate SIR unit control. Only complete comparison cells and nonconstant vectors enter rank correlations. Domain-stratified scores and cell counts can be replayed. No statistical independence between nearby horizons, jointly constructed/embedded tableaux, or resolutions is assumed.

## Exact tableaux and sources

The 18 published formula entries use seven p5 formulas in [NodePy's coefficient source](https://nodepy.readthedocs.io/en/latest/_modules/nodepy/runge_kutta_method.html); primary and embedded 5/6 formulas from Verner, DVERK, and Dormand–Prince, and a Verner 7/8 pair transcribed from [RKLIB](https://github.com/jacobwilliams/rklib/blob/master/src/rklib_variable_steps.f90); the Fehlberg 7/8 pair from [Boost.Odeint](https://github.com/boostorg/odeint/blob/master/include/boost/numeric/odeint/stepper/runge_kutta_fehlberg78.hpp); and the seven-stage [Butcher sixth-order method](https://repository.kaust.edu.sa/server/api/core/bitstreams/4678ff56-fef9-4b52-9987-8e6d1b2a5f5a/content#page=31). Published-tableaux.json is self-contained coefficient data, not copied solver code. SHA256 of upstream source files when transcribed: NodePy a1cc149647ea01c1818dc152001b7a467cbbe6ca42fdd6954d919cac239a8157; RKLIB 7c000c0fc7987175a93b91ddabdc090cb342b7c3d9fdc0c06d4196dcc8b935a7; Boost a9d39665fa613553ae0aff3b0836650141eb91c48f683b3f4805f7d8bca4ce8a. Eight additional rational Euler/midpoint/step-doubling extrapolation controls are explicitly labeled. Primary/embedded outputs sharing stages or extrapolation variants are not independent families. Count by p is 12/6/4/4 with 10/4/2/2 published-formula entries. All order conditions are checked exactly (17,37,85,200 trees by order); each tableau fails at least one tree at the very next order. No compilation or Lean theorem is claimed.

For problem provenance see [Hull, Enright, Fellen and Sedgwick](https://doi.org/10.1137/0709052) and [Enright and Pryce, Algorithm 648](https://perso.ensta.fr/~chapoutot/integration/docs/p1-enright.pdf) (DETEST), the [CWI/Bari test set](https://ir.cwi.nl/pub/4619/04619D.pdf) (HIRES), [Lorenz's original convection model](https://doi.org/10.1175/1520-0469(1963)020%3C0130:DNF%3E2.0.CO;2), [Prothero and Robinson](https://doi.org/10.2307/2005822), and the displayed RHS/reference formulas in problems.py for the normalized and manufactured examples. No claim that every test uses an original publication’s units, step grid, initial conditions or end time.

## Replay

Requires Python and gmpy2 (MPFR), NumPy, SciPy, mpmath. From this directory run:

    python tables.py
    python trajectory.py truth
    python trajectory.py run
    python trajectory.py gather
    python summarize.py
    python pack.py

The generated cache/ and full trajectories.json.gz (about 528 KiB) are intentionally **not tracked**. Compact aggregates.json.gz records eight error summaries by structure/method/precision, failure strata and SHA256 of the canonical full JSON. The local full rows preserve the exact component-run and first failing step. Full FP results and endpoint counts can be reconstructed from the scripts; minor numeric/library variations are possible. No external data downloads are needed for replay.
