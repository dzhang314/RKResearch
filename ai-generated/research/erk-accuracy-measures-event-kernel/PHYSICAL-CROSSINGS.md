# Physical crossing holdouts for the quadrature kink kernel

This independently implemented test complements the primary, exact extremum calculation; it is not a separate discovery, second corpus of four new equations, or an extra broad method score. **It applies to an unlocated, single transverse event where the vector field is continuous and its first along-flow derivative jumps.** A step that first locates the event and integrates the two smooth pieces separately is a different algorithm.

Let θ be the fraction of the step before the crossing. The stage at abscissa cᵢ has the exact first-order displacement (cᵢ−θ)hf at the crossing. The error in this stage location is O(h²), also for stages very near the switching surface because f itself is locally Lipschitz. Let J be the right minus left derivative of f along the exact crossing trajectory. The smooth affine parts of the along-flow RHS are integrated exactly by an order-two quadrature. The remaining leading term is h times a shifted ramp with slope jump J. Therefore the RK step minus the true endpoint is h²K(θ)J+O(h³), with

    K(θ) = Σᵢ bᵢ (cᵢ−θ)₊ − (1−θ)²/2.

Here the two branches are assumed sufficiently smooth (e.g. piecewise C² on a smooth transversal switching surface) and all quantities and finite tableau coefficients remain bounded. Thus phase RMS is the square root of the integral of K² from 0 to 1; the worst phase uses max |K|. K is piecewise quadratic. Both squared RMS and worst value have exact rational evaluations for rational abscissae and weights. This argument does **not** extend by replacing the ramp with a step for an arbitrary state-triggered *discontinuous* vector field: different stage orderings can change which branch they see already at first order. The time-only quadrature Peano kernel is classical ([Brass and Petras, *Quadrature Theory*](https://doi.org/10.1090/surv/178)); the nonsmooth ODE order reduction also has a substantial literature ([Janett, 2019](https://doi.org/10.1051/0004-6361/201833984)). No literature-novelty claim is made.

Four event mechanisms, pinned by an exact point on each switching surface:
* [Stommel's box overturning](https://doi.org/10.3402/tellusa.v13i2.9491), flow reversal at (salinity, temperature)=(1/2,1), where the absolute density contrast changes sign.
* [Green–Ampt infiltration](https://doi.org/10.1017/S0021859600001441) with constant rainfall 1, K=2/5 and suction-deficit product 4/5, [rain-limited to ponded flux](https://www.hec.usace.army.mil/confluence/rasdocs/ras1dtechref/latest/overview-of-optional-capabilities/modeling-precipitation-and-infiltration/green-ampt) at F=8/15.
* [Matsumoto's piecewise-linear Chua circuit](https://people.eecs.berkeley.edu/~chua/papers/Matsumoto84.pdf), nondimensional local slopes −1.1 and −.7; cross the positive diode knee at (1,2/5,−1/5). The numerical parameter choice is illustrative, not a chaos claim.
* One-degree-of-freedom oscillator with an extra unilateral Hooke spring, displacement derivative v, accelerations −x for x<0 and −5x for x>0. Exact trigonometric solution on each side. This overlaps the companion packet's contact-type example and serves as an independent check.

For each event use a separate degree-40 power series of the smooth exact flow on each side to obtain the start and endpoint; degree 24 disagreement <2.8e−21 (and an independent analytic check in the oscillator). Step the unsplit nonsmooth RHS in 224-bit arithmetic through 128 equally spaced interior phase midpoints; do not optimize the grid per method. There are 28 methods, four meshes (h=1/16,1/64,1/256,1/1024) and four crossing types: 57,344 steps. Across methods and fields, the median RMS vector discrepancy after dividing by h²‖J‖, relative to the kernel RMS, is respectively .03837, .00913, .00229, .000572. Its largest value on the finest mesh is .00494. The predicted and observed phase-RMS error orderings agree on all nontied between-family comparisons of the conventionally published order-five-through-eight methods at h=1/64 or smaller; some higher-order panels have only one family pair. This is an asymptotic experiment, not a claim about arbitrary real-world error distributions.

**Classical RK4 versus the 3/8 rule.** Both have the same scalar stability polynomial. Their exact kink-RMS² are 1/4320 and 1/25920, their maxima 1/24 and 1/72, and their signed kernels at θ=1/2 are −1/24 and 0. The 3/8 rule has √6 times lower RMS and three times lower worst-case error on a derivative kink in this asymptotic model. These scores need not agree with smooth-truncation or roundoff rankings.

Replay with gmpy2, scipy, and numpy:

```sh
OPENBLAS_NUM_THREADS=1 python kink_kernel.py \
  --tables-dir ../erk-accuracy-measures-high-order-trajectory \
  --atlas-dir ../erk-accuracy-measures-application-atlas \
  --phases 128 --output /tmp/physical-kinks.json
```
