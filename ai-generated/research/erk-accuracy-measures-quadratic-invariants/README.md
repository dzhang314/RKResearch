# Local and accumulated errors in quadratic first integrals

A small state error, small local invariant error, and small long-time invariant drift are different objectives. We test the last two without fitting a score to solutions. The familiar [Calvo–Sanz-Serna tree identities](https://sanzserna.org/wp-content/uploads/1994/01/22_canonicalBseries.pdf) and [Chartier–Faou–Murua characterization](https://www.ehu.eus/ccwmuura/research/firstintegral.pdf) specify the appropriate coefficients when a quadratic form is conserved for **every** starting state, not just for one trajectory on a constraint surface.

## Why the choice of observable matters

Let I(y)=yᵀCy, with symmetric C, and assume yᵀCf(y)=0 identically. Write B(x,z)=xᵀCz in this derivation. In an ERK step let kᵢ be stage derivatives. Expanding the quadratic form gives the exact identity

    I(y₊)−I(y) = h² Σᵢⱼ (bᵢbⱼ−bᵢaᵢⱼ−bⱼaⱼᵢ) B(kᵢ,kⱼ).

It follows by subtracting 2hΣᵢbᵢ YᵢᵀCkᵢ=0. In particular, for Heun’s two-stage explicit trapezoidal formula this is **h² B(k₂−k₁,k₂−k₁)/4**. For a positive quadratic form, Heun’s drift is always nonnegative in exact arithmetic. Its local invariant error is O(h⁴), even though the method has classical order two.

Every two-stage order-two explicit method with c₂=a≠0 has b₂=1/(2a). Set d=k₂−k₁. The exact same calculation gives

    I(y₊)−I(y) = h² [(1−a)/a B(k₁,d) + B(d,d)/(4a²)].

Since d=ah Df(y)f(y)+O(h²), the leading local term is h³(1−a)/2 times the time derivative of fᵀCf along the true flow. At a fixed T with step h=T/N, summation along an order-two trajectory yields
I(y_N)−I(y_0) = h²(1−a)/2 [f(y(T))ᵀCf(y(T))−f(y(0))ᵀCf(y(0))]+O(h³).
Thus midpoint can have a larger local drift than Heun and yet have a smaller final drift. In particular, the leading boundary difference vanishes over a full period. A score of the unsigned local coefficient cannot capture this cancellation.

**Independent exact-flow check:** take y′=(1+x/2)(−y₂,x), x=y₁, on the unit circle starting at (1,0). Its half-period is 2π/√3; there the true state is (−1,0). The full period takes it back to (1,0). With 2,048 steps midpoint’s final change in squared norm divided by h² was −0.49791 (predicted limit −1/2) at half a period, versus +0.00835 (limit zero) at a full period; more than a thousand positive and negative contributions cancel in the latter. Heun moved the invariant upward at every step in all fourteen tests. Both methods have the same scalar stability polynomial.

## Which higher-order coefficient to test

Write w(t)=bᵀΦₜ(A), σ(t) for rooted-tree symmetry, and u ◁ v for adjoining v as a child of the root of u. For a pair of trees with |u|+|v|=p+1 use
[w(u)w(v)−w(u ◁ v)−w(v ◁ u)]/[2σ(u)σ(v)].
This is the coefficient obtained by expanding the exact quadratic identity above into ordered pairs of elementary differentials. The stored Frobenius score is the square root of the sum of the squared coefficients over **ordered** pairs; we also tested the maximum absolute coefficient. All lower-degree residuals vanish exactly; squared norms and maxima are computed as rationals. These norm summaries do not take into account which elementary differentials are large on an individual equation. The signs and the secular accumulation matter.

**Evidence:** Ten mathematical models have globally verified first integrals, including rigid-body dynamics, Kepler angular momentum, Toda, point vortices, spin precession, a matrix eigenvalue flow, wave mixing and the semidiscrete cubic Schrödinger mass. We also included a deliberately different control: the Rayleigh gradient ODE preserves squared norm only on its unit sphere. Each reported invariant was checked first by symbolic differentiation; the full RK stage identity was independently replayed for one higher-order tableau on each genuine case. In the nine nonlinear genuine cases Heun’s measured local order for the invariant ranged from 3.97 to 4.01, with midpoint roughly 3. The linear rotation control gives order four for both, and the on-sphere-only control gives order three for both. None of those controls is evidence for a method of classical order three or four.

For each ODE we computed six local observations for each of 45 methods (different starting states and step sizes); 16 same-stability-polynomial p5 members only participate in this local experiment. For 29 methods we also compared four finite horizons to two grids (up to 256 steps), with MPFR significands of 11, 24, 53, and 208 bits. This gave **10,208 finite endpoint rows, zero failures**. For state comparisons Taylor refinements and independent DOP853 were used (largest DOP853 endpoint difference 6.2×10⁻¹² on the vortex flow). For a true invariant its exact reference is just its value at the initial state. Accumulated variation in high-precision reference invariants was <4×10⁻⁵⁴. The rayleigh-sphere check is excluded from cross-equation fitting. Test systems remain mathematical representatives, with neither time-frequency nor inferred population prevalence.

## Outcome for the scorecard

- In the 10 published p5 methods, rank correlation with local quadratic drift on nine nonlinear models was **.854 for the pair score and .854 for the generic principal tree ℓ2 norm**: these predictors induce the same ranking. Adding extrapolation controls did not create a clear advantage for the specialized pair score. On the matched-R families its correlations were .698 and .389, versus .743 and .299 for the generic norm. Two families are not enough to favor a universal norm.
- On 12 fifth-order methods at the last horizon, pair-score correlation with invariant drift was .754 at 208 and 53 bits, but .250 at 24 bits and .138 at 11 bits. The raw relative principal residual scored .806 at high precision. Averaging is across ODEs *after* taking the median across meshes/observables (one nonlinear equation gets one vote). Included small samples are descriptive, not population estimates.
- In the two-stage p2 family, the pair score perfectly ordered the sufficiently small local drifts, whereas ordinary tree ℓ2 averaged −.5. At the two fixed long-time meshes its correlation fell to −.194: finite-horizon rankings are not deducible from the size of an unsigned local defect. These comparisons have only three p2 methods, and the analytic identity is more informative than the correlation.

**Recommendation:** report invariant/pseudo-symplectic order or an appropriate signed defect when preserving invariants is the objective. The evidence does not warrant adding another default real number for every smooth RK computation. This is a geometric observable, not SSP, algebraic stability, exact symplecticity of these explicit methods, or arbitrary Hamiltonian energy preservation.

## Replay

Requires Python, NumPy, SciPy, SymPy and gmpy2. The generic tableau and model fixtures are shared with the experiment’s sibling packets rather than copied here. Run:

    OPENBLAS_NUM_THREADS=1 python -B geometry.py \
      --atlas ../erk-accuracy-measures-application-atlas --tables ../erk-accuracy-measures-high-order-trajectory --jobs 3
    python -B summarize_invariants.py
    python -B periodic.py

The replay creates a small disposable cache, the underlying 267 KiB compressed observations, and compact summaries. Only scripts and compact summaries are archived on main. The first nonzero coefficient of an individual problem can occur at a higher order; frequencies, normalization of C and measurement horizons matter. No papers, instrument traces, or third-party code are republished here.
