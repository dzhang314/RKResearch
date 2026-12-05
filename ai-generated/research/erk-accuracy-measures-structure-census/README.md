# How many genuinely different ODEs have we tested?

**Short answer:** more than a list of application names can establish, and fewer than adding up individual catalogue rows would suggest. In this explicit five-collection audit there are 284 tested formulation entries. Fourteen deliberate family links collapse 16 repeats or conservative aliases, leaving 268 candidates. We can fingerprint 180 of those candidates: after identifying additional coincident supports, there are **134 polynomial and 33 strictly rational templates**, or **167 different support signatures**. We have **not** verified that there are 200 different physical mechanisms, nor that these equations sample applications in their real-world frequencies. The 88 unfingerprinted representatives (piecewise, transcendental, noninteger state powers, or otherwise unresolved) receive no extra credit toward the matched signature count.

|collection|tested entries|polynomial rows|strictly rational rows|unclassified rows|
|---|---:|---:|---:|---:|
|Short local applied-math atlas|50|28|12|10|
|Earth and environmental applications|16|7|5|4|
|High-order finite-trajectory experiment|11|7|0|4|
|DETEST nonstiff blocks A and B|10|7|1|2|
|Pinned dysts catalogue holdout|197|105|18|74|

Counts in the table precede cross-source merging. Trajectory starts, step sizes, precisions, orbital eccentricities, equivalent physical coordinate units and mesh refinements were already folded into their single underlying field. The 197 catalogue models were the runnable subset of 222, not 197 independent disciplines. Missing: 23 inherited/array RHS dispatches, one array of parameters, and one outside the study’s scope. The studies use different protocols (from finite trajectories to locally estimated leading coefficients); none of these counts says every tableau did every test on the same grid.

## What the signature proves

We use the **actual exercised coefficients**, as exact decimal rationals where supplied, not generic symbolic parameters. For a rational component, cancel all common factors and record the monomial exponents in its reduced numerator and denominator; coefficient magnitudes and signs are ignored. Time is distinguished. In dimension at most six, take the lexicographic minimum of the complete support over all simultaneous permutations of the state components, acting also on output indices. For larger finite-dimensional models we use a coarser multiset invariant: each row records the time and its own state exponent and the sorted exponents of other states, with records sorted across terms then rows. This can merge non-isomorphic graphs; it cannot distinguish permutation-equivalent supports. Terms which vanish at the tested parameters do not count. State-independent transcendental constants can be coefficients. Three real applications sharing precisely the same algebraic form but using different coefficients therefore generate at most one signature.

Different signatures are rigorous differences **of these coordinate/support descriptions**. They do not rule out affine mixing, translation of the state origin, nonlinear conjugacy, reduction along invariant manifolds, an explicit forcing clock embedded in the state, or coefficients of a shared parametric template passing through zero. Identical supports do not prove identical vector fields or comparable errors. Differences in dimension across different stencils need not represent distinct physical equations, hence the separate human-curated family links before counting. The 96-bit digests provide identifiers for compactness; full pre-hash canonical forms are computed exactly.

Examples: the spatial NLS and a two-guide optical dimer are one scientific lineage, not two new equations by changing mesh. The Goodwin economic cycle is grouped with the classical Lotka–Volterra calibration, while the measured exogenous-drive and inertial variants of the FitzHugh–Nagumo line are credited once. Distinct names such as Hastings–Powell and McCann–Yodzis match in reduced rational support; the Lorenz, Chen and UnifiedChaotic fields match in polynomial support at the tested parameters. These are *not* claims that their flows coincide. Conversely, purely affine fields with very different nonnormality, spectra or dimension can all produce elementary differential response in only the unbranched chain direction. Application lineage, coordinate structure and independent **RK accuracy directions** answer three different questions.

## Reproducibility

The compressed result lists every credited row, source, reason for nonclassification, and crosswalk. The short indices `dysts-index.json.gz` and `detest-index.json.gz` are derived metadata stripped of all numerical trials; the script also accepts the full results from the underlying studies. Use the published [dysts 1.0 wheel](https://pypi.org/project/dysts/1.0/), sha256 `df162b28132d8147fce0b02bca22303c1080548b28d27486510e0152f446ccf5`, **without installing it**. The replay interprets a small symbolic arithmetic grammar, not third-party code, and refuses unrecognized expressions. For Earth cases generate the manifest with the companion earth_atlas.py script. With Python and SymPy, from this folder:

    python ../erk-accuracy-measures-earth-applications/earth_atlas.py > earth.json
    python -B census.py --atlas ../erk-accuracy-measures-application-atlas/catalog.json \
      --earth earth.json --trajectory ../erk-accuracy-measures-high-order-trajectory/cases.json \
      --detest detest-index.json.gz --dysts dysts-index.json.gz --wheel dysts-1.0-py3-none-any.whl \
      --out check.json.gz

The Earth input is also shipped only as a compact local manifest when a separate Earth packet is not present; use `--earth earth-manifest.json.gz` as a standalone fallback. Local archive filenames may change the gzip header; compare the **decompressed** JSON. All individual model references and exact tested regimes remain with the originating numerical packets.

## Next targeted additions

Do not add one more oscillator merely to hit a number. Highest-value gaps are (a) piecewise events and true event localization, treated outside smooth B-series datasets; (b) algebraic and transcendental RHSs not covered by this fingerprint; (c) invariant versus phase/trajectory error measured over multiple periods; (d) spatial grid scales and stiff comparisons counted as **regimes**, not independent ODE structures. Give within-domain ecology and mechanics subtypes weight separately from rare catalogue families; do not let a single large catalogue dominate any claim about utility for applied work.
