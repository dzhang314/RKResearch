# Frozen linear envelope design (2026-12-06; read-only workspace)

{
  "scope": "Certified exact-flow-relative linear error envelopes and archived affine matrix comparisons. No new ODE structure count, no fitted score, no new trajectory solve.",
  "methods": "All 68 exact intended ERK formula entries in the pinned canonical-conditioning raw stability polynomial catalog; independent constructor-family comparisons only within classical order.",
  "radii": [
    "1/4",
    "1",
    "4"
  ],
  "extraDisk": {
    "center": "-1",
    "radius": "1"
  },
  "functions": [
    "absolute: R(z)-exp(z)",
    "relative: R(z)exp(-z)-1"
  ],
  "certificate": "448-bit Arb interval coefficients, exact low-order identities, truncated entire coefficient series with rational geometric exponential remainder, max squared polynomial modulus on circle by Chebyshev-to-Bernstein conversion and adaptive de Casteljau subdivision, exact rational interval comparisons, target relative width 1e-8; verify scalar complex witness independently.",
  "archivedMatrices": [
    "RLC series",
    "closed-loop servo",
    "three-room heat network",
    "non-normal transport cascade",
    "elastic spring chain",
    "linearized integro-mode coupling",
    "periodic heat 8",
    "periodic upwind transport 8",
    "semi-discrete wave"
  ],
  "empirical": "For each existing rational matrix M, use Z=rho M/u where u is a certified dyadic upper endpoint of ||M||_2 within 2^-90 by exact rational LDL bisection. Exactly original two state starts, three normalized dimensionless radii. Evaluate intended polynomial and exact-flow Arb matrix vector; no new physical model or RK trajectory. Verify relative/absolute errors enclosed by respective worst-case scalar envelopes, rank no-fit same-order independent-family pairs by actual positive relative error at fixed matrix/radius/state. Exclude unresolved near ties; balance model/domain and radius, not artificial count.",
  "predictors": [
    "first effective linear chain defect coefficient times rho^grade",
    "absolute coefficient L1 and unit-circle RMS L2 at same radius",
    "absolute disk max",
    "exact-flow-relative disk max"
  ],
  "repeated": "Theorem for arbitrary fixed N repeated equal steps and any real-center disk; primary calculation one step only. Tangent disk center -1 radius 1 additional exact envelope, not claimed universal for matrices with merely spectral containment."
}

Parent approved this assignment. Workspace explicitly read-only after reconnect, no escalation/bypass; execute calculations from stdin and preserve replay code in durable notes. Source hashes to be computed before runs. No direct main edits.
