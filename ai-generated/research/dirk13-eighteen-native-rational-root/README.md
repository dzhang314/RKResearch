# Exact stock certificate for the real DIRK13 Jacobi root circuit

This is a small, regenerated arithmetic certificate toward recovering
the endpoint for the [literal 18-stage real DIRK13 construction](../dirk13-eighteen-repeated-pair-real/README.md).
It does **not** assert a native real root, a verified physical tableau,
or a new stage bound on its own.

The original construction selects three quadratic roots before
checking the two Jacobi equations. Here the first five input
coordinates are `(k,v,h,w,s)`. Instead of evaluating radicals in
the arithmetic circuit, `k`, `v`, and the sixth-proper amplitude
`h` supply three quadratic residuals. The remaining two residuals
are the exact degree-five and degree-six Jacobi sums with signed
weights. Three additional input coordinates have identity residuals
and are used only to reuse the eight-coordinate
[stock secant-box certificate](../erk11-seventeen-kernel-root-audit/README.md).
No independent physical unknowns or extra tableau stages are added.

[`lattice_program.py`](lattice_program.py) constructs the literal program:
583 rational registers, 116 constant entries, and outputs at
registers 575, 578, 582, 479, 569, 5, 6, 7, in that order.
The fifth and sixth proper amplitudes use the same normalized
polynomials and coefficients as the [exact mathematical tape](../dirk13-eighteen-repeated-pair-real/data.py).
An approximate center and approximate inverse are used **only**
to propose dyadic integers. The interval replay and the proof
of the exact rational left inverse do not assume their accuracy.

## What the Lean kernel verifies

The 25 generated pages check every actual outward-rounded register
at denominator `2^192`, including every live reciprocal.
The admissibility radius is `2^-90`. The centered preconditioned
residual and the secant row-sum bounds have respectively 72 and 57
binary margin bits in the Python integer replay. The stock kernel
independently proves the weaker, sufficient statements
`2^40 * off < radius` and `2^20 * lip < scale` (expressed in the
scaled integer coordinates). It also verifies the entire exact
left-matrix product, not merely a numerical rank or determinant.
Each check is `decide +kernel`, not a native compiler assertion or
an externally supplied interval inequality.

The intended subsequent real theorem must interpret the rational
operations, bind the displayed Jacobi sums, select the actual
minus-square-root branches by strict signs, and apply the contraction
theorem; physical assembly and the rooted order theorem are separate.
There is no archived proof-object input in this replay.

## Replay

The generator uses Python 3 with SymPy 1.14 and mpmath 1.3;
the original rational data has no Arb dependency. In this directory:

```sh
python3 -B build.py /tmp/dirk13-rational-root-build --lean /path/to/lean
```

Lean 4.36.0 (stock, only `Init`) was verified; see
[`stock-replay.txt`](stock-replay.txt). The script directly reuses
the public interval rendering kernel and exact integer left-inverse
template from the sibling ERK11 packets, and regenerates its own
certificate and proof sources under the output directory.
