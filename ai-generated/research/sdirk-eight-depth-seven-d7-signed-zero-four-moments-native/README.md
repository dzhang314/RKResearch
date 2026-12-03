# Depth seven: the degree-seven phase has a live signed opening if detected

Assume an order-eight Runge–Kutta tableau over a characteristic-zero field has at most ten stages, a lower triangular matrix with common nonzero diagonal \(g\), and **no strictly increasing eight-edge path ending at a nonzero output weight**. Write \(d=2Ac-c^2\). If \(b_i d_i\ne0\) for some original physical stage, the [donor calibration](../sdirk-eight-depth-seven-calibrated-donor-roots-native/README.md) furnishes a frame, one of two phases, and an original middle clock. This packet proves that in the degree-seven phase the signed opening of that same frame is its **nonzero** calibrated value. The alternative degree-28 phase is unchanged. The theorem starts with the original tableau, not a candidate set of clocks or individually nonzero output weights.

**What the kernel checks.** For every point \((g,z)\) of the original degree-seven algebra, `FourQ7ZInterp.actual_case` discharges `CasePaid .seven true g z` from the [physical adapter](../sdirk-eight-depth-seven-four-moment-physical-adapter-native/README.md). Here `true` means a zero signed opening. Both roots of the original middle-clock quadratic are covered: the proof uses its defining polynomial without selecting a root, an embedding, or an auxiliary prime.

1. The ordinary nonzero and signed zero donor values are not normalized substitutes. The score at each of the two singleton positions in either orientation is checked against the actual moment contact and its inverse.
2. Six original linear clock factors and two unadjoined monic donor quadratics are tested on each of the degree-ten hull and the two interpolation polynomials. The four signed-defect conditions are then computed from the actual moment recurrence.
3. The two actual three-row minors and **every coefficient** of their Bézout identity are certified in the original scalar algebra. Thus the physical adapter gives an original-tableau contradiction on exactly this opening.

The 210 packed coefficient checks comprise 23 determinant and Bézout checks, 45 contact and moment checks, and 142 interpolation checks. They use ordinary Lean kernel reduction, not an external computation axiom. The four reusable source modules cover denominator-aligned sums, monomial power evaluation at a simple site and modulo a monic quadratic, and contact constants. The theorem `seen_seven_live_or_twenty_eight` imports only verified modules. This packet by itself does not rule out degree seven with a **live** signed opening, either degree-28 opening, undetected seven-edge tableaux, or an active eight-edge path.

**Reproduce.** From a checkout, use Python 3 and python-flint (tested with 0.9.0), and set `LEAN` to pinned Lean 4.36.0 and `MATHLIB_PATH` to the stock Mathlib-only directories. The first route byte-compares all 55 generated native sources (694,286 bytes); the second independently reconstructs contacts, quotient powers, quadrature, and the Bézout identity from the original witness. It imports no generator code. `Consumer.lean` is a fresh ten-theorem import and axiom audit, including the complete scalar case and physical disjunction.

~~~sh
p=ai-generated/research/sdirk-eight-depth-seven-d7-signed-zero-four-moments-native
t=$(mktemp -d)
python3 -Bu "$p/generate.py" --repo "$PWD" --emit "$t/gen" --compare "$PWD/ai-generated/lean/RKCert/ReviewedNative" >"$t/gen.txt"
diff -u "$p/generate-exact.txt" "$t/gen.txt"
python3 -Bu "$p/direct.py" --repo "$PWD" >"$t/direct.txt"
diff -u "$p/direct-exact.txt" "$t/direct.txt"
python3 -B "$p/replay.py" plan --repo "$PWD" | diff -u "$p/closure.txt" -
python3 -Bu "$p/replay.py" run --repo "$PWD" --lean "$LEAN" --mathlib-path "$MATHLIB_PATH" --build "$t/build" >"$t/native.txt"
diff -u "$p/native-exact.txt" "$t/native.txt"
(cd "$p" && sha256sum -c SOURCE-SHA256SUMS && sha256sum -c SHA256SUMS)
~~~

The full closure has 554 sources. The 60 new modules and the fresh consumer took 130.70 seconds in aggregate in the serial staged run; the slowest file took 18.4009 seconds. `first-check.tsv` records each source's size, time, and content and output digests. The replay permits only the already-pinned linter notice in the inherited `GradedProducts` source. The fresh ten axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. Nat literals for the exact original determinant coefficients require no extra axioms.
