# A detected depth-seven tableau must have the degree-28 phase

Consider any characteristic-zero field and an order-eight, lower triangular Runge–Kutta tableau of width at most ten with a common nonzero diagonal \(g\). Suppose there is no increasing path of eight nonzero strict coefficients ending at a nonzero weight, and \(b_i(2Ac-c^2)_i\ne0\) at some original stage. Then there is an **actual degree-28 middle-clock frame** with the exact two singleton clocks and the calibrated nonzero ordinary opening. Its signed opening is either zero or the calibrated nonzero signed value. No sign or nonvanishing condition on the individual weights is imposed.

The preceding [degree-seven signed-zero theorem](../sdirk-eight-depth-seven-d7-signed-zero-four-moments-native/README.md) excluded one signed opening. Here `FourQ7LInterp.actual_case` discharges the other, `CasePaid .seven false g z`, at every original quadratic middle clock \(z\). The signed interpolant, four moment rows, the two degree-three minors, and the two quadratic Bézout multipliers are those of the **live** original algebra, not those for a zero signed opening. All 210 packed checks (23 determinant/Bézout, 45 contact/moment, 142 interpolation) are replayed. The pointwise theorem `seven_calibrated_false` excludes both signed alternatives on a calibrated degree-seven frame. `seen_forces_twenty_eight` makes the original-tableau deduction with no certificate assumption. The degree-28 openings, undetected tableaux, and paths of eight edges are not excluded here.

**Reproduce.** The generator uses the [original witness archive](../sdirk-eight-depth-seven-four-linear-defect-moments/README.md) and the four byte-pinned common generation modules of the previous native packet. Each interpolation proof is in its own module to keep the 30-second cold limit. The independent checker rebuilds the moments by literal integration and tests every coefficient of the Bézout identity in the quadratic extension, with no guessed root or finite-field specialization. The exact signed-live record is 623,968 bytes. It differs from the signed-zero record. Python steps use python-flint 0.9.0.

~~~sh
p=ai-generated/research/sdirk-eight-depth-seven-d7-signed-live-four-moments-native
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

The replay uses Lean 4.36.0 and stock Mathlib-only paths. The complete closure contains 618 modules; the new portion comprises 63 deterministic arithmetic sources (1,044,881 bytes), their physical join, and the fresh nine-theorem consumer. Every source has a size, time and digest in `first-check.tsv`. All new files are warning-clean and under the 30-second cap; the prior `GradedProducts` notice is the only warning allowed by the complete replay. All nine fresh reports name only `propext`, `Classical.choice`, and `Quot.sound`.
