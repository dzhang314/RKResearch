# A detected degree-28 frame must have a live signed opening

Assume ordinary order at least eight, at most ten stages, a lower triangular tableau over a characteristic-zero field, and common nonzero diagonal \(g\). If there is no eight-edge strictly increasing path of nonzero coefficients ending at a nonzero output weight, and some original \(b_i(2Ac-c^2)_i\ne0\), then the [degree-seven exclusion](../sdirk-eight-depth-seven-d7-signed-live-four-moments-native/README.md) already supplies a degree-28 physical frame. Its signed opening must now equal the **nonzero** signed calibrated survivor. This packet does not reject that remaining opening, the undetected case, or an eight-edge path.

The native theorem `FourQ28ZInterp.actual_case` pays `CasePaid .twentyEight true g z` at every original point. Its coefficients are specific to the zero signed opening. The original degree-28 polynomial is used as a whole; no numerical real root, finite residue, or selective factor is used. The 23 determinant/Bézout checks, 45 contact/moment checks, and 142 interpolation checks are tied by the physical adapter to the actual ordinary and signed donor scores. Neither a signed weight nor a higher-moment determinant is assumed invertible. `twenty_eight_signed_live` gives the framewise exclusion, and `seen_forces_live_twenty_eight` gives the original-tableau consequence.

**Reproduce.** The two Python routes use python-flint 0.9.0. The generator imports the pinned common emitter in the preceding packet; 65 arithmetic source files (1,631,307 bytes) are compared byte-for-byte. The separate checker reads the signed-zero record (1,003,218 bytes), directly integrates the original scalar words, checks the unadjoined donor quadratics, and verifies every Bézout coefficient. There is no modular transfer.

~~~sh
p=ai-generated/research/sdirk-eight-depth-seven-d28-signed-zero-four-moments-native
t=$(mktemp -d)
python3 -Bu "$p/generate.py" --repo "$PWD" --emit "$t/gen" --compare "$PWD/ai-generated/lean/RKCert/ReviewedNative" >"$t/gen.txt"
diff -u "$p/generate-exact.txt" "$t/gen.txt"
python3 -Bu "$p/direct.py" --repo "$PWD" >"$t/direct.txt"
diff -u "$p/direct-exact.txt" "$t/direct.txt"
python3 -Bu "$p/replay.py" plan --repo "$PWD" | diff -u "$p/closure.txt" -
python3 -Bu "$p/replay.py" run --repo "$PWD" --lean "$LEAN" --mathlib-path "$MATHLIB_PATH" --build "$t/build" >"$t/native.txt"
diff -u "$p/native-exact.txt" "$t/native.txt"
(cd "$p" && sha256sum -c SOURCE-SHA256SUMS && sha256sum -c SHA256SUMS)
~~~

The complete 684-source closure uses Lean 4.36.0 and stock Mathlib-only import paths. The 65 arithmetic modules, physical join and independent nine-theorem importer pass in separate serial invocations capped at 30 seconds. `first-check.tsv` records sizes, times and exact contents of every new run. Only the established inherited `GradedProducts` warning is accepted; the nine fresh axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
