# No detected width-ten tableau can have output-active depth seven

Let \(A,b\) be a lower triangular Runge–Kutta tableau of order at least eight over a characteristic-zero field, with at most ten stages and a common nonzero diagonal \(g\). If no increasing eight-edge path of nonzero strict coefficients ends at a nonzero output weight, then
\[
                 b_i(2Ac-c^2)_i=0\qquad\text{for every original stage }i .
\]
This is an unconditional native theorem about the actual coordinates, not just nonexistence of solutions to a candidate scalar system. Equivalently, a tableau with any such nonzero product has an active eight-edge path. No sign or full-support assumption is imposed.

**Native proof.** The three previously paid arithmetic cases are [degree seven, signed zero](../sdirk-eight-depth-seven-d7-signed-zero-four-moments-native/README.md), [degree seven, signed live](../sdirk-eight-depth-seven-d7-signed-live-four-moments-native/README.md), and [degree 28, signed zero](../sdirk-eight-depth-seven-d28-signed-zero-four-moments-native/README.md). This packet pays the fourth: `FourQ28LInterp.actual_case` verifies the two scored interpolants, monic clock hull, four actual moment rows, both true cubic minors and their quadratic Bézout multipliers over the full degree-28 algebra with both live openings. There are 210 original coefficient checks. `four_cases_paid` dispatches exactly these four cases; `width_ten_no_eight_undetected` then applies the [physical four-moment adapter](../sdirk-eight-depth-seven-four-moment-physical-adapter-native/README.md) without a remaining scalar-certificate hypothesis. The independent checker directly rebuilds the original moment reads and polynomial identity; finite-field computation is not used.

**What remains.** `width_ten_eight_or_source_only` combines the result with prior native source geometry. Either an eight-edge path exists, or the same physical frame witnesses the actual ordinary defect \(2Ac-c^2=g^2 e_{\rm source}\), zero original source weight, zero ordinary opening, and nonzero signed opening. The latter is a real remaining alternative here. This packet does **not** by itself exclude all width-ten tableaux or prove an eight-edge path for an undetected tableau.

**Replay.** Use Python 3 with python-flint 0.9.0, Lean 4.36.0 and the pinned stock Mathlib-only import paths. The final case regenerates 72 arithmetic files (2,709,077 bytes) and checks one 1,806,933-byte signed-live record. `Consumer.lean` is the independent ten-theorem importer covering physical contacts, the complete scalar case, four-way join and both original-tableau conclusions.

~~~sh
p=ai-generated/research/sdirk-eight-depth-seven-detected-four-moment-closure-native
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

All new files are checked with the same 30-second strict serial cap and no warnings. The only warning in the full closure is the previously frozen `GradedProducts` notice. The ten fresh axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. Per-source sizes, timings and hashes are in `first-check.tsv`. The optional `pilot.py` timing/size control replays the literal highest product coefficient in the final Bézout identity; it is not an additional hypothesis. See `pilot-exact.txt` and use `python3 -Bu "$p/pilot.py" --repo "$PWD" --emit "$t/pilot"`.
