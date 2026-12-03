# Original donor roots on the two surviving seven-edge diagonal factors

**Statement.** Let an original lower-triangular tableau of width at most ten have order at least eight and a common nonzero diagonal \(g\), over any characteristic-zero field. Assume no path of eight nonzero strict taps ends at an individually nonzero output. Then the actual ordinary and signed opening parameters are constrained by explicit rational functions of the original diagonal and the actual middle clocks. This is a necessary condition on the seven-edge branch, not its exclusion. The real-stage minimum is not inferred from this packet.

Write \(d=2Ac-c^2\), \(B\) for the ordinary opening parameter and \(B'\) for the signed opening. Here \(B'\) is \(g^2+2gu-u^2\) at the actual height-six donor, in the signed shift \(u=1-g-c_i\); the construction starts with the original \(b\), not a normalized signed row. There is a common physical frame and one of these two alternatives:

* **Detected** (\(b_i d_i\ne0\) for some original coordinate): \(B=B_F(g,z)\ne0\) and \(B'=0\) or \(B'=B_R(g,z)\ne0\). A zero signed opening still forces the original source weight to vanish.
* **Undetected**: \(B=0,\ B'\ne0\). The original doubled defect is \(g^2\) at the source and zero elsewhere, and the source weight vanishes. The reverse quadratic is not invoked here: the proof does not restrict this \(B'\) to \(B_R\).

For \(d_7(g)=0\), \(z=c\) at the first middle singleton (height two). Both roots of the original quadratic clock relation are covered. For \(d_{28}(g)=0\), \(z=0\) is a dummy coordinate; the middle clock is a rational polynomial in \(g\). Each \(B_F,B_R\) is printed as \((p(g)+zq(g))/n\) by the corresponding `v_root` in `SDIRK8DonorFitD7FData`, `D7RData`, `D28FData`, `D28RData` (same prefix). The stored first numeral in `atom` is \(n-1\). Each denominator is a positive integer; there is no clock-dependent denominator here.

**Why the quadratic has exactly these roots.** The true five-site sums yield a quadratic \(c_0+Bc_1+B^2c_2\) in each paid orientation. To compute its entries without choosing numerical clock roots, `GradedAffineMarkWord` evaluates words with marks \(a+bg\) by an integer polynomial recurrence. The single opposite mark is affine. Consequently all seven moment inputs match interpolation between the two literal opposite-mark values 0 and 1. The two centered clock signs in the signed calculation are retained. The 132 two-coordinate certificates (33 per phase/orientation) show \(c_0=0,\ c_1+B_*c_2=0\), and exhibit inverses of \(c_2\) and \(B_*\) in each *full original* clock algebra. No residue point, real approximation, simple-root assumption or division by an individual output weight is used. The generic transfer proves these equalities at every permitted specialization; the zero and nonzero root are distinct.

The physical theorem is `RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.physical_donor_specialization`. The real specialization `real_donor_or_eight` starts from the original order, width, triangularity and common nonzero diagonal, and retains the eight-edge alternative verbatim. Neither formal endpoint says a remaining root is realized by a tableau. The independently regenerated normalized integral calculation also finds that the two printed candidates exchange under reflection of the middle pair, and are identical at \(d_{28}\). This final comparison is an additional exact arithmetic check, not an extra native endpoint.

**Replay.** From the checkout root (Python 3 with python-flint):

```sh
p=ai-generated/research/sdirk-eight-depth-seven-calibrated-donor-roots-native
out=$(mktemp -d)
python3 -B "$p/generate.py" --repo "$PWD" --emit "$out" | diff -u "$p/generate-exact.txt" -
for f in "$out"/*.lean; do cmp "$f" "ai-generated/lean/RKCert/ReviewedNative/$(basename "$f")"; done
python3 -B "$p/direct.py" --repo "$PWD" | diff -u "$p/direct-exact.txt" -
python3 -B "$p/replay.py" plan --repo "$PWD" | diff -u "$p/closure.txt" -
```

Use `replay.py run --repo "$PWD" --lean "$LEAN" --mathlib-path "$MATHLIB_PATH" --build "$EMPTY"` for the complete native source replay on pinned Lean 4.36.0, with Mathlib-only object directories and an empty output directory. It runs one process at a time under the existing thirty-second bound for each source. Compare stdout with `native-exact.txt`; only the pinned inherited `GradedProducts` diagnostic is permitted. All new modules and the fresh external importer are warning-free. `first-check.tsv` records their individual source hashes and initial timings.
