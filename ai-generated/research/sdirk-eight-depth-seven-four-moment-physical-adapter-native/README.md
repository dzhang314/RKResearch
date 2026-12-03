# Physical adapter for four original quadratic-defect moments

This packet formalizes the entire **physical** argument in the [four-moment exclusion](../sdirk-eight-depth-seven-four-linear-defect-moments/README.md). Its endpoint is conditional on four explicit finite scalar-algebra certificates. Those certificates have an independently checked characteristic-zero arithmetic archive, but they are *not* assumed to have been natively discharged by this packet.

* `ordinary_contacts` and `signed_contacts` transfer the five original positions in each orientation to the true scalar moment jets. Both use the division-free singleton identity. The signed theorem works directly with the actual signed second defect and seed \(b\), without assuming detection or inverting individual weights, including at a zero signed opening.
* The monic clock hull reduces every moment needed for the four linear defect conditions to \((\mu_8,\mu_9,1)\). The two indicated three-by-three minors must both vanish. The generic rank argument never divides by a minor or by a higher moment. An elementary theorem transports six coefficient equalities for a Bézout identity with cubic minors and quadratic multipliers; it admits degree drops.
* `physical_four_contradiction` connects those pieces to the original width, order, triangularity, identical nonzero diagonal and no-eight-edge-path assumptions, using the actual ten-place frame and actual \(b_i d_i=\alpha d`_i\).
* `undetected_of_four_files` derives \(b_i(2Ac-c^2)_i=0\) on every original row **if** all four `CasePaid` obligations hold. A `CasePaid` proposition quantifies no tableau, stage or matrix. It asks only for two scored interpolants, a degree-ten hull, the four moment rows, and the two-polynomial Bézout witness at one original algebra point. The two phase factors are degree 7 and 28; in each phase the signed opening is zero or its calibrated nonzero candidate. The ordinary opening is the previously certified nonzero candidate; neither survivor is chosen numerically.

This does not exclude the undetected seven-edge branch and it does not address an eight-edge path. See the separate [native donor calibration](../sdirk-eight-depth-seven-calibrated-donor-roots-native/README.md). The standalone exact [original-algebra witnesses](../sdirk-eight-depth-seven-four-linear-defect-moments/README.md), including both independently checkable scalar replays, are public at 35485b50.

**Cold replay.** From the checkout root, set `p=ai-generated/research/sdirk-eight-depth-seven-four-moment-physical-adapter-native`. Use `python3 -B "$p/replay.py" plan --repo "$PWD" | diff -u "$p/closure.txt" -` for source closure. With pinned Lean 4.36.0, stock Mathlib-only olean directories in MATHLIB_PATH and an empty build directory, use:

~~~sh
python3 -B "$p/replay.py" run --repo "$PWD" --lean "$LEAN" --mathlib-path "$MATHLIB_PATH" --build "$EMPTY" >"$OUT"
diff -u "$p/native-exact.txt" "$OUT"
(cd "$p" && sha256sum -c SOURCE-SHA256SUMS && sha256sum -c SHA256SUMS)
~~~

Each new module and the separate external consumer passed under a 30-second per-source cap; only the pinned pre-existing GradedProducts ancestor linter notice is permitted in the full closure. `first-check.tsv` lists initial source receipts. The fresh consumer prints eight standard-only axiom reports.
