# The curvature defect is exactly the source coordinate

For a strict SDIRK tableau of order at least eight over a characteristic-zero field with at most ten stages and true forward height layout \(\{1,2\}\), define \(\Delta=2Ac-c^2\). If \(e_z\) is the standard coordinate at the original source \(z\), the native theorem proves
\[
\Delta=g^2 e_z,\qquad e_z\in F_2,\qquad b_z=0 .
\]
Every signed row functional annihilating the actual ordinary quadratic-defect space \(F_2\) therefore has zero entry at \(z\). In particular, the defect is zero at a second-height receiver even if its abscissa repeats the source clock \(g\). No assertion is made that a zero output weight is an inactive stage.

## What rules out the repeated clock?

The [opening-scale proof](../sdirk-eight-double-one-two-forced-donors-native/README.md) forces \((c-g\mathbf1)\cdot\Delta=0\), makes the two first-height donors clean, and gives \(\Delta_z=g^2\). Write \(h=c-g\mathbf1\), \(N=A-gI\). On the source, the two height-one rows, and a selected height-two row, the four true grade-two columns \(1,h,h(h-h_u),Nh\) have triangular pivots. The last pivot is nonzero even if the selected row has shift zero. Their actual Volterra images are four independent quartic defects on the same predecessor-closed rows: the diagonal multiplier there is \(-g^2\). Since \(F_4\) has dimension four, those four evaluations detect every actual quartic defect.

The two height-two clocks are distinct, so at least one receiver has nonzero shift. Select that row. It is clean because the scale is zero. The ordinary quartic \(\Delta^2-g^2\Delta\) vanishes at all four selected sites and hence vanishes globally. Thus every entry of \(\Delta\) is either zero or \(g^2\), without assuming anything about the late clocks. At any height-two site with \(h_i=0\), the exact forward identity gives \(\Delta_i=g^2+2(Nh)_i\); the actual two-donor feed \((Nh)_i\) is nonzero. This rules out \(g^2\) there as well.

For each of the five remaining original slots the reflected clock is \(p_i(g)/S\) on \(d_{42}(g)=0\). The product of the five integer polynomials \(S-p_i(g)-Sg\) has degree 165. A degree-41 integer inverse modulo \(d_{42}\) pays a nonzero 2,115-bit integer. Thus none of the five ordinary clocks equals \(g\). The zero-scale relation makes all of them clean, proving the claimed exact support. The source is graph-active and individually output-silent. These statements do not yet rule out its layout or settle other depths.

## Replay

From this directory in the canonical tree:
```sh
sha256sum -c SOURCE-SHA256SUMS && sha256sum -c SHA256SUMS
python3 -B direct.py | diff -u direct-exact.txt -
mkdir -p "$EMPTY_OUT"
python3 -B generate.py ../../lean/RKCert/ReviewedNative "$EMPTY_OUT" | diff -u generator-exact.txt -
cmp "$EMPTY_OUT/SDIRK8SevenLateNonSource.lean" ../../lean/RKCert/ReviewedNative/SDIRK8SevenLateNonSource.lean
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```
The optional generator uses python-flint 0.9.0. The independent standard-library control multiplies and divides the original integer polynomials directly and reconstructs local four/five-row tableaux to test the quartic pivots and the repeated-clock obstruction. These local tests are not full order-eight methods. New modules are warning-free and the consumer audits the displayed mathematical endpoint and six supporting results; only the inherited pinned GradedProducts warning is admitted.
