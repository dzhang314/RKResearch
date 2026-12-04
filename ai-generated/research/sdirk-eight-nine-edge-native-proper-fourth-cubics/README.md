# Both proper fourth-cubic equations, with no rank or fourth-clock exclusion

Take a lower triangular tableau of ordinary order at least eight over a characteristic-zero field. Suppose it has at most ten stages, a common nonzero diagonal `g`, a nine-edge path of nonzero strict entries ending at a nonzero output weight, and a nonzero ordinary quadratic defect at every stage. Number the resulting ten stages from zero. Define the two opening ratios and the dimensionless fourth clock shifts by

    u = (c₁−g)/g,     H = (c₃−g)/g,
    v = (1−g−c₈)/g,   S = (1−g−c₆)/g.

There is one spatial Legendre quadratic, one coefficient `B₀`, and one nonzero signed-to-ordinary multiplier `λ` on the original tableau. With these same physical data, the [two proper cubic equations](../../lean/RKCert/ReviewedNative/SDIRK8OriginalFourthProperCubics.lean) hold:

    K₀(g,u,H) + B₀ K₁(g,u,H) = 0,
    K₀(g,v,S) + λ² B₀ K₁(g,v,S) = 0.

The two coordinate conventions in the older archive use the full normalized fourth clocks `X=1+H, Y=1+S`; the functions here instead take the shifts. The common fit and its multiplier are included in the [native statement](../../lean/RKCert/ReviewedNative/SDIRK8FourthLocalCubicCalibration.lean). No distinction between unequal and equal opening ratios, full rank of a cofactor matrix, nonzero fourth slope, or different fourth and previous clocks is assumed. The ordered nine-edge chart and nonzero ordinary quadratic defects are still hypotheses. No conclusion about a shorter path, a zero-defect case, a valuation place, or the overall minimum stage count is claimed.

## Why division by the three-donor polynomial is legitimate

Write `s` for either side's ratio and `y` for the corresponding fourth shift. The prior three shifts are `0,s,2s`, distinct since `s≠0`. The [primitive numerator and slope](../../lean/RKCert/ReviewedNative/SDIRK8FourthPrimitiveScalar.lean) are Nₛ(y), of degree at most three, and Dₛ(y), of degree at most one. They come from the [original undivided fourth donor row](../sdirk-eight-nine-edge-native-fourth-donor/README.md).

There is a second [undivided physical identity](../../lean/RKCert/ReviewedNative/SDIRK8FourthPrimitivePhysical.lean). If `w` is the true source weight, `z` its unscaled quadratic defect, `T` the third strict matrix power of the source at the fourth site, and `β=1+2s−s²`, then

    z Dₛ(y) = g² w Nₛ(y),
    6β Dₛ(y) T = 6β g³(3s−2)w y(y−s)(y−2s)(y+s−2).

The first source weight is one in the forward direction; on the reverse side it is the actual output weight at the fourth site. The input to `T` is the full source vector. `T≠0` follows from the unique three-edge path, not from an assumption about the intermediate weights. Both displayed identities hold on the original nine-edge tableau *even if a quadratic defect or its line coefficient vanishes*. The paired cubic, however, uses the all-dirty hypotheses to pay `β≠0` and the earlier fourth-weight theorem to pay `w≠0` on the signed side.

At a true fourth coinciding with a previous donor, the second identity gives `Dₛ(y)=0`; the first gives `Nₛ(y)=0`. This does **not** show that the coincidence is impossible. It shows exactly what is needed to dispense with such an exclusion.

Let `e` be the interpolation scale, `L` the quartic Legendre polynomial at the clock `g(1+y)`, and `P,D` the Legendre and defect fits in that same physical coordinate. The superscript-free `D` in the next display denotes that *quadratic fit*, not the linear slope `Dₛ`. The two [raw numerators](../../lean/RKCert/ReviewedNative/SDIRK8FourthLocalCubicExpressions.lean) are

    e L Dₛ² − P Nₛ Dₛ,        Nₛ (D Dₛ − e Nₛ).

They vanish at each of the three interpolation nodes. [Three successive monic divisions](../../lean/RKCert/ReviewedNative/SDIRK8FourthLocalCubicDivision.lean) by the linear factors of `Φ=y(y−s)(y−2s)` are therefore exact. The raw numerators have degree at most six, so the quotients `K₀,K₁` have [degree at most three](../../lean/RKCert/ReviewedNative/SDIRK8FourthLocalCubicDegree.lean), even when a leading coefficient vanishes.

If the true fourth is not a donor, cancel `Φ` in the scalar equation. If it is a donor, both raw numerators and their first derivatives vanish there because their terms contain two factors from `Nₛ,Dₛ`. The three donor roots are simple, so the quotient still vanishes there: `(ΦK)′=Φ′K+ΦK′`. The [generic polynomial lemma](../../lean/RKCert/ReviewedNative/PolynomialQuadraticSimpleRootQuotient.lean) and its [physical application](../../lean/RKCert/ReviewedNative/SDIRK8FourthPrimitiveCollision.lean) handle this without dividing by a zero slope or classifying any exceptional ratio.

## Exact historical coefficient identification

Separately from the native theorem, [the exact comparison](primitive-local.py) constructs both numerators from the signed physical formulas, divides in the integral polynomial ring, changes variable from `H` to the historical `X=1+H`, and compares all eight coefficients with both older constructions: the integrated interpolant and the independent three-tap determinant. Each native cubic equals **+2 g²s²β²** times its corresponding cleaned historical cubic. The [arithmetic transcript](primitive-local-exact.txt) records all eight coefficient hashes and both signs and scales. This comparison is exact integer arithmetic, not a claim that extraction of the historical archived coefficient arrays has already been formalized in Lean.

## Replay

After placing the seven parent-packet files and the present sources in a canonical checkout, from this directory:

    sha256sum -c SHA256SUMS
    sha256sum -c SOURCE-SHA256SUMS
    sha256sum -c INPUT-SHA256SUMS
    python3 -B primitive-local.py | cmp - primitive-local-exact.txt
    python3 -B replay.py plan --repo ../../../ | cmp - closure.txt
    python3 -B replay.py run --repo ../../../ --lean "$LEAN_BIN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | cmp - native-exact.txt

Arithmetic uses the archived Python and python-flint dependencies. The native replay source-pins the full local dependency closure and records twenty theorem axiom reports on Lean 4.36.0. No other Lean release is asserted by this receipt.
