# Two original fourth-stage equations, before dividing by their slopes

Let an ordinary order-eight lower triangular tableau over a characteristic-zero field have at most ten stages, common nonzero diagonal `g`, and a path of nine nonzero strict entries ending at a nonzero output weight. Its ten stages are indexed 0 through 9.

On the **forward** side let `t=c₁−g`, let `x=c₃−g`, and let `d₃` be the ordinary, unscaled quadratic stage defect. On the **reflected** side let `t=1−g−c₈`, `x=1−g−c₆`, and let `s₆` be the actual signed quadratic defect of the original transpose, not an independently assumed reverse tableau. The [two physical equations](../../lean/RKCert/ReviewedNative/SDIRK8OriginalFourthDonorRows.lean) are, with the corresponding arguments in each line,

    d₃ V = U,                    s₆ V = b₆ U.

Both hold without any nonvanishing hypothesis on the individual quadratic defects, distinctness between the opening ratios, an invertible fourth slope, any new minor rank, or a fourth-clock separation. In particular the equations are not equivalent to setting the defect equal to `U/V` when `V=0`.

## Why these two expressions occur

Write `z,w` for the quadratic defect and the input at the fourth node of the strict operator. Forward the input is one; in the reflected orientation it is the true output weight. Put `P=g²+2gx−x²`, `B=g²+2gt−t²`. If the three prior sites satisfy `E zⱼ=wⱼ(a+b xⱼ+c xⱼ²)`, then the original fourth row reads

    z V = w U,
    U = B [6ax − 3bP + 2c((g−x)P − g²x)],
    V = 6E g²x − 3Bb − 2c(g²x + B(x−g)).

Here the symbols `a,b,c` in the last display are polynomial coefficients, not tableau entries. The moment identity is [derived before any slope division](../../lean/RKCert/ReviewedNative/SDIRK8PhysicalDonorQuadrature.lean). The three previous shifts are `0,t,2t`. With `v=t/g`, write `k=feed(v)`, `h=beta(v)` and `n=thirdNumerator(v)` as in the [original opening calibration](../../lean/RKCert/ReviewedNative/SDIRK8LegendrePencilInterpolation.lean). The needed coefficients are

    E=2t²k,   a=E g²,   b=t g² (4kh−3k−n),   c=g²(k−2kh+n).

These coefficients use the three actual raw weighted values and do not divide by `k`, `t`, or a donor weight. The [interpolation proof](../../lean/RKCert/ReviewedNative/SDIRK8ThreeDonorDefectInterpolant.lean) uses only the original cubic and defect-line equations and the already established third-site delayed-head identity.

## Exactly when the fourth reflected weight may be cancelled

If the ordinary quadratic defects at stages **9 and 8** are nonzero, then [the original fourth reflected output weight is nonzero](../../lean/RKCert/ReviewedNative/SDIRK8OriginalFourthReverseWeight.lean): `b₆ ≠ 0`. Nothing is assumed about its own defect, its clock, or the other intermediate weights. In fact the cubic and defect-line equations express `6B (M³w)ᵢ` directly in terms of `wᵢ` and `zᵢ`. At the fourth node, `M³w` is the product of the three strict opening edges and the initial nonzero weight. If `wᵢ` vanished, proportionality with nonzero multiplier would force `zᵢ=0`, contradicting that product; the penultimate defect pays `B ≠ 0`. See the [undivided trace and unique path](../../lean/RKCert/ReviewedNative/SDIRK8OpeningCubicTrace.lean).

Consequently `d₆ V = λ U` for the ordinary defect at the same reverse site, where the previously established physical multiplier satisfies `bᵢ dᵢ=λ sᵢ` at all sites. No fourth slope or cofactor is divided out.

## A different part of the argument: the universal stage quartic

Under the stronger hypothesis that **every** ordinary quadratic defect is nonzero, let `e` denote the common forward interpolation scale, `p(x),D(x)` the two forward interpolant polynomials, and `L(x)` the shifted Legendre quartic. Let `q₁,q₂` be the middle complementary minors of the three bilinear calibration rows. With `zᵢ=dᵢ/g²`, [every original stage](../../lean/RKCert/ReviewedNative/SDIRK8LegendreUncancelledFourth.lean) satisfies

    q₁ [e L(cᵢ) − zᵢ p(cᵢ)] + q₂ zᵢ [D(cᵢ) − e zᵢ] = 0.

The two complementary minors carry identical physical scales, so `q₂=B₀ q₁` where `B₀` is the coefficient in the physical Legendre calibration (not the opening-line coefficient `B` above). This requires no nonzero complementary minor. If they vanish the conclusion is still valid but may give no information. No elimination of the original clocks, no valuation-place exclusions, and no new stage minimum are claimed here.

## Replay

After placing the indicated sources under their canonical paths, from this directory:

    sha256sum -c SHA256SUMS
    sha256sum -c SOURCE-SHA256SUMS
    sha256sum -c INPUT-SHA256SUMS
    python3 -B replay.py plan --repo ../../../ | cmp - closure.txt
    python3 -B replay.py run --repo ../../../ --lean "$LEAN_BIN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | cmp - native-exact.txt

The full local dependency closure is source-pinned and the 17-declaration audit uses Lean 4.36.0. No other version is claimed by this receipt.
