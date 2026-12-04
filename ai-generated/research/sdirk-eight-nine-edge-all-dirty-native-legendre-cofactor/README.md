# The Legendre cofactor on an all-dirty nine-edge tableau

Let a lower triangular tableau over a characteristic-zero field have at most ten stages, order at least eight, nonzero common diagonal g, and a dependency path of nine strict nonzero entries ending at an individually nonzero output weight. Suppose the quadratic defect Ac−c²/2 is nonzero at *each physical stage*. Number the path from 0 to 9 and put u=(c₁−g)/g, v=(1−g−c₈)/g. The [native theorem](../../lean/RKCert/ReviewedNative/SDIRK8OriginalLegendreCofactor.lean) proves

    H(g,u,v)=0,     D(u)≠0,     D(v)≠0,

where D(x)=x⁸β(x)⁶k(x)²j(x)², β(x)=1+2x−x², k(x)=4x−β(x)(2−x), and j(x)=4x³−12x²+3x+2. The possible equality u=v has **not** been cancelled.

## 1. Factor the quartic on the original stages

The [dimension argument](../../lean/RKCert/ReviewedNative/SDIRK8OriginalLegendreDefectFactor.lean) is separate from the cofactor algebra. On a nonsingular width-at-most-ten lower triangular order-eight tableau, multiplication by a pure quadratic defect maps the degree-two stage space into the degree-four zero-profile space. Both spaces have dimension four. The map is onto if it is injective on that *actual four-dimensional subspace*, even over a field of unspecified characteristic. A nowhere-zero physical defect makes multiplication injective on the entire stage space. With the normalized dᵢ=(2Ac−c²)ᵢ/g² the resulting characteristic-zero identity is

    L(cᵢ)=dᵢ(A₀+A₁cᵢ+A₂cᵢ²+B dᵢ),    L(x)=70x⁴−140x³+90x²−20x+1.

No claim B≠0 is needed. Neither the four-dimensional image statement nor this stage factorization assumes a nine-edge path.

## 2. Recover the first three physical samples in either direction

On the forward side the normalized defects at its three consecutive stages are 1, β(u), and −β(u)j(u)/k(u), at clocks g, g(1+u), g(1+2u). The reverse side uses the corresponding triple for v at the three original clocks 1−g, 1−g(1+v), 1−g(1+2v), with a **single common nonzero multiplier** λ. It does not reverse or normalize the entire tableau.

The [signed original transfer](../../lean/RKCert/ReviewedNative/SDIRK8LegendreSignedDefects.lean) only needs a nonzero terminal defect. The weighted quadratic identity fixes λ≠0 at that terminal stage. If the third reverse weight vanished, its unnormalized signed quadratic defect would be twice the product of its two strict edges and the terminal weight, a nonzero scalar. The weighted identity forbids that. Thus only the three weights actually used are cancelled; no assumption on the other output weights, on their signs, or on the rank of the eventual coefficient matrix is needed. The weighted opening equation gives k≠0 on either end: k=0 would imply 3x−2=0, but k(2/3)=4/27. Finally the nonzero original defects at the second and third sites imply β,j≠0 separately. These are original-field facts, not valuation-unit assertions.

## 3. Compare the two interpolated quadratics

Let e(x)=2(gx)²k(x)β(x)[−β(x)j(x)]. For either end let D denote the quadratic interpolant of its three local normalized defects and P that of L divided by the local defects. Both interpolants use the original clock variable. The stored triples are the coefficients of eD and eP. With the *same* polynomial A(x)=A₀+A₁x+A₂x², the two unscaled relations are P_f=A+B D_f and P_r=λ A+λ²B D_r. The [native interpolation](../../lean/RKCert/ReviewedNative/SDIRK8LegendrePencilInterpolation.lean) works with their denominator-cleared equations.

Let q₀,…,q₃ be the signed complementary 3×3 minors of the three coefficient rows with columns (e(v)P_r,−e(u)P_f,e(u)D_f,−e(v)D_r). Then H=e(v)²q₀q₃−e(u)²q₁q₂. A [separate identity over arbitrary commutative rings](../../lean/RKCert/ReviewedNative/SDIRK8LegendreCofactorPencil.lean) gives e(u)²e(v)²H=0 without dividing by a minor, by B, by λ, or by either e. If the row rank drops, it still applies. The original field and the previously earned nonzero factors permit cancellation of e(u)²e(v)² there.

The [independent integer packet](../sdirk-eight-valuation-symmetric-legendre-polynomial/README.md) identifies H=1024g⁶(u−v)D(u)D(v)G with the historical second valuation input. That dense equality is **not** a theorem of this packet. This packet does not dispose of the u=v chart, a zero physical defect, any valuation specialization, or any shorter dependency depth, and asserts no new stage bound. The independent [clock cofactor S](../sdirk-eight-nine-edge-native-symmetric-clock/README.md) needs no all-dirty hypothesis.

## Replay

After placing the files under their indicated paths in the canonical checkout:

    sha256sum -c SHA256SUMS
    sha256sum -c SOURCE-SHA256SUMS
    python3 -B replay.py plan --repo ../../../ | cmp - closure.txt
    python3 -B replay.py run --repo ../../../ --lean "$LEAN_BIN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | cmp - native-exact.txt

Use an empty build directory and matching mathlib. The retained transcript is for Lean 4.36.0 only; the audit covers seventeen declarations. All source contributions are under ai-generated/.
