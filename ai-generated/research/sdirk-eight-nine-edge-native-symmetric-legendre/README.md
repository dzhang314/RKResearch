# Both primitive valuation equations on the actual nine-edge chart

Let an order-at-least-eight lower triangular tableau over a characteristic-zero field have a common nonzero diagonal g and at most ten stages. Suppose it has an increasing path of nine strict nonzero coefficients ending at a nonzero output weight. Number the physical path from zero, and set u=(c₁−g)/g, v=(1−g−c₈)/g.

* The previously checked [first input](../sdirk-eight-nine-edge-native-symmetric-clock/README.md) gives S(g,u+v,uv)=0 without any further assumption.
* If **every original quadratic stage defect is nonzero** and **u≠v**, the [new original-tableau theorem](../../lean/RKCert/ReviewedNative/SDIRK8OriginalValuationLegendrePolynomial.lean) also gives G(g,u+v,uv)=0. Both S and G are the explicit integral coefficient tensors used in the [historical six-projective calculation](../sdirk-eight-width-ten-six-projective-residue-obstructions/README.md).

This is an original-field necessary condition. No residue field, valuation, diagonal-height bound, cofactor rank, or stage-count improvement is inferred here.

## The mathematical certificate

The [structural cofactor](../sdirk-eight-nine-edge-all-dirty-native-legendre-cofactor/README.md) supplies H(g,u,v)=0, D(u)≠0 and D(v)≠0 under the stated all-dirty hypotheses, without dividing by any minor or assuming u≠v. The new global identity, valid for *all* g,u,v in characteristic-zero fields, is

    H(g,u,v)=1024 g⁶(u−v)D(u)D(v)G(g,u+v,uv).

Here D(x)=x⁸β(x)⁶k(x)²j(x)², β(x)=1+2x−x², k(x)=4x−β(x)(2−x) and j(x)=4x³−12x²+3x+2. Only on the stated original-field chart can all the factors preceding G be cancelled. In particular, the identity does not give the primitive G equation at u=v. The all-dirty hypothesis is not silently weakened to all weights being nonzero. No factor is presumed a unit after reduction.

The literal H circuit [evaluates](../../lean/RKCert/ReviewedNative/SDIRK8LegendreDiagonalTransport.lean) to the original three-row cofactor, including the signed interpolation on the reflected clocks. The literal target uses the 2,219 signed integer coefficients of G in the variables g, σ=u+v, π=uv. Its coefficientwise [independent archive replay](../sdirk-eight-valuation-symmetric-legendre-polynomial/README.md) agrees both with original-clock Lagrange interpolation and the valuation algorithm itself.

The [generic grid lemma](../../lean/RKCert/ReviewedNative/IntegerKroneckerDiagonalGrid.lean) keeps polynomial leaves in the diagonal variable and two ordinary ratio variables. Lean independently bounds the degree in g of each complete expression by 22, using its syntax rather than inferring degree from samples. For each integer g=0,…,22, a [bounded two-variable Kronecker certificate](../integer-kronecker-circuit-certificate/README.md) proves equality at arbitrary ratio coordinates over nontrivial commutative rings. The base 2²⁵⁶ exceeds the combined coefficient-norm bound, and stride 59 exceeds both encoded first-ratio degrees; every one of the 23 gates checks these hypotheses individually. The largest sampled diagonal's integer comparison has 736,923 bits. The field interpolation therefore proves the displayed identity everywhere, not just at integer diagonals.

## Reproduce

Place files under the indicated paths in the canonical checkout, with the symmetric Legendre companion available:

    sha256sum -c SHA256SUMS
    sha256sum -c SOURCE-SHA256SUMS
    sha256sum -c INPUT-SHA256SUMS
    python3 -B regenerate.py | cmp - generated-exact.txt
    python3 -B replay.py plan --repo ../../../ | cmp - closure.txt
    python3 -B replay.py run --repo ../../../ --lean "$LEAN_BIN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | cmp - native-exact.txt

Use Python with python-flint and a matching mathlib. The native replay is serial and locally hash-pinned; the audit records seventeen declarations on Lean 4.36.0 only.
