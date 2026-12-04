# The first symmetric valuation equation, from a physical nine-edge tableau

Over a characteristic-zero field, let a lower triangular tableau of order at least eight have at most ten stages and common nonzero diagonal `g`. Suppose there is an increasing path of nine strict nonzero entries ending at a stage with an individually nonzero output weight. Number its ten stages from zero. Set `u=(c₁−g)/g` and `v=(1−g−c₈)/g`.

The [original theorem](../../lean/RKCert/ReviewedNative/SDIRK8OriginalValuationClockPolynomial.lean) gives

    S(g, u+v, uv) = 0.

Here `S` is the explicit integral coefficient tensor, with 6,610 nonzero coefficients, used as the first primitive input of the [six-projective-obstructions calculation](../sdirk-eight-width-ten-six-projective-residue-obstructions/README.md). It is not an unspecified polynomial whose existence is asserted. An [independent arithmetic replay](../sdirk-eight-valuation-symmetric-clock-polynomial/README.md) reconstructs it both from the fifteen native word tables and from the valuation calculation's historical fourth-clock code, and the generator here compares every coefficient block.

## Why the identity holds

1. The [physical cofactor theorem](../sdirk-eight-nine-edge-integral-clock-cofactor/README.md) gives a zero integral cofactor `P` and a nonzero guard `h=g⁴u³(u−1)²(u−2)v³(v−1)²(v−2)`. The four coefficients in each of the three bilinear fourth-clock equations are two-by-two minors or polarized minors, with the two single-shift coefficients negated. The native circuit implements those signed minors and proves it evaluates to precisely `P`, including the complemented clock on the reverse side.
2. The [full polynomial identity](../../lean/RKCert/ReviewedNative/SDIRK8ValuationClockUniversal.lean) is `P = 10070523904 × h³ × S(g,u+v,uv)`. For each integer first ratio from 0 to 36, a [bounded two-variable encoding](../integer-kronecker-circuit-certificate/README.md) proves the identity for every diagonal and every second ratio. Its stride 85 exceeds the two degrees in the diagonal (68 and 54 at the largest sample); its base `2⁴⁴⁸` exceeds the sum of the checked coefficient-norm bounds. At the largest sample this bound has exactly 438 bits. Each certificate checks the actual bound, not a presumed estimate.
3. Both sides have degree at most 36 in the first ratio. The cofactor contains twelve factors of degree at most three. On the right the cubed guard has degree at most 18, and the tensor has **total** degree at most 18 in its last two arguments, each affine in the first ratio. Thus the 37 rows prove equality for every first ratio in the characteristic-zero field, not just at integer opening ratios.
4. The displayed nonzero guard and nonzero integer can now be cancelled in the original field, before reduction at any place. There is no assumption of unequal ratios, nonzero individual quadratic defects, nonzero minor, positive tableau weights, or rank three. In particular no asserted reduction modulo a prime is used to cancel the guard.

The universal identity is formalized over characteristic-zero fields; each fixed integer slice holds over every nontrivial commutative ring, and the separate exact packet verifies the integral polynomial identity coefficientwise. This packet proves the necessary clock equation, not sufficiency, not the different quartic Legendre equation, not any of the three valuation exclusions, and not a new stage bound on its own.

## Replay

Place these files under their indicated paths in the canonical checkout. For regeneration, use Python and python-flint with the prerequisites of the linked symmetric input replay. For the native replay, supply a matching mathlib and an empty build directory:

    sha256sum -c SHA256SUMS
    sha256sum -c SOURCE-SHA256SUMS
    sha256sum -c INPUT-SHA256SUMS
    python3 -B regenerate.py | cmp - generated-exact.txt
    python3 -B replay.py plan --repo ../../../ | cmp - closure.txt
    python3 -B replay.py run --repo ../../../ --lean "$LEAN_BIN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | cmp - native-exact.txt

Each local Lean input is hash-pinned. The retained audit checks fifteen declarations and the replay uses Lean 4.36.0. No other Lean release is claimed by this transcript.
