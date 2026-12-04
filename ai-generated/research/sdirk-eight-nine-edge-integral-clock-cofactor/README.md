# A compact integral clock cofactor on the original nine-edge chart

Suppose a lower triangular order-eight tableau over a characteristic-zero field has at most ten stages, common diagonal `g≠0`, and a nine-edge active path ending at an individually nonzero output weight. Let `u=(c₁−g)/g`, `v=(1−g−c₈)/g` (zero-based stages). The [preceding cofactor theorem](../sdirk-eight-nine-edge-regular-clock-cofactor/README.md) expresses three equations in the actual fourth clocks and proves their cofactor consequence.

Here the [original_integral theorem](../../lean/RKCert/ReviewedNative/SDIRK8RegularIntegralClockCofactor.lean) replaces every entry by an explicit integer polynomial in `g,u,v`. The three unshifted stencils, with middle operators `I,C,N=A−gI`, have nine entries each. At either end of a stencil the three choices are `N,C,I`. Thus only 15 literal words are needed: all words over `C,N` of lengths zero through three. Eleven universal word evaluations were [already formalized](../sdirk-eight-depth-eight-three-polarized-marked-gates-native/README.md). The four new whole entry formulas handle the empty word and `C,C²,C³`. Their derivation is from the original order-word evaluation and works irrespective of depth-eight applicability.

Each cell is cubic or less in either ratio with integer coefficients polynomial in the diagonal. The physical pairing times `8!` is `g⁶` times that cell. On the reflected side the clock is `I−C`, so the reflected row is the identity row minus the ordinary clock row. Uniformly scaling the three matrices preserves their three determinant equations. The resulting cofactor, defined over every commutative ring, vanishes on the stated original characteristic-zero tableau. There is no division in its polynomial definition. The guard `g⁴u³(u−1)²(u−2)v³(v−1)²(v−2)` remains nonzero.

The [identification of the cofactor with a multiple of the dense primitive clock polynomial](../sdirk-eight-regular-clock-canonical-polynomial/README.md) is separate exact arithmetic, not an additional native assertion here. The [written-and-exact lower proof](../sdirk-eight-width-ten-no-positive-diagonal-valuation-at-786433/README.md) already puts the real minimum at eleven.

There are fifteen new Lean sources, including twelve generated sources for the new cells, one generated stencil table, one physical theorem and the audit. Eleven declarations are checked. In the canonical checkout:

    python3 -B generate.py --check ../../lean/RKCert/ReviewedNative | cmp - words-exact.txt
    python3 -B compare.py | cmp - divided-power-exact.txt
    python3 -B replay.py plan --repo ../../../ | cmp - closure.txt
    python3 -B replay.py run --repo ../../../ --lean "$LEAN_BIN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | cmp - native-exact.txt

To regenerate the stencil adapter in an empty directory, create the directory and run `python3 -B tables.py DIRECTORY`; the generated module must byte-match the checked source.
