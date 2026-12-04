# Three original clock equations give a rank-independent cofactor condition

Fix a characteristic-zero lower triangular tableau of ordinary order at least eight with at most ten stages and a common nonzero diagonal `g`. Suppose a path of nine strict nonzero entries ends at an individually nonzero output weight. Number stages 0 to 9. The first normalized clock shifts are `u=(c₁−g)/g` and `v=(1−g−c₈)/g`. The endpoint [original_normalized](../../lean/RKCert/ReviewedNative/SDIRK8OriginalNormalizedClockCofactor.lean) establishes two facts about the actual tableau:

1. Three bilinear equations in the fourth clocks `a=c₃` and `d=1−c₆` have a common finite solution: the clocks themselves. Their coefficient rows therefore have signed maximal minors satisfying `q₀q₃−q₁q₂=0`. No rank assumption is made. If rank drops, the four minors vanish and the equation still holds.
2. The factor `g⁴u³(u−1)²(u−2)v³(v−1)²(v−2)` is nonzero. This follows separately from the first-shift nonvanishing and the [native exclusion of the two vertical ratios](../sdirk-eight-nine-edge-no-vertical-end/README.md). No assumption of unequal shifts or nonzero quadratic defects is required for either conclusion.

The equations are the determinant of the strict two-by-two matrix and the coefficients of `s` in the two determinants `det(B+sT)` and `det(K+sT)`, for the mass and clock matrices `B,K` and strict matrix `T`. The already [paid original order conditions](../../lean/RKCert/ReviewedNative/SDIRK8NineMiddleWordPencil.lean) give these equations before evaluating at a rank. The current proof handles the sign of the reflected clock explicitly. Since the shifted input and output clock each appear once, four evaluations recover the four coefficients of each equation. The three-row cofactor identity is valid over every commutative ring.

The native result is the *structured* cofactor equation, not yet an equality to the dense primitive polynomial in Lean. The [separate exact arithmetic packet](../sdirk-eight-regular-clock-canonical-polynomial/README.md) verifies the 12 entries in the three coefficient rows and the full archived primitive polynomial; it does not supply a kernel-checked dense tensor. This is progress on formalizing the existing written lower proof. The known real minimum is **eleven**, not changed by this packet.

There are five new module-style sources and one byte-identical public ancestor, listed together to allow a six-source rebuild against the previous native overlay. Eleven declarations are audited. To replay from scratch in the canonical checkout:

    python3 -B replay.py plan --repo ../../../ | cmp - closure.txt
    python3 -B replay.py run --repo ../../../ --lean "$LEAN_BIN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | cmp - native-exact.txt
