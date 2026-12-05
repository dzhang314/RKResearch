# Nonzero diagonal eliminant for the clean-opening archive

The next aim is to constrain the diagonal without expanding a
large bivariate projection. Work over B = ℤ[√2] and set the
first opening to 1+√2. The two actual archive formulas S and
I₃ give polynomials in V over B[g]. Define their padded
resultant with first size 18 and second size the symbolic
degree of I₃ in V.

1. The homogeneous tensor has degree at most 18 in V. The
   actual finite S has leading coefficient 405 at degree 18.
   Consequently the first polynomial has degree 18 before
   reduction and keeps that degree under reduction.
2. Sending √2 to 558 modulo 1031 and setting g=1 gives the
   actual two finite polynomials, already proved coprime.
   The second polynomial need not preserve its degree.
3. Coprimality and the first degree equality make the padded
   resultant nonzero after specialization. Since the padded
   resultant commutes with this ring map, it was nonzero in
   B[g] before specialization.

The endpoint is `symbolic_diagonal_eliminant_ne_zero`. This
packet does not prove vanishing at a physical diagonal,
algebraicity, a valuation conclusion or a stage bound.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" \
      --library-root "$MAIN/.lake/packages" --lean "$LEAN" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" \
      --library-root "$MAIN/.lake/packages" --lean "$LEAN" --output "$FRESH"

Supply additional verified overlays in priority order if needed.
The replay verifies the existing ancestor tree at the pinned
public commit and exact stock inputs, then rebuilds all four
proof leaves and the nine-declaration standard-only audit.
It stores no duplicate ancestor manifest, coefficient table
or expanded resultant. All new files use stock Lean 4.36.0
defaults and 30 seconds / 3 GiB per source.
