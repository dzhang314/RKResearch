# Exact opposite-opening degree of the original clean-source incidence

The same nonzero eliminant and its physical-root theorem are
unchanged. We now determine the second padded Sylvester size
without expanding the bivariate incidence.

With diagonal and first opening in any commutative coefficient
ring, the three literal calibration cell tables have
opposite-variable degree at most 3. Their constant shifts,
two-by-two bilinear terms, and signed deleted-column determinants
give the raw cofactor degree bound 18. Over a domain, if the
diagonal and first-opening rear guard are nonzero, the exact
common guard has opposite degree 6. The polynomial-quotient
primitive cofactors consequently have degree at most 12.
The previous incidence-row degree proof then gives degree at
most 252 for the actual omitted-row I₃.

For the symbolic coefficient domain ℤ[√2][g], the first-opening
guard is nonzero by the already verified finite section. A
small nonsquare check proves the coefficient ring is a domain.
At g=1 and U=559 modulo 1031, the last existing I₃ receipt digit
is 585 at degree 252, and the receipt equals the actual finite
polynomial. Thus the global upper degree is attained. The
previous determinant is exactly the padded resultant with
sizes 18 and 252.

This determines degree in the opposite variable, not degree
or order in g. No diagonal or opposite-ratio integrality,
valuation obstruction, or stage-count conclusion is added.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED_ELIMINANT" \
      --library-root "$MAIN/.lake/packages" --lean "$LEAN" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED_ELIMINANT" \
      --library-root "$MAIN/.lake/packages" --lean "$LEAN" --output "$FRESH"

The preceding eliminant packet is read at the pinned public
revision c2a5f0964ac2edf8bf4dc490c426ab3525e73a80.
Supply its verified object output; multiple ancestor overlays
are accepted. Only two new proof leaves and the eight-name
standard-only audit are rebuilt, with exact ancestor byte pins,
stock Lean 4.36.0 defaults and 30 seconds/3 GiB per file.
No previous coefficient table, source or audit is duplicated.
