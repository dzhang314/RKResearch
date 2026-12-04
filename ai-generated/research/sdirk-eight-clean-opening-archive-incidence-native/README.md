# Homogeneous archived incidence minors for a clean source

At each of the first four nonsource sites, the three archived
incidence entries satisfy one common-scale identity:

    g^3 archiveRow_i = 36 beta(v) (g d_i)^4 r_i sigma_i scalarRow_i.

Here every homogeneous clock pair satisfies n_i=d_i c_i for the
literal site c_i, and both entries of the fifth pair are a common
multiple h of the actual fifth numerator and denominator. Then r_i
is 1 for the first three rows and (g d_3) h for the fourth; sigma_i
is the common nodal scale verified in the archive-nodal packet.
The fourth-row formula retains both fifth-pair entries as given.

The endpoint uses original HasOrder 8, the actual width-ten
nine-edge Frame, lower triangularity, all diagonal entries g,
strict g nonzero, beta(u)=0, source-only ordinary D2, opposite
beta(v) nonzero, and the clock/fifth pair equalities above. The
chosen 3-by-3 subdeterminant is zero after canceling only (g^3)^3.
No clock, nodal difference, row scale, fifth coordinate, cofactor,
calibration rank, or output weight is assumed nonzero. This packet
does not identify the fitted pairs with the archived cofactor
formulas or prove an exclusion at any valuation.

## Replay

Lean 4.36.0. Use the independently verified rear-bracket and
forward ancestor overlays (including their linked dependencies).
Both proof and axiom consumer are replayed fresh.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD"         --ancestor "$CLEAN_ARCHIVE_BRACKETS" --ancestor "$CLEAN_ARCHIVE_FORWARD"         --source-checkout "$MAIN/ai-generated/lean" --library-root "$MAIN/.lake/packages"         --lean "$LEAN" --output /tmp/fresh-clean-archive-incidence
