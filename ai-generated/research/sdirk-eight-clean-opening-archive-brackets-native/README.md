# Homogeneous archive rear-bracket identities

The two archived rear brackets use the literal signed quadratic and
cubic coefficient lists. Put q=g*d_i and y=d_i-n_i; the input
clock relation y=q Y_i is retained even when q=0. Let m e_i=sigma E'_i
and m f_i=sigma O'_i be the two verified common nodal scalings. Then

    m be_i = (6 beta(v) q sigma) [k O'_i-D(Y_i) E'_i],
    m ze_i = (6 beta(v) q^3 sigma) [T(Y_i) O'_i-P(Y_i) E'_i].

The proof uses the explicit opposite factor beta(v) nonzero for
D, and the original specialization uses strict g nonzero to define
Y_i. It does not invert a clock coordinate, nodal product, individual
weight, or row scale. The archived coefficient expressions themselves
are defined over commutative rings. No fourth-row, cofactor, or
valuation statement is included.

## Replay

Lean 4.36.0. Reuse P31 and the independently rebuilt clean-opening
ancestors for both the scalar and archive sides. The two new sources
and exact two-declaration audit are replayed fresh.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD" --ancestor "$CLEAN_SUPPORT"         --ancestor "$CLEAN_QUADRATIC" --ancestor "$CLEAN_SIGNED"         --ancestor "$CLEAN_FORWARD" --ancestor "$CLEAN_FOUR"         --ancestor "$CLEAN_SIGNED_WORDS" --ancestor "$CLEAN_NODAL"         --ancestor "$CLEAN_SCALAR" --ancestor "$CLEAN_ARCHIVE_HEAD"         --ancestor "$CLEAN_ARCHIVE_NODAL" --source-checkout "$MAIN/ai-generated/lean"         --library-root "$MAIN/.lake/packages" --lean "$LEAN" --output /tmp/fresh-clean-archive-brackets
