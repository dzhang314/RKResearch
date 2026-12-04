# Scalar incidence minors at the actual physical clocks

On the original width-ten, order-eight, strict diagonal, nine-edge
frame, assume beta(u)=0, only the literal source has nonzero ordinary
quadratic defect, and beta(v) is nonzero on the signed end. Under
these separate premises every three-by-three minor of the four
scalar incidence rows vanishes.

The two signed brackets in each row use only ordinary clock products
and paid signed scalar rooted-word values. Both components are
exactly g^6 Delta_i times the previously verified genuine signed
accelerator and follower entries. Row multiplication remains valid
even if that product is zero. There is no cancellation of any
physical clock difference, individual weight, fifth numerator or
midstage determinant. The actual stage clocks are retained as scalars;
no identification with the archived calibrated polynomial coefficients
or valuation proof is asserted here.

## Replay

Lean 4.36.0. Reuse the source-pinned P31 cold objects and the
independently rebuilt earlier clean-opening objects. Build both
new modules fresh and compare the three-declaration exact audit.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD" --ancestor "$CLEAN_SUPPORT"         --ancestor "$CLEAN_QUADRATIC" --ancestor "$CLEAN_SIGNED"         --ancestor "$CLEAN_FORWARD" --ancestor "$CLEAN_FOUR"         --ancestor "$CLEAN_SIGNED_WORDS" --ancestor "$CLEAN_NODAL"         --source-checkout "$MAIN/ai-generated/lean" --library-root "$MAIN/.lake/packages"         --lean "$LEAN" --output /tmp/fresh-clean-scalar-rows
