# Collision-safe nodal reads of the actual signed feature pair

Take the original order-eight strict diagonal nine-edge frame and
assume only that the ordinary quadratic defect is supported at the
literal source (no opening-factor or middle-rank premise). The
normalized signed accelerator E is supported on rows 1,...,6 and
its first normalized signed follower O on rows 1,...,5.

At each physical row i=1,...,4 let P exclude i from the first five
nonsource clock factors, and let Delta be P(c_i) times c_i-c_6.
The signed dot products select the literal coordinates:

    g^5 Delta E_i = 2 times the scalar signed reading with five clock factors,
    g^6 Delta O_i = 2(c_i-c_6) times the reading with four factors and one strict hop.

Every other eligible physical term vanishes by its own factor.
If a different site has the target clock as well, the same formulas
hold with zero product; no clock difference is inverted. This packet
does not identify the separately published archived homogeneous
polynomials or assert any branch exclusion.

## Replay

Lean 4.36.0. Reuse the source-pinned P31 cold objects and the
independently rebuilt earlier clean-opening objects. Build both
new modules fresh and compare the two-declaration exact audit.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD" --ancestor "$CLEAN_SUPPORT"         --ancestor "$CLEAN_QUADRATIC" --ancestor "$CLEAN_SIGNED"         --ancestor "$CLEAN_FORWARD" --ancestor "$CLEAN_FOUR"         --ancestor "$CLEAN_SIGNED_WORDS" --source-checkout "$MAIN/ai-generated/lean"         --library-root "$MAIN/.lake/packages" --lean "$LEAN" --output /tmp/fresh-clean-nodal
