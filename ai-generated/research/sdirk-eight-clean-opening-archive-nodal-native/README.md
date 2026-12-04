# Homogeneous signed nodal pair with a common scale

Choose any homogeneous pairs (n_j,d_j) for the first six actual
nonsource clocks, requiring only n_j=d_j c_j. A zero pair is allowed;
none of these identities requires dividing its second coordinate.

After the same marked prefix and an arbitrary affine suffix, the
integer signed word and the paid scalar word differ by the product
of the prefix denominators and the known common powers of g. For
i=1,...,4 define the two archived nodal entries e_i,f_i by the
homogeneous marked words, with the actual factors g d_i and
n_i d_6-d_i n_6. Both entries obey

    g^3 (e_i,f_i) = 40320 d_i B_i (E'_i,O'_i),

where B_i is the product of the other five denominators and E'_i,O'_i
are the checked paid scalar inputs to the incidence matrix at the
literal actual clocks. This keeps zero denominators, clock collisions,
and every common factor. The last transport is scalar: it does not
use order or calibration beyond its input clock-pair relations and
strict g nonzero. The previous physical necessity theorem supplies
the actual Runge--Kutta hypotheses only when using it.

This packet does not yet identify the final archived be/ze and forward
row factors, earn the specific cofactor/middle clock-pair values, or
specialize any equation to a valuation place.

## Replay

Lean 4.36.0. Reuse the source-hash-checked P31 cold and clean-opening
ancestor objects from both the scalar row chain and the archive-head
packet. The two new native builds and exact two-declaration standard
axiom receipt are fresh.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD" --ancestor "$CLEAN_SUPPORT"         --ancestor "$CLEAN_QUADRATIC" --ancestor "$CLEAN_SIGNED"         --ancestor "$CLEAN_FORWARD" --ancestor "$CLEAN_FOUR"         --ancestor "$CLEAN_SIGNED_WORDS" --ancestor "$CLEAN_NODAL"         --ancestor "$CLEAN_SCALAR" --ancestor "$CLEAN_ARCHIVE_HEAD"         --source-checkout "$MAIN/ai-generated/lean" --library-root "$MAIN/.lake/packages"         --lean "$LEAN" --output /tmp/fresh-clean-archive-nodal
