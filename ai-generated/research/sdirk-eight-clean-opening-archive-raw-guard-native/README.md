# Clean-opening SDIRK8 raw archive minors

The archive incidence minors can be written without division. First
establish a scaling law over any commutative ring. Scaling the four
trailing clock pairs and the fifth-pair data by h multiplies the two
nodal polynomials by h^4, the four incidence rows by powers (4,4,8,10),
and the determinants obtained by omitting those rows by powers
(22,22,18,16). These identities also hold for h=0. Scaling the forward
coefficients and epsilon by 2 multiplies the determinants by 8.

Over a characteristic-zero field, set h to the already established
nonzero ratio guard. The clean relation beta(u)=0 replaces the doubled
forward coefficients by [1+u,u-4,5-2u] and doubled epsilon by 2+4u.
This identifies the new raw polynomial minors as the old minors
multiplied by 8 times the corresponding power of h. Consequently
all four raw minors vanish for the original order-eight, lower
triangular, common-nonzero-diagonal tableau on the active width-ten
nine-edge frame, with clean opening, source-only ordinary D2, and
opposite beta nonzero. No cofactor is inverted. This packet does not
identify the raw coefficients with a separate archived polynomial,
assert a valuation, or exclude an additional branch.

## Replay

The public parent 85020f1105183cec4ff4c4ddd521c10bba1d3bc2 pins the
recursive imported sources, Lake locks, and replay engine. The
compact lock and three two-record audit hashes pin the exact
ancestor objects and checked declarations. Use a verified overlay
for the public parameter adapter and its archive dependencies;
repeat `--ancestor` for additional overlays in priority order.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" --lean "$LEAN" --verify-only
    python3 -B replay.py --repo "$MAIN" --ancestor "$VERIFIED" --lean "$LEAN" \
      --library-root "$MAIN/.lake/packages" --output /tmp/fresh-archive-raw-guard

The replay builds all seven new sources afresh and stops at the first
error, warning, nonstandard axiom, or resource limit.
