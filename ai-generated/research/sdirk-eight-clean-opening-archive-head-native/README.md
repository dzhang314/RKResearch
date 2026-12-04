# Homogeneous clock words and signed factorial head

Over any commutative ring, the integer word calculation for
a prefix of marks d_i X-n_i equals that for the corresponding
affine marks X-c_i times the product of the d_i, whenever
n_i=d_i c_i. The suffix and initial factorial degree are arbitrary.
No factor needs to be nonzero.

The signed end read is obtained by the two literal reflected
tails with their signed accelerator coefficients. In the
divided-monomial basis its three exact coefficients are

    2 g^2 v^2 (v-1), -2 g v (2v-1)(v-2), 2 (v-1)^2 (v-2).

The direct proof uses two consecutive factorial moment identities
rather than building a coefficient matrix. With a prefix of at most
five slots in the original characteristic-zero field, multiplying
this integer word by g^3 gives 80640 times the previously used
paid signed-profile value, with no division. This identifies the
head and its scalar normalization; it does not yet identify the
archived four homogeneous rows or their calibration/valuation proof.

## Replay

Lean 4.36.0. Reuse the source-pinned P31 cold objects and the
independently rebuilt clean support, quadratic-hop, signed and
signed-word packets. Build the three fresh modules and compare
the exact three-declaration audit.

    sha256sum -c SHA256SUMS
    python3 -B replay.py --ancestor "$P31_COLD" --ancestor "$CLEAN_SUPPORT"         --ancestor "$CLEAN_QUADRATIC" --ancestor "$CLEAN_SIGNED"         --ancestor "$CLEAN_SIGNED_WORDS" --source-checkout "$MAIN/ai-generated/lean"         --library-root "$MAIN/.lake/packages" --lean "$LEAN" --output /tmp/fresh-clean-archive-head
