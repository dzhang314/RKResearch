# Checked second-order transport for the original center-2 tableau

At the already oriented center-2 place, in the same compatible valued extension as the cubic lift, the actual raw gate gives a quadratic path agreeing with the original diagonal modulo the cube of the small parameter V−2. The separate deck lemma constructs the required scaled pair witnesses by dividing only the formal polynomial pairs by the formal parameter and using exact divisibility on the original values. It does not invert V−2 in the valuation ring.

This does not compute the normalized determinant's constant and linear terms. The punctured center-2 exclusion is still open in Lean.

From `ai-generated/lean`, on Lean 4.36.0:

```sh
lake build RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2GateHasseAudit
lake build RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2DeckTransportAudit
```

The canonical builds passed all 12 declarations using only standard axioms.
