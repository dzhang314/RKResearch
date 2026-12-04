# Every individual output weight is nonzero in the all-dirty width-ten chart

The native endpoint `actual_output_weights_ne_of_all_dirty` takes a characteristic-zero field, a tableau satisfying the ordinary order-eight conditions, at most ten stages, lower triangularity, a nonzero entry at every diagonal position, and a nonzero actual quadratic defect at every stage. It proves \(b_i\ne0\) at every stage.

The hypothesis is lower triangularity **and** a nonzero diagonal at each stage, not general matrix invertibility. The diagonal entries may differ. No dependency path, prior support condition, defect scale, positivity, or assumption about repeated clocks is used. The strict SDIRK analogue is a separate immediate corollary. This is an individual coefficient theorem, not an exclusion of any larger chart or a change in a stage bound.

The [argument](WEIGHT-ARGUMENT.md) uses the already checked distinct physical clock–defect pairs and the two actual Legendre trace relations. A determinant of divided differences vanishes at every other pair. The weighted grade of the determinant is at most six, and the order conditions fix its elementary weight to a nonzero scalar. No existence of roots, finite-field specialization, or Jacobian transversality is used.

## Independent replay

```sh
python3 -Bu replay.py --ancestor VERIFIED_CANONICAL_PAIR_OVERLAY \
  --source-checkout PATH_TO_RKResearch/ai-generated/lean \
  --library-root PATH_TO_LAKE_PACKAGES --lean PATH_TO_LEAN_4_36 \
  --output ABSENT_OVERLAY
```

The supplied ancestor must include the canonically built `SDIRK8LegendreDistinctPairs` module at the pinned source hash, with the verified public ancestors and Mathlib cache. The two direct source hashes, complete order of new files, and exact eight-declaration axiom receipt are included. Stage bounds, other branches of the scale classification, and different Lean releases are not asserted by this packet.
