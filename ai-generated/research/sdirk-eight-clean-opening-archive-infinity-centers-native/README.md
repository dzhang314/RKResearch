# Actual three residue centers on the nonintegral-diagonal branch

This packet extends the unconditional opposite-opening membership theorem at the same oriented place over 1031, with first opening residue 559. It proves the actual normalized reciprocal clock polynomial identity at reciprocal zero

    S∞(0,559,V)=912 V^12 (V−1)^3 (2V−1)^3

over F1031 by 19 exact scalar computations, verified polynomial degree cap 18 and an injective grid; naturality maps this identity into every residue extension. A root has residue 0, 1, or 1/2.

The original-tableau endpoint `actual_archive_infinity_centers` retains the original Frame, HasOrder 8, lower triangular, common nonzero diagonal, clean first opening, source-only defect, opposite beta nonzero, and designated valuation subring, field residue map, actual first-opening lift and orientation hypotheses. On the branch g outside that valuation subring, it yields the exact relation u²=1+2u in the valuation subring and integral x,V with x=1/g, residue x=0, V the actual opposite opening, the original normalized clock equation S∞(x,u,V)=0 in the valuation subring, and the three residue-center alternatives. It does not assert V equals one of those centers.

The separately reusable `ratio_mem_of_weighted_center` proves that y/x is integral in a valuation subring if y has zero residue and the exact weighted equation `Σ_{i=0}^m x^{m−i} y^i a_i + y^{m+1}higher = 0` holds, with the coefficient a_m having nonzero residue. No completeness, discreteness or chosen value-group normalization is assumed.

The independent exact Python calculation reads the original 19 pinned integer tensor rows and checks the 90 mixed coefficients below the three weighted initial blocks vanish already over Z[u]/(u²−2u−1). It also prints the exact residue initial blocks and derivative Bézout coefficients. **Those actual mixed coefficient/initial-block and squarefreeness checks are arithmetic only, not yet native consequences for the original tableau.** In particular this packet does not prove integral centered ratios for the original tableau, exclude the nonintegral diagonal branch, prove diagonal integrality, or close a stage lower bound.

## Replay

Replay the pinned unconditional opposite-opening membership ancestor packet independently; use its fresh overlay here:

    python3 -B replay.py --repo REPO --infinity-packet INF_PACKET \
      --infinity-ancestor INF_BUILD --lean LEAN4_36 \
      --library-root REPO/.lake/packages --output EMPTY_OUT

The verify-only flag (without --output) checks exact manifest and stock pins, reruns the mixed coefficient arithmetic from the historical Git blobs, and verifies exact 10805-object ingress. Cold replay uses the public pinned serial builder, 30 seconds/3 GiB per source, first diagnostic stop, with all 20 new artifacts and exact eight-name standard-only audit pinned. No earlier sources, ancestor manifest, or coefficient input tensor is recopied.
