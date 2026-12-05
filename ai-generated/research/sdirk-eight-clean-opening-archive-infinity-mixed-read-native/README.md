# Exact centered mixed coefficient read of the original reciprocal clock

Let (S∞(x,u,V)) be the normalized reciprocal clock from the exact original tensor. Its diagonal cap is 42 and its sum/product triangle cap is 18. For arbitrary commutative rings and integers c,D, this packet constructs the actual centered polynomial (P_{u,c,D}(X,Y)) with outer indeterminate X and coefficient indeterminate Y, such that

    P_{u,c,D}(x,D V-c) = D^18 S∞(x,u,V).

The scale uses exactly (D^{18-i-k}) in original sum/product cell (i,k), including for D=0. No inverse or unit premise occurs in this identity.

The reusable affine coefficient-list evaluator uses the original Horner evaluation of ascending lists. A direct reciprocal slice reads original diagonal index (42-r), rather than expanding the reversed polynomial. The theorem `archive_infinity_mixed_coeff` identifies coefficient (r,j), for r≤42, with coefficient j of the resulting affine list. `archive_infinity_center_eval` establishes the displayed physical evaluation identity; `archive_infinity_mixed_coeff_map` establishes its coefficient naturality for every ring homomorphism.

These are structural polynomial equalities only. The prior center packet contains independent exact arithmetic for the 90 lower mixed coefficients and initial blocks, but those zeros, squarefree initial forms, integral ratios, and nonintegral-diagonal exclusion have **not** been derived from this reader yet.

## Replay

Use the fresh independently replayed actual Centers packet:

    python3 -B replay.py --repo REPO --centers-packet CENTER_PACKET \
      --centers-ancestor CENTER_BUILD --lean LEAN4_36 \
      --library-root REPO/.lake/packages --output EMPTY_OUT

The verify-only flag checks exact 10825-object ingress, parent manifest and all source/stock pins. The replay uses the public pinned serial 30s/3GiB per source checker, first diagnostic stop, all 20 output artifact hashes and exact seven-name standard-only audit. No numeric tables or historic source/ancestor manifests are copied.
