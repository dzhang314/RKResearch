# Actual raw omitted-index-3 determinant at opposite cap 348 (native)

The calculation works over every commutative coefficient ring.
The literal omitted-row index 3 of archiveCleanPolynomialMinor
reads exactly the three ordinary rows, hence may use the existing
supplied-cofactor incidence function with the raw four cofactors.
The fifth clock pair is never read.

The three ordinary row caps are 92,92,164, with explicit coefficient
readers from the preceding native packet. The signed three-by-three
determinant at their sum 348 has therefore the precise coefficient
`leadingArchiveRawI3`. This is the literal raw polynomial, before
dividing by any ratio guard. The old ring-map lemmas on the primitive
supplied-cofactor incidence and on the raw cofactor map give
naturality for the raw polynomial and its prescribed coefficient.
In particular evaluating the diagonal polynomial
`leadingArchiveRawI3 X (C u)` gives the actual scalar leading reader.

Neither the nonzero coefficient in any specific field, its diagonal
degree, the finite arithmetic identity, nor a valuation/stage-exclusion
conclusion is asserted here. AXIOMS.out records exactly seven named
standard-only audit declarations.

The two fresh proof modules reuse the checked fixed-cap sources
at public parent 5d270d3c9947f549cca3fc55a63da46a6c3de1bd.
No old coefficient tables or ancestor sources are copied.

```sh
python -B replay.py --repo "$REPO" --library-root "$REPO/.lake/packages" \
  --lean "$LEAN" --ancestor "$VERIFIED_OBJECTS" \
  --output "$FRESH_EMPTY_OUTPUT"
```

Multiple --ancestor overlays are supported; --verify-only validates
exact source/lock and object bytes without compilation. Fresh serial
Lean 4.36.0 builds use hard 30s/3GiB per source and reject unexpected
diagnostics and axiom output.
