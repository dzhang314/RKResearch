# Fixed-cap archive bilinear rows and raw clock cofactors (native)

Over any commutative ring, the prescribed-cap coefficient read
commutes with the original constant clock shift, two-by-two
determinant, bilinear polarization, four corner differences and
three-by-three Segre determinant, with the respective total degree
caps. Apply these identities to the actual leading archive mass,
clock and strict calibration cells: each has cap three and the three
literal bilinear rows have cap six.

The theorem `archive_raw_cofactors_top` therefore gives, for every
cofactor index, degree at most eighteen and its coefficient at
eighteen equal to `leadingArchivedRawClockCofactors`. It retains
the original column order zz, xz, zx, xx and signs +, -, +, -.
This is the raw cofactor, before any ratio guard cancellation.
No nonzero cofactor, domain, field or regularity premise is used.

This does not yet transfer any homogeneous deck, incidence row,
resultant boundary, valuation or stage-count claim. The exact
ten-name standard-only audit is AXIOMS.out.

The fresh three-source packet reuses the generic/signed/balanced
fixed-cap packets from public parent 6f96a4f4a1c0e5289c61d4a9691b8d200fdf3f53
without duplicating their sources or earlier coefficient tables.
Give replay the corresponding checked object families and the
original archive-fourth-cofactor closure, in priority order:

```sh
python -B replay.py --repo "$REPO" --library-root "$REPO/.lake/packages" \
  --lean "$LEAN" --ancestor "$VERIFIED_OBJECTS" \
  --output "$FRESH_EMPTY_OUTPUT"
```

Multiple --ancestor overlays are supported. Use --verify-only instead
of --output to validate the exact scope, source lock and object
bytes without launching Lean. Replay builds exactly three modules
serially with the stock Lean 4.36.0 executable, 30 seconds / 3 GiB
per module, and rejects any unexpected diagnostic or axiom output.
