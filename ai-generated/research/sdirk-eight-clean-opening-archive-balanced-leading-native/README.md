# Fixed-cap arithmetic and balanced archive cell coefficient reads (native)

The recorded Lean 4.36.0 sources work over any commutative coefficient
ring. `PolynomialCapRead.AtCap p d a` means `natDegree p <= d` and
`coeff p d = a`, even when the top coefficient vanishes. Its
compositional rules cover constants, addition, subtraction, products,
powers, zero contributions at a strictly wider cap, and coefficient
maps.

The balanced word theorem uses the previously proved literal divided
head and the signed-flow fixed-cap theorem at the three head indices.
It gives the bound and coefficient at the sum of the paid mark caps
plus three. A cap-zero homogeneous affine letter lift then gives the
actual raw and reflected archive cells, for every constant clock word,
at cap three. In particular this reads all three literal calibration
tables (mass, clock, strict). No division, domain, or regularity
assumptions are introduced.

The determinant/corresponding raw cofactor, row incidence, elimination,
valuation, and stage-exclusion conclusions are intentionally not part
of this packet. AXIOMS.out records exactly seven named standard-only
audits.

The three fresh modules reuse the two published fixed-cap flow packets
pinned at parent 4e1a5574ac4d949d55181b82f044b10ba327a894. Neither their
sources nor any older certificates are copied. Give the replay their
independently checked object families and the actual ArchiveCells
dependency closure in priority order:

```sh
python -B replay.py --repo "$REPO" --library-root "$REPO/.lake/packages" \
  --lean "$LEAN" --ancestor "$VERIFIED_OBJECTS" \
  --output "$FRESH_EMPTY_OUTPUT"
```

Multiple --ancestor overlays are supported. Use --verify-only instead
of --output for exact input checking without launching Lean. Each fresh
module is built serially with the 30-second / 3-GiB hard cap and
diagnostic rejection, and all output and audit pins are checked.
