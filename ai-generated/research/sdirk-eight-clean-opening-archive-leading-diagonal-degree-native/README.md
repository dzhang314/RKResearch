# Diagonal degree of the actual opposite-leading raw incidence (native)

Now hold the first opening fixed and vary the diagonal in the
actual coefficient reader already proved at opposite cap348.
One strict hop costs one diagonal degree. The leading mass/clock
calibration cell caps are six, and leading strict cells have
cap seven. A uniform bilinear determinant bound gives all four
raw cofactor leading polynomials diagonal cap42.

More generally, with supplied cofactor diagonal cap d, the
middle pair caps are d+13 (mass/clock cell times shifted strict
cell, or vice versa), and the six clock-pair labels are
1,1,d,d+13,d+13,d. The first three E/O read caps are 4d+31.
The homogeneous rear brackets and ordinary forward cubic give
row caps 4d+39,4d+39,8d+35. Thus the actual leading incidence
with supplied cofactors has diagonal degree at most 16d+113.
The literal raw leading incidence follows with d=42, cap785.
All statements hold over every commutative ring; cancellation
may lower the actual degree.

This pays a native degree bound strictly below the selected
residue characteristic 1031. It does not yet match any finite
coefficient receipt, claim a sharper actual degree, or assert
coprimality, valuation, or stage exclusion. AXIOMS.out is the
exact ten-name standard-only audit.

The four fresh modules reuse the earlier fixed-cap theorem chain
and its public I3 cap348/naturality at parent
c43c14dd729b4d2b5fb4852214e6e8a235132b4a. No ancestor tables
or sources are copied:

```sh
python -B replay.py --repo "$REPO" --library-root "$REPO/.lake/packages" \
  --lean "$LEAN" --ancestor "$VERIFIED_OBJECTS" \
  --output "$FRESH_EMPTY_OUTPUT"
```

Multiple --ancestor overlays are supported. --verify-only checks
the exact source/lock and object bytes without compiling. The
serial stock Lean 4.36.0 fresh builds enforce 30s/3GiB each with
strict diagnostic and audit rejection.
