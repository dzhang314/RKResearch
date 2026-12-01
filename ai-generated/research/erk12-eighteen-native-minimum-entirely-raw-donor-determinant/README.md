# Exact three-donor determinant and original column cancellation

The three columns are the scalar primitives of
X^(k+1)(X-x)(X-y), for k=0,1,2, with respective
denominator-clearing factors 12,60,60. At x,y,z the determinant
of the cleared primitive table is exactly

    60 x^3 y^3 z^2 (x-y)^3 (x-z)^2 (y-z)^2.

The native scalar identity is checked over any commutative
ring and does not import or assume a tableau. The independent
Python replay integrates the polynomials exactly over the
integers, builds the table, and checks all coefficients.
It uses only the Python standard library.

For the original physical row payments, assume a strict
characteristic-zero field tableau, completely raw F6, a
living row, and that every prior living clock at this row is
zero, x, or y. The displayed three original inputs have the
same row advances after the mask on **internal original raw**
coordinates: they already evaluate to zero at physical
origin and all earlier living sites being masked out. Every
earlier raw tap is retained. No assumptions on later rows,
distinct clock ordering, or positivity are used in this
payment theorem.

This packet checks the exact scalar determinant and actual
raw column geometry. It does not yet assert a donor map rank,
a particular global chronological witness, or an exclusion.

## Rebuild

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Set LEAN_PATH for the exact existing public LivePrimitives
and MinimumInternalRawKernel objects and Mathlib.

```sh
sha256sum -c SHA256SUMS
python3 replay_raw_donor_primitive_det.py
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for m in ERK12RawDonorPrimitiveDeterminant \
    ERK12WidthEighteenMinimumEntireRawDonorColumns; do
  timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$m.olean" "$m.lean" || exit $?
done
```

Worker wall times 1.66 and 2.01 seconds. All printed axioms
are exactly `[propext, Classical.choice, Quot.sound]`.
The determinant source has a harmless tactic-sequence lint.
The independent integer determinant has twenty-two nonzero
coefficients of total degree fifteen.
