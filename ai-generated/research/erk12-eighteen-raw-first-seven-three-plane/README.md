# The one later zero-weight stage in the ERK12 width-eighteen exact-eight case

If seven of the eight nonorigin zero-weight stages precede the first
stage with a nonzero weight and abscissa, this case imposes a further
constraint on the first two distinct nonzero abscissae with nonzero
weights. When the late zero-weight stage's coordinate vector is not a
pure grade-six defect, it lies strictly between those two stages, has
abscissa zero, and contributes directly to the second. The ratio of the
second abscissa to the first is (4/7).

Together with the [all-eight-before-first case](../erk12-eighteen-raw-first-eight-two-plane/README.md),
this excludes a positive raw-origin rank debit throughout the wholly raw
exact-eight chart. It does not exclude zero debit or improve a global
stage bound. This is written mathematics, not yet a Lean theorem.

See [the proof](PROOF.md). Recheck its polynomial and rational receipts
with Python and SymPy:

~~~sh
sha256sum -c SHA256SUMS
python3 -B RECORD.py | diff -u RECEIPT.txt -
~~~
