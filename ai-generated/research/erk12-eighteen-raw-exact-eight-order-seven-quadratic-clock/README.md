# A single quadratic-defect abscissa in the order-seven ERK12 prefix

In the real wholly raw exact-eight case of width-eighteen ERK12, the
[normalized order-seven prefix](../erk12-eighteen-raw-exact-eight-order-seven-upgrade/README.md)
has nine stages. Its nonzero quadratic-defect vector is supported at a
single numerical abscissa. The proof separates ordinary normalized
weights from the original order-12 output weights and accounts for exact
cancellation among repeated-stage weights.

See the [written proof](PROOF.md). To check its exact polynomial and
quadrature arithmetic with Python and SymPy:

~~~sh
sha256sum -c SHA256SUMS
python3 -B RECORD.py | diff -u RECORD.txt -
~~~

The single-defect-abscissa case remains open; no global stage bound
changes. This is not yet a Lean theorem.
