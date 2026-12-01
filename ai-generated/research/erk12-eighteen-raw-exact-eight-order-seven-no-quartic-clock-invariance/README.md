# The exact-eight ERK12 prefix has no clock-invariant quartic space

In the real wholly raw exact-eight width-eighteen ERK12 case, the
[normalized nine-stage order-seven prefix](../erk12-eighteen-raw-exact-eight-order-seven-upgrade/README.md)
cannot have a quartic tree space invariant under the diagonal matrix of
its abscissae. As its quadratic defect is supported at a single
abscissa, the normalized weights must annihilate it componentwise.
Together with the earlier cubic visibility result, the remaining case
has a nonzero componentwise normalized weight times the advance of the
quadratic defect. No conclusion about the original output weights follows.

The [written proof](PROOF.md) uses a scalar functional on the actual
sixth-grade quotient and the reflected adjoint equations. Its exact
polynomial identities can be checked with Python and SymPy:

~~~sh
sha256sum -c SHA256SUMS
python3 -B RECORD.py | diff -u RECORD.txt -
~~~

No unrestricted stage bound changes; the proof is not yet formalized end
to end in Lean.
