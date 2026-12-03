# A live real five-off scalar attachment to the asymmetric old hull

For the
[fixed exact five-measured old bank](../dirk14-degree-eight-five-measured-supported-old/README.md)
and its
[signed affine scalar pencil](../dirk14-degree-eight-five-measured-scalar-off-count/README.md),
set \(\eta=-5093/2000\). The exact monic polynomial
\(Q_5=U+\eta V\) has five distinct real roots,
strictly between \(0\) and \(1\), with none on
the actual old measured hull. Rational outward
bisection isolates them in the following disjoint
starting intervals:
\[
 (0.025,0.026),\quad(0.308,0.310),\quad
 (0.464,0.465),\quad(0.766,0.768),\quad(0.980,0.982).
\]
Existence is real IVT at strictly opposite outward
endpoint signs, and uniqueness follows because there
are already five disjoint roots of a degree-five
polynomial. The replay then narrows each interval
by forty guarded rational bisections. All ten
distinct site separations exceed \(0.018\).

The signed cardinal rule on the five old nodes and
these five roots is exact through degree thirteen:
divide every such test by \(BQ_5\); the four paid
moments of this polynomial kill the quotient, and
the degree-at-most-nine remainder is exact by
cardinality. Write \(L_i(X)\) for the cardinal
polynomial at a numerical site. The replay
independently bounds each integrated mass
\(\int_0^1 L_i\), proving all ten absolute values
exceed \(0.005\); exactly two are negative, both
on old sites. No physical splitting or row
compatibility is asserted. This is a genuine
scalar-only fixture with no order or width claim;
in particular the presence of five live off
numerics is not itself a causal attachment.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
