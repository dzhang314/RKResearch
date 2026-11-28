# Five further projective obstructions to the rational outer split

Use the [regular moving origin-root split-q chart](README.md).
The second clock has an excluded residue: \(f\equiv14\pmod{17}\).
Thus the entire rational choice \(f=-3\) is impossible in this
chart, without restricting the height or denominator of \(c\).
Four more finite first-clock residues fail:

| Fixed clock | Prime | Excluded residue | Projective fibres on the other clock |
|---|---:|---:|---:|
| \(f\) | 17 | 14 | 18 |
| \(c\) | 53 | 38 | 54 |
| \(c\) | 89 | 86 | 90 |
| \(c\) | 127 | 94 | 128 |
| \(c\) | 131 | 34 | 132 |

For every listed fibre the three outer moment rows have rank three,
and their kernel line is represented by a genuine cubic that fails
to split. The split test permits repeated roots and roots at infinity.
In particular, this does not require the rational tail clocks
\(g,h,R\) to be integral at the test prime.

## A pole of the first clock

The standard finite-clock moment rows are formed from
\(JM,(y-f)M,(y-f)H\), where \(M=y^2(y-c)^2\),
\(H=y(y-c)(A+By)\), \(A=c(c-1)\), and
\(B=c(210c^3-336c^2+168c-29)+2\). In the chart where
\(c\) has a pole, first replace \(H\) in the last row by
\[
 H+(B/c)M=(B/c)y^4-By^3+Ay^2-cAy.
\]
Multiply the first two rows by \(c^{-2}\) and the amended last
row by \(c^{-4}\). These are valid row operations over the local
fraction field. In the parameter \(1/c\) the resulting rows
have integral coefficients. Their limiting row polynomials at a
pole are \(y^3/3,(y-f)y^2,-210(y-f)y^3\).
The last scalar factor is a unit at 17. If the swept clock is
\(f\), use its primitive homogeneous pair \((F_N,F_D)\) and
replace \(y-f\) by \(F_Dy-F_N\); at a pole of \(f\) this reduces to
a nonzero constant. Thus both sweeps retain every projective fibre
claimed in the table.

A split rational cubic can be represented by a product of three
primitive integral binary linear factors. Its reduction is not zero
because the residual polynomial ring is a domain, and remains a
product of three projective linear factors. The finite moment rows
must therefore admit a nonzero split kernel vector. The checked
rank and nonsplitting rule that out in the stated fibres.

## Replay and scope

Run **python3 -B verify_extra.py | diff -u extra-residues.txt -**.
The Python replay uses exact row reduction and all unordered
projective root triples. The
[portable Lean computation](../../lean/RKCert/ReviewedNative/ERK10MovingOuterExtraCore.lean)
independently constructs the moment rows and their signed minors
and tests for a linear factor with split quadratic quotient. The
field transfer and the rank proof from a nonzero maximal minor are
the mathematical argument above. This is not an exclusion of the
general rational chart or a new numerical stage bound.
