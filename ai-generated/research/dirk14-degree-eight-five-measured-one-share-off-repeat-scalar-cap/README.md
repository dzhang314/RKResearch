# No scalar attachment at the reflected \(r=2s,\ y=4s\) overlap inlet

This is a finite **scalar-only** obstruction for the exact
five measured labels of the
[asymmetric old Jacobi bank](../dirk14-degree-eight-five-measured-supported-old/README.md).
For each of its four proper old labels \(s\), we test a
particular causal candidate shape: one share at \(s\),
an off repeat at \(r=2s\), a numerical new origin \(0\),
one actual off proper label \(y=4s\), and two as yet
unnamed proper off labels. Only the five measured old
sites carry old output weights. The shape **cannot**
carry the ordinary degree-thirteen scalar rule.
No conclusion about other old clock sets or the
necessity of this causal shape is needed for this
finite test.

Let \(B\) be the monic hull of the five actual old
measured \(X\)-labels. Let \(Q\) be the monic quadratic
hull of the two additional labels; the test even
allows arbitrary coefficients in that quadratic.
The polynomial
\[
                      B(X)X(X-2s)(X-4s)Q(X)
\]
vanishes on every weighted numerical slot, including
both physical copies of the \(2s\) group and the
shared \(s\). Each of its \(X^j\) multiples
\(0\le j\le3\) has degree at most thirteen, so the
true scalar quadrature requires its integral to
vanish. These are the four original scalar moments;
no normalized reverse row or sign on a physical
weight is assumed.

Write
\(a_k=\int_0^1 X^k B(X)X(X-2s)(X-4s)\,dX\).
For \(Q(X)=X^2+pX+q\), actual degree thirteen then
requires the coefficient vector \((q,p,1)\) in
the kernel of the four rows
\((a_j,a_{j+1},a_{j+2})\), \(0\le j\le3\).
The independently replayed strict determinants
of the first three rows, in increasing old proper
share order, are

| Proper old share (approx.) | Strict first-three determinant interval |
| --- | --- |
| \(0.129163147794\) | \((4.91,4.93)\cdot10^{-18}\) |
| \(0.373198903364\) | \((1.11,1.13)\cdot10^{-17}\) |
| \(0.654016184850\) | \((1.06,1.08)\cdot10^{-16}\) |
| \(0.886801553278\) | \((4.82,4.84)\cdot10^{-16}\) |

The replay also computes all other three-row minors
from the same four exact moment rows; they are all
strictly nonzero. It byte-pins and runs the old
geometric source before using its guarded old
labels, and checks that the prescribed new proper
labels \(2s,4s\) and numerical origin are distinct
from the old values and from one another. Hence
there is no monic quadratic solving the original
four moments in any of these four cases, regardless
of whatever weights a later stage solve might use.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
