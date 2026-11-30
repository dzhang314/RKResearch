# A full-grade-eleven rank obstruction to preserving the compressed profiles

This is separate from the
[exact noncausal compression](../dirk14-weighted-repeat-compression/README.md).
It rules out a causal order-fourteen repair that preserves
its original physical elementary stage profiles through
size eleven. It does not rule out a different construction
that changes those profiles.

## Unrestricted actual rank test

For any real \(n\)-stage RK tableau let \(V_m\) be the raw
linear span of all actual rooted stage profiles through
size \(m\), and \(X=1-A1\). Suppose ordinary order is at
least fourteen. For \(j=1,2\), and every true rooted
input \(v_\tau\) of size at most eleven, the two tree
comparisons obtained by adding a unary and clock leaves give
\[
            b^\top X^j A v_\tau
              =(j+1)^{-1} b^\top X^{j+1}v_\tau .
\]
The total order is at most \(11+j+1\le14\). Reflected
clock multiplication is a linear combination of ordinary
clock leaves, and the exact scalar values on the two sides
agree by integration by parts. If \(V_{11}=\mathbb R^n\),
these become raw equalities on all vectors.

For a lower-triangular \(A\) the reversed raw transpose is
lower triangular. Let \(i\) be the first reversed physical
entry with \(b_iX_i\ne0\); it exists since exact scalar
order two gives \(\sum b_i X_i=1/2\).
Before it all \(bX\) and \(bX^2\) entries vanish.
The two raw equations on the \(i\)-th coordinate require
its diagonal to be both \(X_i/2\) and \(X_i/3\), impossible.
Thus a real order-fourteen DIRK must have
\(\dim V_{11}<n\), without any simplifying assumption,
weight sign, or distinctness restriction.

## Actual certified rank

Take the literal compressed matrix obtained by keeping
original zero-based row 17. A word in the operators
\(A_*\) and \(C=\operatorname{diag}(c_*)\) on the
constant leaf vector is a literal elementary profile:
\(A_*\) adds a unary root and \(C\) appends one leaf
to the existing root. Both cost exactly one grade.
The twenty fixed words in the replay have length at
most ten. Evaluating their twenty raw entries at the
certified algebraic box gives a square determinant
strictly separated from zero by outward Arb arithmetic.
No step infers a zero equality from an enclosure, or
takes numerical estimated rank as proof. The alternative
merged placement permutes these same vectors.

Therefore any order-fourteen causal repair must change
some original actual stage profile of size at most eleven,
even if it also changes the output weights. Keeping these
twenty specific profiles would already preserve the
obstruction. Changes confined to larger-size profiles or
weights cannot repair the one upper edge. No unrestricted
width-20 DIRK bound follows.

Run with SymPy and python-flint:

    python3 -B replay.py
