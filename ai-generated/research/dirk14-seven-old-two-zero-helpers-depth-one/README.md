# Exact order nine and the full next-child primitive lane with two zero helpers

Keep the same literal old bank, two first-forward zero-mass
helpers, active scalar sites and signed output weights as the
[order-eight fixture](../dirk14-seven-old-two-zero-mass-first-helpers/README.md).
Vary only actual triangular late taps that preserve the
three size-six restores and the raw identity \(D_0=0\).
This produces an exact real **20-stage DIRK of ordinary
order nine**, and pays **every** rooted condition through
order fourteen with largest root child of size at most seven.
It does not give order fourteen or tighten that width bound.

Let \(N\) be the original forward late matrix.
The actual grade-seven residual space \(Z_7\), including the
**nonzero** original unweighted helper profile discrepancies,
has rank seven. It is unchanged under all variations below:
for all children through size five the scalar restores are
automatic; size-six profiles give the fixed three modes;
the two helper rows are untouched, while all active later
rows are kept pure through size seven.

## All permitted causal linear motions at fixed restore and raw D0

Number the thirteen forward late rows starting at zero.
In the first three donor positions the three-mode matrix
is invertible; the first two are the exact zero-mass helpers.
For each column \(l\ge3\), define a literal donor vector
\(E_l\) with unit entry at \(l\), zero at other
positions \(\ge3\), and its unique three initial
entries that annihilate the restore modes. This formula
does not divide by any helper weight.

For any row \(i\ge3\), every change preserving restoration
is uniquely a linear combination of the available
\(E_l\), \(3\le l\le i\). Require the weighted column
sum changes to vanish, preserving \(D_0\). For each
\(3\le l<i\le12\), place a true weighted amplitude
\(\mu_{il}\) in row \(i\) and its negative in row
\(l\), multiplying the same \(E_l\) in both rows.
These are the complete **45** independent raw perturbations
within the indicated fixed-geometry and fixed-helper chart.
Any divide by a row weight is at a live active row
\(i\) or \(l\), not at either zero-mass stage.

Writing \(X_i=1-c_i\), the exact raw effect on
\(D_j=N^T(b_L X^j)-b_L X^{j+1}/(j+1)\) is
\[
            \sum_{i>l\ge3}
               \mu_{il}(X_i^j-X_l^j)E_l .
\]
Use the actual seven-dimensional \(Z_7\) from all
85 original size-at-most-seven stage vectors.
Solving \(D_j\perp Z_7\) for each \(1\le j\le6\)
is a finite linear problem over the real quadratic
field. The rational matrices obtained by replacing a
field coordinate with its two rational coordinates have
coefficient and augmented ranks
\(8,16,24,32,40,48\) at successive degrees. The exact
solve chooses remaining coordinates zero in reduced row
echelon form. It re-encloses no near-zero conditions;
all these are exact rational-field equalities.

## Actual scope and witness

The restored active and old weighted profiles are pure
through size seven. Weighted primitive integration by parts
in the literal fold transfers the above \(D_j\) reads to
the actual size-seven child primitive. With at most one
such child (two would require order at least fifteen),
all its smaller siblings are pure on the weighted rows.
This proves the full stated shallow family through order
fourteen. For ordinary order nine the only additional
case has a size-eight child and none other; the true
\(b^TA=b^T(1-c)\) identity reduces it to a size-eight
child with one clock pad, already paid by that family.

The replay checks all original rooted conditions through
size ten on the literal full matrix and weights. All
through nine pass and exactly **230** fail at size ten,
so the ordinary order is exactly nine. Higher degrees
of the true residual filtration are not consequences of
this linear count.

    python3 -B replay.py
    sha256sum -c SHA256SUMS

Requires SymPy and python-flint, with the order-eight
source at the linked sibling location.
