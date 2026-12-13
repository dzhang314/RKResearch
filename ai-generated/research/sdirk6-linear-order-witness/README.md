# Linear order six is strictly weaker for SDIRK

Over the reals, six stages suffice for strict SDIRK order six on
[time-dependent linear equations](../DIRK-LINEAR-WORD-BOUND.md#which-odes-detect-the-conditions),
whereas ordinary order six requires
[seven stages](../../lean/AuditReviewedStrictSDIRKSixSharp.lean).
The six-stage tableau here fails a nonlinear condition of order
five, so its ordinary order is exactly four.

The distinction concerns the *minimum* stage count. It does not
just say that the linear and nonlinear conditions can differ for
a particular tableau. The same invertible
[commutator argument](../DIRK-LINEAR-WORD-BOUND.md#invertible-diagonals-give-the-sharp-order-nine-sdirk-bound)
with \(p=6\) adds three clock directions at grade zero and two
at grade two. Starting with the all-ones vector that gives the
matching lower bound \(1+3+2=6\) from the linear tests alone.
At \(p=7\) it gives \(1+3+3+1=8\), so this tableau has linear
order exactly six as well.

## Exact construction and verification

The [verifier](verify.py) constructs the tableau over the rational
algebra with the two relations
$$
 \begin{aligned}
 Z(z)&\coloneqq z^3-18z^2+72z-48=0,\\
 H(z,u)&\coloneqq 8u^2-(33z^2-440z+344)u+21z^2-280z+216=0.
 \end{aligned}
 \tag{1}
$$
There is a real root pair with \(0.83<z<0.84\) and \(0.5<u<0.7\).
The verifier checks the sign change of \(Z\) and the opposite
signs of \(H(z,0.5)\) and \(H(z,0.7)\) throughout the first interval.
All denominators used in the construction are inverted and
checked in the quotient, so those identities remain valid on
specializing at the real roots.

The script specifies a diagonal-one lower triangular matrix \(B\)
and weights \(\mathbf b\); the actual matrix is \(A=B/z\).
It checks the row sums exactly and all 63 words in \(A,C\) of
length at most five, including the empty word. If a word has
length \(m\), and its \(A\)'s occur at positions \(i\) counted
from the all-ones input, the exact elementary weight is
$$
 \frac{1}{(m+1)\prod_{i:\,A\text{ at position }i} i}.
$$
Indeed the \(i\)-th scalar operation is multiplication by the
clock or integration from zero, and the latter introduces the
factor \(1/i\). The output moment adds \(1/(m+1)\).

The first nonlinear tree has two identical two-vertex branches.
Taking \(\mathbf c=A\mathbf1\), its residual is
$$
 \mathbf b^{\mathsf T}\!(A\mathbf c)^{\odot2}-\frac1{20}
 \;\in\; (0.019722198,\;0.019722199).
 \tag{2}
$$
This is an exact rational interval, not a floating-point estimate.
The code also verifies an inverse for the residual in the quotient.
The two linear conditions for \(\mathbf b^{\mathsf T}\!C^2A\mathbf c\)
and \(\mathbf b^{\mathsf T}\!C^4\mathbf1\) make the same residual
one-quarter of \(\mathbf b^{\mathsf T}\!(2A\mathbf c-C\mathbf c)^{\odot2}\).
All trees of order at most four are word trees, which proves the
ordinary-order claim.

To replay, run `python3 verify.py` without optimization. It uses
only the Python standard library. The same example is now proved
in [Lean](../../lean/RKCert/ReviewedNative/SDIRK6ACWordWitness.lean):
there exists a real strict six-stage tableau with positive common
diagonal, word order at least six, and not full order five. The
[Lean replay receipt](LEAN-REPLAY.json) covers 4.34.1 and 4.36.0.
The stage-count comparison in this note is separate from that
native existence theorem.

Independent Gröbner arithmetic also replayed the full rooted-tree
conditions through order six: none fail through order four, one
fails at order five, and four fail at order six.
