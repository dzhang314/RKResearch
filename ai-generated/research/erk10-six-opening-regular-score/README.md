# Non-Lobatto extension of the six-opening pure-high obstruction

Suppose a strict rational 15-stage tableau has ordinary order ten,
its first six row-sum clocks are pairwise distinct, and every last-nine
row has genuine pure normalized stage profiles through tree size five.
Equivalently, the normalized defect subspace \(\mathcal D_4\)
vanishes on all high coordinates (the subscript is size minus one).
There are no other restrictions on early coefficients and no assumed
zero weights, positive weights, prescribed high taps, or Lobatto clocks.
Then only the first and sixth of the six opening rows can have nonzero
output weights. In particular, if the last nine rows have at most
five distinct scored clocks and one of those or the sixth clock is
\(1\), the tableau is impossible over \(\mathbb Q\).
A completely precise alternative is that
\[
 \{0,1,c_6\}\mathbin{\cup}
 \big\{c_i:\ 7\le i\le15,\ \ b_i\ne0\big\}
\]
must have at least eight distinct rational sites.

This extends the scalar obstruction to freely chosen clocks with
the same repeated-clock count as [Stepanov's §5 family](https://arxiv.org/html/2504.17329v2#S5),
rather than merely observing that the published Lobatto nodes are
algebraic. It permits an arbitrary output weight on the sixth opening
row and many different multiplicities within the five high labels.

## The exact field weight constraint

For any \(\mathbf{u}\in\mathcal D_4\), ordinary order ten
gives
\[
                  \sum_i b_i c_i^k u_i=0,\qquad 0\le k\le5 .
\]
This is the genuine rooted marking budget: adding \(k\) root
leaves costs \(k\) nodes, so the marked normalized differences
are paid even at \(5+5=10\). By high purity all values of
\(\mathbf{u}\) are supported on the six opening stages.
The degree-five cardinal polynomial isolating any one distinct
early clock therefore gives \(b_i u_i=0\). In particular a
nonzero scored early row is itself clean through normalized tree
size five, not just clean after averaging other nodes.

The origin clock is \(0\); distinctness gives a nonzero clock at
each other opening row. At a clean nonzero row with clock \(r\),
take its strict preceding tableau divided by \(r\) and its incoming
row divided by \(r\) as weights. The normalized unary trees on
this row give every actual order-four condition of that smaller
tableau. This uses the full literal prefix restriction and the
homogeneity of each elementary stage weight. Consequently rows
two through four cannot be clean, by the tall order-four barrier.
If the fifth row is clean, the four-stage order-four tableau just
constructed has terminal clock one by the native
**ERK4TerminalClock.terminal_one** theorem. Rescaling back forces
\(c_4=c_5\), violating the hypothesis. This completes the zero
weights result over any field where the stated actual order exists.

## Rational step and limits

The ordinary bush trees give a precision-nine quadrature.
By the derived zero weights, it can be supported on the allowed
set displayed above, with optional zero weights at the two anchors.
The [anchored degree-nine rational scalar theorem](../rational-endpoint-moment-nine/README.md)
requires at least eight sites without regard to signs or zero
weights. In particular, rationalization requires altering the
six-opening purity/distinctness pattern or paying additional active
clock sites. No blanket rational lower bound at width fifteen is
claimed. The final arithmetic scalar floor is used mathematically,
not asserted as part of a new native end-to-end stage theorem.


## Lean replay

From ai-generated/lean with the reviewed dependencies:

    lake build RKCert.ReviewedNative.ERK10SixEarlyScope

The names are early_scored_defect_zero and old_2_to_5_unscored
in RKResearch.Certified.ERK10SixEarlyScope. The attached
standalone Lean 4.36.0 transcript shows only standard axioms.
