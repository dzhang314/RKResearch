# The three literal ninths after the fresh eighth are excluded

This holds the proven [fresh-before-return
eight](../dirk14-raw-helper-flat-r-fresh-eight/README.md)
and its scalar/H rule fixed. The existing restore
frame is retained: the first forward new point is the
last reverse anchor, and actual forward restoration
would yield the lifted \(W_7\) tests. No forward
restoration or full ordinary order is asserted.
There are three ninth choices: the outstanding
physical \(r'\) or either unused scalar filler.
All three satisfy a causal **low** square, but none
can satisfy the required high outputs.

## True ninths, not pooled substitutes

Keep both trapezoid donor columns and the real
weight-zero helper. At each candidate, the actual
eight weighted donor slots (including self) impose
\(P_5+g+(Y-w)h\). The two repeated \(r\) inputs in
the returning case have unequal shifted height, and
the two trapezoid inputs separate via their actual
\(g\). In the two fresh cases the complete physical
square is also separately nonsingular.
The actual outgoing raw helper tap then fixes the
first marked action; it has zero influence on both
the scalar and shifted inputs.

At a fresh candidate all targets are the already
paid scalar and marked laws at its true cofactor
height. At \(r'\) this would be wrong for two
outputs: the first \(r\) still has its strict
individual \(D_5\) exception and strict shifted
marked exception. On the real equal split, subtract
the old \(r\)'s actual normalized discrepancies
respectively from the two new row right-hand sides.
The signed pooled comparisons then hold. The replay
independently checks all eight raw square inputs,
the first marked raw output, and the strict pivot,
actual self and actual helper tap for each option.

## Restored W7 and a stronger test-band independent failure

The same [previous conditional W7
transfer](../dirk14-raw-helper-flat-r-w7-targets/README.md)
applies in the retained restore frame. Its canonically
generated four polynomials at the actual new old root
remain independent on the four remaining physical receivers:
the evaluation determinant is in
\((-1.8801,-1.8797)10^{-8}\). They uniquely fix the
later outputs of the three true covectors
\[
 D_6=\mathcal M(bX^6)-bX^7/7,\qquad
       \mathcal M(Y^2H),\qquad
       \mathcal M V,\quad V=e_r-e_{r'} .
\]
These use the original size-seven primitive, the actual
twice-padded \(H\) action, and the true \(W_8\) vertical,
respectively. No \(W_9\) vertical is assumed. When \(r'\)
is still later, lower triangularity makes the known part
of \(\mathcal M V\) just its first-\(r\) column.
For all three ninths all three independently projected
residuals are strictly nonzero.

In fact the first two tests already obstruct **any**
four-dimensional restored band \(U\subset B_2P_4\)
at this fixed scalar data and row frame. If \(\chi\)
is the hull of the three remaining numerical receivers
after the proposed ninth, the tail-zero plane in the
degree-six old hull space is \(B_2\chi P_1\).
It meets each such \(U\) in a nonzero vector.
Every remaining physical contribution to such an input
is identically zero, even if the future \(r'\) shares
its clock with an earlier row. On the two columns
\(B_2\chi,\ XB_2\chi\), the tested known parts of
\(D_6,\mathcal M(Y^2H)\) already have the following
strict determinant intervals, in order of return,
middle filler, upper filler:
\[
 (-3.263,-3.260)10^{-15},\qquad
 (6.874,6.880)10^{-16},\qquad
 (3.028,3.031)10^{-14}.
\]
This contradicts the common nonzero annihilator
needed from the dimensional intersection.

## The stronger failure also does not depend on an equal r split

For this additional conclusion keep the clock rule,
actual early normalized rows and scalar/marked frame
unchanged, but take any split \(b_r=t b_{\rm pool}\),
\(b_{r'}=(1-t)b_{\rm pool}\), with \(t\notin\{0,1\}\).
The true \(h_r\) is unchanged and
\(h_{r'}=(\beta_r-t h_r)/(1-t)\). The genuine
\(\beta_r-h_r\ne0\) gives unequal \(r\) heights
in every permitted split. No zero-weight row is
deleted. No claim about the specific \(\mathcal M V\)
residual or its normalization for arbitrary \(t\) is used.

Before \(r'\), all live receiver rows use the same
normalized inputs and outputs. Converting the normalized
tap into a raw tap rescales it by the reciprocal donor
weight. All scalar weighted inputs and \(H,YH,Y^2H\)
contain the compensating donor weight. This also
applies to the zero helper's outgoing row on the
weighted donors, because its own \(H_w\) is fixed
and used in place of a receiver weight. Therefore
the relevant \(D_6,\mathcal M(Y^2H)\) physical
outputs change only at the first \(r\), in direct
proportion to its own changed weight, until its return.
For a fresh ninth the tail-zero test kills exactly
that coordinate, as the still-future \(r'\) lies
at the same numerical clock.

For the returning ninth consider the true weighted
sum of the first and second \(r\) normalized rows.
The total genuine \(P_5\) targets are independent of
\(t\), since they use only \(b_{\rm pool},H_{\rm pool}\).
There are precisely six distinct weighted donor
labels; thus their pooled taps are fixed by the
Vandermonde square. The true weighted \(g\) comparison
splits the trapezoid taps uniquely, independently of
\(t\). The shifted \(H\) target fixes the weighted
\(H\) contribution of the two physical \(r\) donors,
because their shared \(r-w\) is nonzero, all other
weighted donor contributions have just been fixed,
and the helper has zero shifted \(H\) input. Finally
the weighted first \(H\) target fixes the genuine
helper contribution. Hence the true weighted
\(Y^2H\) action and the \(Y^6\) scalar action on the
returning pair are independent of \(t\).
The two rows receive the same factors from each
tail-zero polynomial. This proves invariance of
both determinant columns under every permitted
signed split, without claiming a multiplicative
tableau compression or identifying the two heights.
The normalized returning square remains independent
by the same genuine unequal height and trap pivots.

This does not exclude a different scalar attachment,
a different early frame, a nonrestored order proof,
or a width-twenty method in general.

Requires Python 3, SymPy, python-flint, and the four
public manifest-pinned source directories in the replay.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
