# An actual late zero-weight E7 duplicate can be deleted

In a strict rooted ordinary order-ten tableau, suppose physical
\(i<j\) have identical reads on the old numerical space \(E_7\)
(all rooted stage inputs of tree size at most eight), \(b_j=0\), and
\(bA e_j=0\). Then there is a strict one-stage-shorter order-ten
tableau. The last hypothesis follows from the actual
[width-fourteen equality identity](../ERK10-FOURTEEN-STAGE-EQUALITY.md)
\(bA=bY\) when the original width is fourteen. The
earlier weight \(b_i\) need not be zero, the rows need not initially
be literal matrix duplicates, and no high-order reverse tableau
is required.

On the same numerical stage space change only the taps from donor
\(j\), redirecting every such tap to donor \(i\). Precisely
\[
 \widehat A=A+(A e_j)(e_i-e_j)^{\mathsf T},\qquad
 \widehat b=b .
\]
It is still strictly lower triangular: the support of \(A e_j\) is
strictly later than \(j\), hence also later than \(i\).
Its column \(j\) is zero. For every old numerical stage input of
grade at most seven the difference operator is zero. Induct on the
rooted stage recursion: numerical products are entrywise, and each
unary advance raises the grade by one. Thus the true old and new
numerical stage inputs are identical through grade eight, throughout
all physical coordinates. If a grade-nine stage input sees a grade-eight
child in a unary advance, the extra term is a scalar multiple of
\(A e_j\). A product of two positive-grade factors at grade nine
has factors at grades at most eight and does not change. Multiplication
by the constant stage input is harmless; equivalently only a rooted
tree of grade nine whose outer root is unary can see the nine-vertex
child. All grades through nine therefore pair identically with \(b\):
the only potential extra term is killed by
\[
 bA e_j=0.
\]
This is a premise on the original matrix, not a consequence of
zeroing the modified column. This proves order ten of the modified
tableau before deleting anything. Now delete physical row and column
\(j\) and its zero output coefficient: the column is zero, so this
last operation does not change any of the retained numerical rooted
profiles or their outputs, also by the recursion.

In particular in the sharp width-fourteen equality chart such a late
zero-weight duplicate cannot occur, by the prior width-fourteen floor.
An equality only on \(E_5\) (absent extra grade arguments) is not enough
for this statement. This is a mathematical rooted recursion proof,
not a native Lean theorem.
