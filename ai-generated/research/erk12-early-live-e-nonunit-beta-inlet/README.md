# A nonunit continuation of the early repeated-abscissa ERK12 inlet

The first eleven rows are the exact algebraic
[early repeated-abscissa prefix](../erk12-early-live-e-two-mode-inlet/README.md),
not its unit twelfth-row extension. Here the next three abscissae are
\(37/100,61/100,83/100\). The fourteen-row tableau has no unit
abscissa and realizes third Beta on all 200 rooted trees through
order eight. A further row at abscissa 1 realizes second Beta on all
486 rooted trees through order nine. These are auxiliary functionals
on actual strict rows, not an ordinary order-nine or order-twelve
method.

## Causal construction

Choose the third-Beta scalar cardinal weights on the eight distinct
abscissae and split the weight at the repeated early abscissa equally.
Let the resulting vector be \(\mathbf q\), and write \(s,y\) for
the last two nonunit abscissae. The two successively marked rows are
\[
 \mathbf s_1^T\coloneqq\mathbf q^T(C-yI),\qquad
 \mathbf s_2^T\coloneqq\mathbf s_1^T(C-sI).
\]
They are supported on the first thirteen and twelve stages,
respectively. Their scalar moments follow from the cardinal weights.

The twelfth row uses the two original radial derivative corrections
at the old \(w,r\) sites. Cancel the second size-five discrepancy
and prescribe the first amplitude by making its \(\mathbf s_2\)
moment zero. The two-by-two correction determinant and the new
component of \(\mathbf s_2\) are verified nonzero. Choose the next
strict row by requiring
\[
 \mathbf s_1^T\!A=(1-y)\mathbf r_4^T-4\mathbf r_5^T,
\]
where the old ten-stage Beta rows are padded by zeros. Then choose
row fourteen by requiring \(\mathbf q^T\!A=\mathbf q_4^T\),
where \(\mathbf q_4\) is the eleven-stage fourth-Beta row.
The two new components used as pivots are nonzero. The marked
relations give the nonunary conditions by removing a leaf after
replacing a child of order at most four by its scalar profile.
The two adjoint identities give the unary conditions.
The replay checks the actual abscissae and all rooted conditions
directly, not just the scalar reduction.

Finally multiply the old components of \(\mathbf q\) by
\(3/(1-c_i)\) to obtain the old part of the second-Beta row, and
use its constant moment for the new component. The new strict row
is determined by requiring \(\mathbf q_2^T\!A=\mathbf q^T\).
Again the new pivot is verified nonzero.

## Exact replay

The script pins the earlier source, computes in its rational
polynomial quotient, and checks both the normalized and original
unscaled elementary weights by independent recursions. The printed
intervals separate all pivots used in the argument.

    sha256sum -c MANIFEST.sha256
    python -B verify.py | cmp - verify.log
