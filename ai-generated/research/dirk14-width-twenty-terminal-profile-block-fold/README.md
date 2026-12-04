# Equal-profile terminal blocks fold by an actual order-preserving conjugation

**Reusable real theorem.** In an ordinary real lower-triangular Runge–Kutta tableau satisfying the order conditions through order fourteen, take a trailing consecutive block of \(k\ge2\) physical stages on which the entries of every actual rooted stage vector through grade six are identical. Grade is one less than tree order. All those stages have one common clock \(a\); no particular value of \(a\), sign pattern, or diagonal is assumed. If their total ordinary weight \(B\ne0\), there is a real ordinary lower-triangular tableau with the same order and \(k-1\) fewer stages. If \(B=0\) and \(k\ge3\), there is one with at least \(k-2\) fewer stages. Thus both complete families are forbidden at width 20 by the [unrestricted width-19 exclusion](../dirk14-width-nineteen-original-complete-audit/README.md), padding harmless zero-weight stages if needed. A trailing pair of exact opposite weights is not discharged by this conjugation.

## 1. The true terminal block has a distinguished left eigenrow

Apply the [order-preserving last-row normalization](../dirk14-width-twenty-original-terminal-rank-ingress/README.md#1-what-the-original-last-row-operation-does-and-does-not-buy) to set
\[
                D_1=A^{\mathsf T}\mathbf b-(I-C)\mathbf b=0.
\]
It is legitimate when \(b_s\ne0\) and preserves the original clocks and all actual rooted stage vectors through grade thirteen. If \(b_s=0\), first literally trim all the trailing zero-weight rows, counting them toward the desired reduction. If the surviving block has just one row, or two rows of zero total weight, then this already removes the claimed number. If the whole block has zero weights, remove the whole block. Otherwise it suffices to apply what follows to the surviving block with last weight nonzero. Here \(C=\operatorname{diag}(\mathbf c)\). On the trailing block with square submatrix \(A_B\), the exact original-span equation is
\[
                  \mathbf b_B^{\mathsf T} A_B
                              =(1-a)\mathbf b_B^{\mathsf T}.
\]
There is no contribution from earlier rows because the array is lower triangular, and no later row by the block definition. The block is a real lower triangular matrix, so all its eigenvalues are real.

We want a row basis of the block with each row sum one and an invariant flag of initial row spans under right multiplication by \(A_B\). That flag condition is exactly lower triangularity of the conjugated block. An invariant flag starting with a specified invariant line, or with a specified invariant line inside an invariant plane, can be completed by selecting a real eigenline in each successive quotient. Every quotient has real eigenvalues because its characteristic polynomial divides that of the block. Once the first row has sum one, choose the others with sum one by adding a multiple of the first row, without changing any flag subspace.

If \(B\ne0\), start with the left eigenrow \(\mathbf b_B^{\mathsf T}/B\). In the resulting block basis \(S_B\), all ordinary weight is on the first block coordinate: \(\mathbf b_B^{\mathsf T}S_B^{-1}=(B,0,\ldots,0)\). If \(B=0\) and \(\mathbf b_B\ne0\), start with the first coordinate row (a left eigenrow because \(A_B\) is lower triangular) and use its span with \(\mathbf b_B^{\mathsf T}\) as an invariant plane. These two rows are independent since their sums are one and zero respectively. The same flag completion now makes every weight past the first two block coordinates zero. If the whole block has zero weights, it can simply be trimmed.

## 2. Actual rooted covariance and physical trimming

Extend \(S_B\) by the identity outside the block, giving \(S\), and use \(A'=SAS^{-1}\), \(\mathbf b'^{\mathsf T}=\mathbf b^{\mathsf T}S^{-1}\). Every row sum is one. The leading part and the zero incoming columns from earlier rows into the trailing block are unchanged, so the full transformed \(A'\) is lower triangular. Clocks remain unchanged because they are constant on the transformed block.

For any original product of two stage vectors of total grade at most thirteen, one factor has grade at most six, hence is constant on the entire block. Row-stochasticity then gives
\[
                    (S v)\odot(S w)=S(v\odot w).
\]
Outside the block \(S\) is the identity. Unary extension also intertwines, since \(A'S=SA\). Induction on the rooted operations therefore shows exact covariance of all genuine stage vectors through grade thirteen, and consequently unchanged elementary weights. This uses equality of actual rooted profiles, not equality of clocks alone. Finally remove the now zero-weight trailing stages. Their deletion preserves all retained stage values and the elementary weights by literal lower triangularity.

## Replay

The two exact paths check independently the block conjugation, the nonzero-total and zero-total output redistributions, and the grade budget. The general flag construction and true-order covariance are the mathematical argument. No theorem is claimed for an arbitrary repeated terminal clock without the stipulated profile equality.
