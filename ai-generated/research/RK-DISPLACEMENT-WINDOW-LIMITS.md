# What the displacement bound can and cannot see

The chronological matrix estimate \(N\le r(2q+1)\) is sharp even
when the differentiation operator is a single nilpotent Jordan
block. Its sharp example does not satisfy the second low-rank
condition from an RK residual band. Thus nilpotence and cut ranks
alone cannot improve the estimate used in the stage-count proof.
The two facts below are written arguments.

## A sharp matrix example

Let \(q,r\ge1\), put \(m=2q+1\), and in each of \(r\) consecutive
blocks choose \(m\) distinct rational nodes, with first node zero.
Let \(X\) be the diagonal matrix of the nodes, and let \(T\) have
diagonal blocks \(L_i\), the degree-\(<m\) differentiation matrices
at those nodes. Between successive blocks put the lower block
\(\mathbf e_0\mathbf e_0^T\), with all other off-diagonal blocks zero.
Here \(\mathbf e_0\) is the coordinate vector at the common zero node.
The bridges commute with \(X\), and an upper cut of \(T\) sees a
cut within at most one block. Its rank is at most \(q\) because
one side of that cut has at most \(q\) coordinates.

For a diagonal block with monic node polynomial \(P\), interpolated
multiplication by \(x\) sends \(f\) to \(xf-[x^{m-1}]f\,P\).
Consequently \(I+XL_i-L_iX\) sends \(f\) to \([x^{m-1}]f\,P'\),
a rank-one map. The full displacement has rank \(r\).
Each \(L_i^{m-1}\) is the highest-derivative map and has nonzero
\((0,0)\) entry: its value on the zero-node cardinal polynomial is
\((m-1)!/P'(0)\). It follows that the bottom-left block of
\(T^{rm-1}\), which is the product of those highest powers and
the \(r-1\) bridges, is nonzero. Since \(T\) is nilpotent of
dimension \(rm\), it has one Jordan block. This attains
\(N=r(2q+1)\).

What fails in RK is the primitive budget. Let \(B\) be any lower
triangular matrix. Each diagonal block of \(I-BT\) is
\(I-B_{ii}L_i\). The central \(q\)-by-\((q+1)\) upper cut of
\(L_i\) has rank \(q\): off the diagonal its entries are
a Cauchy matrix scaled by the nonzero barycentric weights.
By the [upper-cut rank inequality](../lean/RKCert/ReviewedNative/Chronological/DisplacementCut.lean),
the corresponding diagonal block of \(I-BT\) has rank at least
\(q\). The whole block-lower-triangular residual has rank at
least \(rq\), by taking nonsingular minors from its diagonal blocks.
For instance \(q=2,r=3\) gives the sharp raw example at \(N=15\),
but forces primitive residual rank at least 6 instead of the paid
budget of 2. It is not a counterexample for actual RK bands.


The strict one-gap estimate has the same limitation. Use even
blocks \(m=2q+2\) instead. Every adjacent upper cut has rank at most
\(q+1\); a one-gap cut can see at most \(2q+1\) coordinates in its
block, so has rank at most \(q\). With \(q=g\) and \(r=2g+1\),
the raw width is \((2g+2)(2g+1)\), exactly one below the strict
window threshold at \(k=g+1\). The cyclic and commutator arguments
are unchanged. A balanced adjacent cut still forces primitive
residual rank at least \(r(q+1)\), too large for the shared budget.

## A restriction available in an actual band

Use the [shared residual band](../lean/RKCert/ReviewedNative/Chronological/Band.lean)
with independent columns \(\mathbf h_0,\ldots,\mathbf h_d\), clock
diagonal \(X\), lower triangular primitive \(B\), and residual
space \(W\) of dimension at most \(g\). Define
\[
 \mathbf e_j\coloneqq\mathbf h_{j+1}-B\mathbf h_j,\qquad
 \mathbf r_j\coloneqq(j+1)\mathbf h_{j+1}-X\mathbf h_j
 \qquad(0\le j<d).
 \tag{1}
\]
Both columns in (1) lie in \(W\). For \(j+2\le d\), expansion gives
\[
 (XB-BX-B^2)\mathbf h_j
 =(j+2)\mathbf e_{j+1}-\mathbf r_{j+1}
     +B(\mathbf r_j+\mathbf e_j)-X\mathbf e_j.
 \tag{2}
\]
The right side lies in \(W+BW+XW\). Only two independent input
directions remain outside the range tested by (2), so
\(\operatorname{rank}(XB-BX-B^2)\le3g+2\).
The triangular matrix \(XB-BX-B^2\) has diagonal \(-B_{ii}^2\).
Over a field this bounds the number of nonzero diagonal entries
of \(B\) by \(3g+2\).

In an extracted band, the retained stage indices are not the
defect-elimination pivots: those pivot rows are zero on all
cleaned columns and cannot be retained. If \(i\) is retained,
the cleanup fixes \(\mathbf e_i\), and causality preserves
the later support of \(A\mathbf e_i-a_{ii}\mathbf e_i\).
The [weak row compression](../lean/RKCert/ReviewedNative/Chronological/Compression.lean)
therefore restores the actual \(a_{ii}\) on its compressed
diagonal. The bound is on **retained** physical diagonals only.
It supplies an additional constraint from the shared residual
space, but does not yet improve the unrestricted leading stage
coefficient.

## The separate rank estimates can both be attained

For each \(g\ge1\) there is a complete residual band with \(d=2g\)
that attains both estimates \(g+1\) and \(2g+1\). Use degree-\(\le2g\)
polynomials, first the evaluation at zero, then for each distinct
positive node \(a_i\) the pair of functionals
\((\int_0^{a_i},\operatorname{ev}_{a_i})\), in increasing node order.
Let \(X\) give both rows of that pair the clock \(a_i\), and let the
strict primitive \(B\) send the integral coordinate to the following
evaluation coordinate. In this construction write \(T\) for the
differentiation operator transported to these coordinates. Both polynomial residuals lie in the space
\(W\) of integral coordinates. The coordinate map is invertible:
a polynomial in its kernel has a primitive with double zeros at
all \(g+1\) nodes and degree at most \(2g+1\), so is zero.

On the evaluation coordinates \(I-BT\) returns \(f(0)\); on the
integral coordinates it returns the original integrals. Thus its
rank is \(g+1\). Also \(W\cap TW=\{0\}\): a polynomial representing
the input in \(W\) and its derivative both vanish at all \(g+1\)
nodes, so that polynomial is zero.

To check the displacement itself, let \(P\) denote the polynomial
operator represented by \(X\), and write \(\mathcal I\) for formal
integration from zero. If \((I+PT-TP)f=0\) in polynomial coordinates
(where \(T\) is differentiation), evaluation at all nodes shows
that \(Pf-xf\) and its derivative vanish there. Its degree is at
most \(2g+1\), so \(Pf=xf\), \(\deg f\le2g-1\), and
\(Pf'=xf'\). The integral coordinates now give, for
\(H=\mathcal I^2 f\), \(H(a_i)=0\) and \(H'(a_i)=a_i f(0)\).
If \(f(0)\ne0\), change sign so it is positive. Then \(H\) is
positive just after zero and just after each \(a_i\), but negative
just before each \(a_i\). Each open interval between successive
nodes has another zero. Together with the double zero at zero
this gives at least \(2g+2\) zeros counted with multiplicity,
although \(\deg H\le2g+1\). If \(f(0)=0\), zero is a triple root
and each \(a_i\) a double root, again forcing \(H=0\).
Thus the displacement has rank \(2g+1\). This example is an abstract
band of *linear* width, not an actual high-order RK tableau. It
rules out a uniform improvement of either separate rank estimate
from the mere fact that the two residuals share \(W\).

Even an actual paid RK band need not have overlap. For the
classical 3/8 tableau at order four, the grade-two quadratic
defect is \((0,-1,2,-3)^T/9\). Eliminate its second coordinate
and keep the other three rows. At \(j=d=2\) this gives
\[
 H=\begin{pmatrix}1&0&0\\3&4/3&1/3\\-2&0&1/3\end{pmatrix},
 \qquad
 B=\begin{pmatrix}0&0&0\\1/3&0&0\\0&1&0\end{pmatrix},
 \qquad X=\operatorname{diag}(0,2/3,1).
\]
The actual next defect space after cleanup is
\(W=\operatorname{span}\{(0,-1,3)^T\}\). The clock residuals already
span \(W\), and \(T(0,-1,3)^T=(-3,3,6)^T\). Exact arithmetic gives
\(\operatorname{rank}(I-BT)=2\) and \(\det(I+XT-TX)=-3\).
This small example saturates both estimates for \(g=1\); it does
not settle the question at quadratic window widths.
