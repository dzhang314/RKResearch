# Quantitative cancellation from sparse RK rows

The previous [nonnegative-output sparsity ceiling](../rk-nonnegative-sparse-row-bounds/README.md) excludes order \(4k+1\) for ERK with at most \(k\) predecessors per row and order \(4k+3\) for DIRK with at most \(k\) strict predecessors per row. A quantitative form gives an explicit gap from nonnegative output weights, under bounded nonnegative stage coefficients. It also applies to a subset of sparse rows when the other rows are dense.

**Theorem.** Let \(A\ge0\), \(0\le c_i\le1\), and let the tableau have order \(p\) over an ordered field. Write
\[
 \delta\coloneqq\sum_{b_i<0}|b_i|=(\|\mathbf b\|_1-1)/2 .
\]
Use \(\epsilon=0\) for ERK or \(\epsilon=1\) for DIRK (including SDIRK), and let \(m=2k+\epsilon\), with \(k\ge1\). If every row with nonzero output weight has at most \(k\) strict predecessor nonzeros and \(p\ge2m+1\), then
\[
 L\le(1+H)\delta+H\sqrt{\delta(1+\delta)},\qquad
 L\coloneqq\frac{1}{(m+1)(m+2)\binom{m}{k}^{2}},\quad
 H\coloneqq 2^{m-1}-1 .
\tag{1}
\]
In particular
\[
 \delta\ge\frac{L^2}{H^2+2L(1+H)}
\tag{2}
\]
is a rational lower bound (a stronger exact bound is given by (1)).
Square roots can be interpreted in the real closure; the rational consequence is valid directly over the ordered field. For example (2) forces negative output mass at least $4.0064\times10^{-4}$ for one-predecessor ERK of order five, and $3.4125\times10^{-6}$ for one-predecessor DIRK of order seven. The lower bounds are exponentially small in $k$; they establish a uniform positive gap but do not furnish a practically sharp estimate for high order. The constants are not asserted optimal, and the restriction to bounded nonnegative stage coefficients is essential to the argument. This is a width/cancellation trade-off for sparse rows, not a new unrestricted stage-count lower bound.

## Proof

Set \(\mathbf e_r\coloneqq A\mathbf c^{\odot r}-\mathbf c^{\odot(r+1)}/(r+1)\). From the order conditions,
\[
 \mathbf b^T\mathbf e_r=0\quad(r+2\le p),\qquad
 \mathbf b^T\mathbf e_r^{\odot2}=0\quad(2r+3\le p).
\tag{3}
\]
The second holds because the rooted sum of the primitive shape defect with itself has zero exact-flow reference. We also have \(\mathbf e_0=0\) and \(|e_{r,i}|\le1\), since both summands defining the defect lie in \([0,1]\).

At each output-supported stage, take a monic polynomial \(P_i\) of degree \(k\) whose roots are all the predecessor clocks in the row, padding with zeros as necessary. Define
\[
 F_i(X)\coloneqq (X-c_i)^\epsilon P_i(X)^2
     =X^m+\sum_{r=0}^{m-1}f_{ir}X^r .
\]
It vanishes at every donor clock (including the diagonal for \(\epsilon=1\)). All its roots belong to \([0,1]\). Therefore
\[
 0=(-1)^\epsilon I_i+e_{m,i}+\sum_{r=1}^{m-1}f_{ir}e_{r,i},
 \qquad
 I_i\coloneqq\int_0^{c_i}(c_i-X)^\epsilon P_i(X)^2\,dX .
\tag{4}
\]
Here and below integrals are formal polynomial moments over the coefficient field.

The least integral of the square of a monic degree-\(k\) polynomial on \([0,1]\) with weight \((1-X)^\epsilon\) is
\[
 \mu\coloneqq\frac1{(m+1)\binom{m}{k}^2}.
\tag{5}
\]
Indeed the polynomial
\[
 Q(X)\coloneqq
 \frac{(d/dX)^k[X^k(X-1)^k(1-X)^\epsilon]}
 {k!\binom{m}{k}(1-X)^\epsilon}
\]
is monic and orthogonal to every polynomial of degree below \(k\), by \(k\) polynomial integrations by parts. Its squared norm is the beta moment
\(\binom{m}{k}^{-1}\int_0^1 X^k(1-X)^{k+\epsilon}dX=\mu\).
The difference between any other monic square norm and \(\mu\) is the nonnegative squared norm of the difference polynomial. Positivity holds over every ordered field by positive rational Gram determinants (or a finite rational completion of squares).
Scaling \(X=c_i u\) gives \(I_i\ge\mu c_i^{m+1}\), including \(c_i=0\). The roots and integration domain also give \(0\le I_i\le1\).

The bushy moment \(\sum_i b_i c_i^{m+1}=1/(m+2)\) implies
\[
 \sum_i b_i I_i\ge \mu/(m+2)-\delta=L-\delta .
\tag{6}
\]
For each \(1\le r<m\), the coefficients \(f_{ir}\) have fixed sign and lie in an interval of length \(\binom mr\), by their elementary-symmetric representation in roots in \([0,1]\). Subtract the interval midpoint, using the first identity in (3). This gives
\[
 \left|\sum_i b_i f_{ir}e_{r,i}\right|
 \le\tfrac12\binom mr\sum_i |b_i|\,|e_{r,i}| .
\]
The second identity in (3) and the bound \(|e_{r,i}|\le1\) give
\(\sum_{b_i>0}b_i e_{r,i}^2=\sum_{b_i<0}|b_i|e_{r,i}^2\le\delta\).
Weighted Cauchy–Schwarz over positive outputs, whose total mass is \(1+\delta\), then gives
\[
 \sum_i |b_i|\,|e_{r,i}|\le\sqrt{\delta(1+\delta)}+\delta .
\]
Multiply (4) by \(b_i\) and sum; the leading defect vanishes by (3). Combine with (6) and sum the binomial coefficients to prove (1).

For a rational consequence, put \(a=1+H\). If \(\delta\ge L/a\), (2) is immediate. Otherwise square \(L-a\delta\le H\sqrt{\delta(1+\delta)}\) to obtain
\[
 L^2\le(2La+H^2)\delta+(H^2-a^2)\delta^2
 \le(2La+H^2)\delta .
\]
This proves (2), which also holds in the initial case \(\delta\ge L/a\).

## Sparse subsets of output stages

At two additional orders, the same argument localizes to any subset of rows with at most \(k\) strict predecessors, regardless of every other row's support. If \(p\ge2m+3\), let \(S\) be the set of such rows with positive output weights. Equation (4) implies
\[
 \mu c_i^{m+1}\le I_i\le\sum_{r=1}^{m}\binom mr|e_{r,i}|\quad(i\in S).
\]
By weighted Cauchy–Schwarz, followed by the squared identities (3) for every \(r\le m\),
\[
 \boxed{\sum_{i\in S}b_i c_i^{2m+2}
          \le\frac{(2^m-1)^2}{\mu^2}\,\delta.}
\tag{7}
\]
In detail, square the individual estimate using the weights \(\binom mr\), sum over \(S\), and bound each sum of positive-output squared defects by \(\delta\).
Thus nearly nonnegative output weights force most of the high-clock moment mass onto sufficiently dense rows, rather than merely forcing one row to be dense. For a fully sparse tableau the exact bushy moment at degree \(2m+2\) strengthens this to
\(\delta\ge\mu^2/[(2m+3)(2^m-1)^2]\).
These estimates do not address large negative entries in \(A\), out-of-step abscissae, or the number of stages for an arbitrary dense construction.

The polynomial identity and constants are independently checked in exact rational arithmetic by `check_signed_row_sparsity.py`. The full tableau result is a written proof. The three reusable algebraic components (positive squared-defect bound, absolute weighted Young bound, and rational cancellation gap) in [SignedDefectTransfer.lean](../../lean/RKCert/ReviewedNative/SignedDefectTransfer.lean) are checked and axiom-audited on Lean 4.34.1, 4.36.0 and 4.37.1.

The later [three-gap extension](THREE-GAP-SIGNED-SPARSITY.md) removes
both the nonnegative-stage and in-step-clock hypotheses by measuring
the first three tall-tree absolute cancellation gaps.
