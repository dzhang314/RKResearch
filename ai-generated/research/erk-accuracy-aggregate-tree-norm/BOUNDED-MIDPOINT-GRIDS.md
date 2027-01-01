# High-order explicit tableaux with vanishing output cancellation

There is a family of explicit Runge–Kutta methods of order at least
\(p=2(r+1)\), with \(O(p^2\log p)\) stages, for which
\[
 \max_i\sum_j |a_{ij}|=1,\qquad \|\mathbf b\|_1\longrightarrow1
 \quad (p\to\infty).
\]
The construction uses rational coefficients and modified-midpoint
extrapolation. It gives a separate high-order tradeoff from minimum
stage count: one may obtain output weights arbitrarily close to
nonnegative in total variation without exponential stage growth.
It is not a statement about maximal SSP order, internal error
propagation, or optimality of the stage count.

## Construction and proof

Fix integers \(r\ge1\), \(L\ge2\). Put
\[
 M=8r^2,\qquad j_i=\lceil M/i\rceil\ (1\le i\le r),
 \qquad j_0=LM.
\]
Use even substep counts \(2j_i\), and extrapolate exactly in
\(x_i=j_i^{-2}\) (the common factor \(1/4\) does not affect
the weights). The counts are distinct: adjacent unrounded values
differ by \(M/(i(i+1))>1\), and \(j_0>j_1=M\).
The [midpoint polynomial theorem](MIDPOINT-GRIDS.md) supplies order
at least \(2(r+1)\) with \(1+2\sum_{i=0}^r j_i\) stages. Each branch
has nonnegative stage coefficients with row sum \(i/(2j_l)\)
at substep \(i\) in branch \(l\). Merging the shared origin therefore
leaves maximum absolute row sum one.

First omit the largest count \(j_0\). The weights on the ideal,
unrounded nodes \((i/M)^2\) have absolute values
\[
 |w_i^*|=\prod_{l\ne i}\frac{l^2}{|l^2-i^2|}
 =\frac{2(r!)^2}{(r-i)!(r+i)!}
 \le 2e^{-i^2/(2r)}.
\]
For the last inequality, expand the factorial ratio as
\(\prod_{h=0}^{i-1}(r-h)/(r+h+1)\) and use \(1-u\le e^{-u}\)
with \(u=(2h+1)/(r+h+1)\ge(2h+1)/(2r)\).

The true weights on the rounded counts alone are
\[
 w_i=\frac{j_i^{2r-2}}{\prod_{l\ne i}(j_i^2-j_l^2)}.
\]
Writing \(a_i=M/i\), we have \(a_i\le j_i<a_i+1\).
The numerator increases by a factor at most \(e^{2ri/M}\).
For each denominator, the sum \(j_i+j_l\) is no smaller than
\(a_i+a_l\), while
\[
 |j_i-j_l|\ge |a_i-a_l|-1,\qquad
 |a_i-a_l|=\frac{M|i-l|}{il}\ge8.
\]
Thus its reciprocal increases by a factor at most
\(e^{2il/(M|i-l|)}\), using
\(-\log(1-u)\le2u\) for \(0\le u\le1/2\).
Since, with \(H_r=\sum_{i=1}^r1/i\),
\[
 \sum_{l\ne i}\frac{il}{|i-l|}
 \le i(2iH_r+r),
\]
the total increase is at most
\[
 \exp\left(\frac{4ri+4i^2H_r}{M}\right)
 \le \exp\left(\frac12+\frac{i^2}{2r}\right).
\]
We conclude \(|w_i|\le2\sqrt e<4\), uniformly in \(r,i\).

Now insert the additional node \(z=j_0^{-2}\).
Its contribution to the other weights is especially simple:
\[
 v_i=-\frac{z}{x_i-z}w_i,\qquad v_0=1-\sum_{i=1}^r v_i.
\]
Indeed, if \(M_k=v_0z^k+\sum_i v_ix_i^k\), then
\(M_0=1\) and \(M_{k+1}-zM_k=-z\sum_i w_ix_i^k\).
The original \(r\) moments are exact, so the \(r+1\) new
moments are exact. The absolute weight sum satisfies
\[
 \sum_{i=0}^r|v_i|\le1+2\sum_{i=1}^r|v_i|.
\]
As \(j_i\le(9/8)M/i\), the ratio
\(q_i=z/x_i\le 4/(3L^2 i^2)\le1/3\). It follows that
\[
 \sum_i\frac{q_i}{1-q_i}
 \le \frac2{L^2}\sum_i\frac1{i^2}\le\frac4{L^2}.
\]
Hence \(\sum_i|v_i|\le16/L^2\) and the final branch-weight
norm is at most \(1+32/L^2\). A slightly sharper estimate uses
\(v_0=\prod_i(1-q_i)^{-1}\le e^{4/L^2}\) and
\(|w_i|\le2\sqrt e\) to obtain the rational bound
\[
 1\le\|\mathbf b\|_1\le\sum_{i=0}^r|v_i|\le1+\frac{24}{L^2}.
\]
Here \(e^u-1\le(e-1)u\) for \(0\le u\le1\), and
\(4(e-1)+8\sqrt e<24\). The tableau norm cannot exceed the
branch-weight norm, as each branch output is nonnegative and sums
to one; it is at least one by consistency. The number of stages is
bounded by
\[
 s\le1+2M(L+H_r)+2r.
\]
Taking \(L=\max(2,\lceil\log_2(r+1)\rceil)\) establishes the
claimed stage growth and output cancellation \(1+O((\log p)^{-2})\).

## Fixed largest-count factor

For fixed \(L\), the exact asymptotic branch-weight norm is
\[
 \lim_{r\to\infty}\sum_{i=0}^r |v_i|
 =1+\frac{\pi}{L}\tan\frac{\pi}{2L}.
\]
For each fixed \(i\), the rounded and unrounded weights have
absolute-value ratio tending to one: the preceding logarithmic
bound tends to zero, and a matching lower bound follows from
\(|j_i-j_l|\le |a_i-a_l|+1\) and
\(j_i+j_l\le a_i+a_l+2\). The extra log increase in the sums
is at most \(2ri/M\), so the same estimate tends to zero.
The factorial ratio tends to one, and hence \(|w_i|\to2\).
Moreover \(q_i\to 1/(L^2 i^2)\). The uniform \(i^{-2}\)
bound above permits termwise limits in the sum and product.
The limiting first weight is
\(\prod_{i\ge1}(1-1/(L^2i^2))^{-1}=(\pi/L)\csc(\pi/L)\)
by Euler's sine product; the sum of the other limiting absolute
weights is \(2\sum_{i\ge1}(L^2i^2-1)^{-1}
=1-(\pi/L)\cot(\pi/L)\), from its logarithmic derivative.
The difference between the branch and actual tableau norms is at
most twice the sum of the absolute branch contributions to the common origin,
which tends to zero because \(\min_i j_i\ge8r\).

## Exact arithmetic checks and scope

Run `python bounded_midpoint_grid.py`. It checks the rational
inequalities and all moment identities through order 40; for
larger orders it checks the exact rational norm bounds and
consistency without forming a dense matrix. The JSON stores only
decimal presentations of the exact checked values. For example:
at order 400, with fixed \(L=2\), the branch norm is approximately
2.5062 (the limit is \(1+\pi/2\)). The slowly growing \(L\)
family approaches one. The stage counts of this deliberately
conservative construction are very large at practical orders:
this is an asymptotic existence result, not a replacement for
the optimized small grids in MIDPOINT-GRIDS.md.

The midpoint order and scalar error theorem, as well as the generic
one-node moment recurrence over commutative rings and its weighted
absolute-norm inequality over ordered fields (ExtrapolationAddNode.lean),
are Lean-certified;
the estimates in this note are a written mathematical argument
with exact arithmetic checks, not a Lean certification of the
asymptotic inequalities. No novelty claim is made.

See also [uniform perturbation bounds](MIDPOINT-AMPLIFICATION.md) for
control of stage-error propagation on these grids.

The complementary [stage-cost lower bound](MIDPOINT-CANCELLATION-LOWER.md)
shows that this construction has asymptotically optimal stage growth when the
allowed output cancellation is O(1/log(p)^2) or smaller, within this architecture.
