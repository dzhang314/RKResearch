# Three tall-tree gaps force sparsity restrictions even with signed A

The [sparse-row cancellation estimate](QUANTITATIVE-SIGNED-ROW-SPARSITY.md)
assumes nonnegative stage coefficients and clocks in the step interval.
Both restrictions can be dropped by using the
[sharp tall-gap bound](TALL-CANCELLATION.md). In fact only the first
**three** absolute tall-tree gaps are required, independently of the order.

Let an RK tableau have order \(p\) over an ordered field. Put
\[
 B\coloneqq |A|,\quad \mathbf u\coloneqq |\mathbf b|,
 \quad \mathbf x\coloneqq B\mathbf1,\quad
 M\ge\max(1,\max_i x_i),
 \qquad d_j\coloneqq \mathbf u^T B^j\mathbf1-
 \mathbf b^T A^j\mathbf1.
\]
Absolute values are entrywise, so the clocks of the absolute tableau
need not be the original clocks. Let \(k\ge1\), let \(\epsilon=0\)
for ERK or \(1\) for DIRK (including SDIRK), and put
\[
 m\coloneqq 2k+\epsilon,\qquad
 \mu\coloneqq\frac1{(m+1)\binom mk^2},\qquad
 D\coloneqq d_0+d_1/M+m d_2/M^2.
\]

**Theorem 1.** If every output-supported row has at most \(k\)
strict predecessor nonzeros and \(p\ge2m+1\), then
\[
 \boxed{D\ge
 \frac{L^2}{3H^2(1+L)+2L}},
 \qquad L\coloneqq\frac{\mu}{(m+2)M^{m+1}},
 \quad H\coloneqq2^m-2.
\]
This recovers a positive cancellation obstruction at the original
order ceiling, without assuming either \(A\ge0\) or
\(A\mathbf1\in[0,1]^s\). It is not an unconditional stage-count bound.

**Theorem 2.** If \(p\ge2m+3\), let \(S\) be any subset of rows
with at most \(k\) strict predecessor nonzeros. With \(J=2^m-1\),
\[
 \boxed{
 \sum_{i\in S}u_i x_i^{2m+2}
 \le\frac{M^{2m+2}J}{\mu^2}
 \left(\frac54 Jd_0+3J\frac{d_1}{M}
          +m2^m\frac{d_2}{M^2}\right).}
\]
Thus for bounded row norms and small tall gaps, a high-clock
weighted moment must concentrate on rows with sufficiently many
nonzero predecessors. The bound controls the absolute tableau, not
the original signed abscissae.

## Proof

For each nonnegative integer \(r\), define the absolute-tableau
quadrature defect
\[
 \mathbf e_r\coloneqq B\mathbf x^{\odot r}
      -\mathbf x^{\odot(r+1)}/(r+1).
\]
Its signed-tableau analogue has zero elementary-weight average
at order \(r+2\) and zero signed square average at order \(2r+3\).
The absolute-tableau averages need not vanish. Nevertheless, each
elementary-weight difference (absolute minus signed) is nonnegative.

The square is a linear combination of three tree weights of order
\(2r+3\): the root with two bushy children (each with \(r\) leaves),
the root with one such child and \(r+1\) leaves, and the bushy tree
with \(2r+2\) leaves. Their coefficients are \(1,-2/\(r+1\),1/\(r+1\)^2\).
Dropping the nonpositive error term and applying the sharp bound
to the first and last trees gives, for (1\le r\) and \(2r+3\le p\),
\[
 0\le\frac{\sum_i u_i e_{r,i}^2}{M^{2r+2}}
 \le Q_r\coloneqq
 \left(1+\frac1{(r+1)^2}\right)d_0+
 \left(2+\frac2{r+1}\right)\frac{d_1}{M}
 +2r\frac{d_2}{M^2}.                                      \tag{1}
\]
The first tree has \(1,2,2r\) vertices at depths \(0,1,2\),
and the last has \(1,2r+2\) at depths \(0,1\). This is why
no tall gap above length two appears.

Similarly the two trees for the linear defect have depth counts
\(1,1,r\) and \(1,r+1\). Their coefficients are \(1,-1/\(r+1\)\).
The bound on the first tree dominates the bound on the second
after scaling by its coefficient. Consequently at order \(r+2\),
\[
 \left|\sum_i u_i e_{r,i}\right|
 \le M^{r+1}(d_0+d_1/M+r d_2/M^2).                         \tag{2}
\]

For a sparse row \(i\), choose a monic polynomial \(P_i\) of degree
\(k\) containing every strict donor clock among its roots, padded
with zeros. Then \(F_i(X)=(X-x_i)^\epsilon P_i(X)^2\) vanishes on
the row support. Write \(f_{ir}\) for its coefficients. The roots
belong to \([0,M]\), so \(|f_{ir}|\le\binom mr M^{m-r}\), and
\[
 (-1)^\epsilon I_i+\sum_{r=1}^m f_{ir}e_{r,i}=0,
 \qquad
 I_i\coloneqq\int_0^{x_i}(x_i-X)^\epsilon P_i(X)^2dX
 \ge\mu x_i^{m+1}.                                       \tag{3}
\]
The norm minimum in (3) is the previous monic Legendre/Radau
calculation. All integrations mean formal polynomial moments.

If all output-supported rows are sparse, sum (3) with weights
\(u_i\). The absolute bushy moment is at least \(1/(m+2)\) by
absolute-tree dominance. Since \(f_{im}=1\), (2) controls the
leading term directly. For each lower term, use weighted Cauchy
and (1), with \(\sum u_i=1+d_0\). This yields
\[
 L\le D+\sum_{r=1}^{m-1}\binom mr\sqrt{(1+d_0)Q_r}
 \le D+H\sqrt{3D(1+D)}.
\]
Here \(Q_r\le3D\) for \(r<m\) and \(d_0\le D\).
The estimate with square roots is valid in a real closure.
If \(D\ge L\), the asserted rational bound follows immediately.
Otherwise square \(L-D\le H\sqrt{3D(1+D)}\), and use \(D^2\le LD\)
to give \(L^2\le[3H^2(1+L)+2L]D\).
This proves Theorem 1, with a conclusion expressed entirely
in the ordered field itself.

For Theorem 2, (3) gives
\[
 \frac{I_i}{M^{m+1}}\le
 \sum_{r=1}^m\binom mr\frac{|e_{r,i}|}{M^{r+1}}.
\]
Square by Cauchy with the binomial weights, sum over \(S\) with
\(u_i\ge0\), extend the square sums to all rows, and apply (1):
\[
 \sum_{i\in S}u_i x_i^{2m+2}
 \le\frac{M^{2m+2}J}{\mu^2}\sum_{r=1}^m\binom mr Q_r.
\]
The stated simpler formula follows because
\(1+\(r+1\)^{-2}\le5/4\), \(2+2/\(r+1\)\le3\), and
\(\sum_{r=1}^m r\binom mr=m2^{m-1}\).
This completes the proof.

The full result is a written proof based on the formally verified
sharp tall-gap inequality. Exact rational checks of the square-gap
estimate, sparse-row polynomial identities, and the localized
inequality (including a nonzero signed square average for non-order
controls) are in `check_three_gap_sparsity.py`: 681 sparse-row
identities and 704 square-gap checks, followed by Euler extrapolation
moment controls at orders 7, 9, 11 and 13. No numerical optimizer
is used, and no claim of optimal constants is made.

## Lean certificates for both shallow defect inequalities

[ThreeGapDefect.lean](../../lean/RKCert/ReviewedNative/ThreeGapDefect.lean)
formalizes (1) and (2) in denominator-cleared form, over a linearly
ordered commutative ring. The input degree is \(r=n+1\); the vector
whose components occur in the certificate is \((r+1)\mathbf e_r\).
The exact tree orders and factorials prove the signed average vanishes
under the original `HasOrder` predicate, without postulating the
vanishing square or introducing division. The two entry points are
`order_square_three_gap` and `order_linear_three_gap`. Both derive
directly from the shared sharp depth-budget recursion; no copy of
the cancellation proof is required. The polynomial support and
monic norm steps in Theorems 1 and 2 remain written proofs.

All 20 named entries were axiom-audited on Lean 4.34.1, 4.36.0 and 4.37.1.
