# A stage-count tradeoff for the initial cancellation-free tall conditions

The cubic-logarithmic lower bound does not require cancellation-free
paths of every paid length. In fact a tableau of asymptotically optimal
width cannot have even a moderately long cancellation-free initial
segment.

Let `d_j` be the absolute tall-tree gaps defined in
[TALL-CANCELLATION.md](TALL-CANCELLATION.md). Suppose an order-p RK
tableau over an ordered field satisfies d_j = 0 for 0 ≤ j ≤ q.
No triangularity or sign assumption is imposed.

**Theorem.** For integers N,D,T,J with
\[
512\le D\le N,\qquad 8^J\le D,\qquad
4N+T+\lfloor D/2\rfloor\le p+1,\qquad
T+\lfloor D/2\rfloor+2\le q,
\]
the number of stages satisfies
\[
s\ge T(J+1)\lfloor N/64\rfloor(\lfloor D/2\rfloor+1).
\]
In particular, for q ≤ p−1 and q sufficiently large, the bound is
\(s=\Omega(pq^2\log q)\), uniformly in p and q. Thus a family
with \(s=O(p^{3/2})\) must have
\(q=O(p^{1/4}/\sqrt{\log p})\). A cancellation-free initial
segment of linear length already forces cubic-logarithmic width.

## Proof

By the zero-gap transfer theorem the nonnegative tableau
\(B=|A|,\ \mathbf u=|\mathbf b|\) satisfies every order condition
of grade at most p and height at most q. The argument uses no
assumption on its deeper elementary weights.

Put \(\mathbf x=B\mathbf 1\), and let \(S_k\) be the support of
\(\mathbf u^T B^k\). The three weight vectors in
\[
\left(B\mathbf x^{\odot r}
-\mathbf x^{\odot(r+1)}/(r+1)\right)^{\odot2}
\]
have grade \(2r+3\) and height at most two. Adding k unary roots
to each tree increases its grade and height by k and multiplies
all three factorials by the same positive integer
\((2r+4)\cdots(2r+3+k)\). Consequently the weighted square is zero
under \(\mathbf u^TB^k\) whenever \(2r+3+k\le p\) and
\(k+2\le q\). For r=0 the defect vanishes identically.
By nonnegativity every stage in S_k has
\[
(B\mathbf x^{\odot r})_i=x_i^{r+1}/(r+1).
\]
Every stage of positive clock therefore has a normalized
nonnegative donor quadrature exact through degree 2N−4 whenever
\(k\le T+\lfloor D/2\rfloor\). A positive clock exists on S_0
by the height-one tall condition. Each positive donor coefficient
from S_k reaches S_{k+1}.

Apply the shared [geometric clock count](../../lean/RKCert/ReviewedNative/ClockPackingGrid.lean)
with empty excluded set, degree scale N, path length scale D,
T anchors and J scale intervals. The exact normalized donor
quadrature supplies all four interval witness families from
[ClockPackingTheorem.lean](../../lean/RKCert/ReviewedNative/ClockPackingTheorem.lean):
the left and right endpoint intervals of length 64/N², the
scale intervals for 1 ≤ j ≤ J (since 8^J ≤ D ≤ N), and the
N/64 seed intervals. The left-tap loss satisfies
\(64/N^2\le 1/(8D)\) because D ≤ N and N ≥512. The grid lemma
requires no reach beyond depth \(T+\lfloor D/2\rfloor\) for a
donor rule; the final endpoint need not itself donate. Its
conclusion is exactly the asserted stage bound.

For the asymptotic claim take N=floor(p/8), D=floor(q/4),
T=floor(q/4), J=floor(log_8 D). For q ≤ p−1 the two budgets
hold for all sufficiently large q, and D ≤ N need not hold if q
is close to p: replace D by min(floor(q/4),N). This is still
Theta(q). The bound follows. If s=O(p^(3/2)), then
q² log q = O(s/p)=O(sqrt(p)). For q ≤ p^(1/8) the displayed
upper bound on q holds directly; otherwise log q ≥ (log p)/8,
giving the stated upper scale. The theorem does not assert
that this bound on q is attainable.

The new argument is a written application of the existing
geometric packing theorem. It is not a new unconditional
stage lower bound. The height-restricted order transfer and
unary extension identities are separately Lean-certified
in ShallowTallPacking.lean; the full packing composition
remains written.

All four new Lean entry points pass the axiom audit on Lean 4.34.1,
4.36.0 and 4.37.1. The finite order/depth budget substitutions pass
22 exact integer tests in `check_shallow_packing.py`.

## Lean-certified donor moments

The complete algebraic transfer to the individual reachable donor
rows is now certified. In `ShallowTallPacking.lean`,
`extend_factorial` gives the common positive extension factor;
`prefixed_square_zero` uses just the three shallow tree equations;
and `shallow_live_moment` proves each denominator-cleared moment
on every positively supported row. Degree zero is the defining
row sum. In particular, the proof does not assume that the
absolute tableau satisfies any deeper order conditions.

All ten named entries pass the axiom audit on Lean 4.34.1,
4.36.0 and 4.37.1. The remaining formal integration is the
normalization of the donor rule and the existing interval-witness
packing interface.
