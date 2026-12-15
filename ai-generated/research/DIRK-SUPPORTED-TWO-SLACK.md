# Supported intervals with two missing rank charges

**Independently audited written reduction.** For \(g=k-1\ge2\),
put \(N=2k^2+k-3\) and \(m=N-1=2g^2+5g-1\). Suppose the
isolated-origin compression of a lower triangular word-order method
at \(j\to j+1\) gives an anchored bank of width \(N\) with at most
\(g\) errors. Then its **first** central plateau must have internal
split \((g-1,g-1)\).

This is a restriction on a possible counterexample, not an improved
unconditional gain threshold. For an actual tableau the bank is paid
at \(p\ge2m,\ m\le j\le p-m\) over any field with \(p!\ne0\),
using the same shifted Cauchy pairing and isolated origin as in the
[higher-gain argument](DIRK-HIGHER-GAIN.md#reduction-to-two-intervals).
There is no physical index-zero sample or ordered-field assumption.
For \(g=2\), the [grade-eighteen block geometry](DIRK-THIRD-GAIN-18.md#1-the-compressed-bank-and-its-intervals)
supplies the same allocations and the specified both-full crop.
We write \(P_i,T_i=P_iX_i,D_i=P_iB_i\) for the physical prefix
annihilator, clock read and primitive read. An error is detected
by the primitive once \(W\to W_i\) and \(D_i|_{W_i}\) are injective.
The compressed physical identities, for a basis of \(m\) columns, are
\[
 \mathbf p_1\in\operatorname{im}X+W,\qquad
 \mathbf p_{a+1}-X\mathbf p_a\in W,\qquad
 (a+1)B\mathbf p_a-X\mathbf p_a\in W .
\]
The last holds also at \(a=m\).

The two-slack ledger comes from the [anchored count](ANCHORED-CHRONOLOGICAL-RANK.md).
The central gains are at most \(2g\) each. The two losses in the
whole count cannot skip either of those levels. The preceding
threshold forces \(\dim W=g\) exactly. If a central
gain is \(2g-2\), its internal split is either \((g,g-2)\) or
\((g-1,g-1)\). We first dispose of the supported mixed intervals,
then show why the two remaining supported configurations cannot
complete even a scalar rational transfer.

For the prefix ending at the second central block, of length
\(\ell\), use the notation \(P,T,D\) without subscripts and put
\(H=\ker T\cap\ker D\), \(h=\dim H\). The
[common entrance](DIRK-TWO-SLACK-TRANSFER.md#common-entrance)
supplies an invertible stable transfer in each case with \(h<g\).
Use the same [proper-clock degree cap](DIRK-HIGHER-GAIN.md#a-nonzero-clock-allows-at-most-two-degrees)
and [block quotient growth](DIRK-HIGHER-GAIN.md#the-two-intervals-force-at-least-three-degrees)
to reduce its rank.

## Mixed intervals with supported kernels

If both first split coordinates equal \(g\), both end kernels
are fully supported on the respective blocks, by the row-image
and row-kernel inclusions. This includes \((g,g-2)\); clock
invariance follows from the clock-invariant row image without
asserting block commutation in that shorter case.
In this section at least one block is full.

Here \(\ell\le m-g^2+2\). The final kernel has a proper
direction if the last block has more than \(g\) rows: there
are at most \(g\) zero clocks and every proper fiber
contributes a nonzero column kernel by the fiber bound.
The final zero block at \(g=2,\ h=2\) is excluded by the
common entrance rather than a transfer. In the other cases,
a full block earns two degrees and the other supported
block at least one by its quotient pencil, a contradiction.

## Rank-two transfers cannot use two short intervals

In the two-short allocation both central \(\kappa\)-gains are
\(2g-1\), with internal splits \((g,g-1)\); all remaining count
entries and intervals are saturated. The two error-detection
properties from the higher-gain argument hold through
\(b=g^2+g\), and their final prefix has \(\ell=g^2+5g-1=m-g^2\).
Each central block \(L\) preserves its clock fibers and is square
zero of rank \(g-1\), with
\[
 \ker B_L/\operatorname{im}B_L\quad\text{of dimension one}.
\]
For the fiber assertion, there is exactly one odd fiber because
the sum of the half-dimension bounds is saturated. On each even
fiber, the row kernel and image directions already fill the same
space. The additional dimension of the invariant row kernel must
be in the odd fiber, so on it too the block maps into the
corresponding fiber image. Its column kernel extended by zero
earlier is all of the end's \(\ker D\). The one-dimensional
displayed quotient is on the odd fiber.

Here \(H\) is the zero part of \(\ker B_J\) on the second
block; \(h\le\lceil g/2\rceil<g\) for \(g\ge3\).
For \(g=2\) a length-three block would need three zero labels
to have two zero kernel directions; there are at most two.
The common entrance now gives the transfer, using the
earlier supported end for the predecessor test.

Normalize the transfer through \(b\).
If its rank is \(r\ge2\), the block map
\(A:\ker D_b\to\mathbb F^I/\operatorname{im}B_I\) in the
higher-gain proof sends its \(r\) independent leading columns
injectively. They cannot all land in the one-dimensional
\(\ker B_I/\operatorname{im}B_I\). Thus multiplying the
first block pencil by \(B_I\) earns degree two on a proper
clock, and the second block earns at least one further degree.
This contradicts the proper-clock bound of two. Consequently
the stable transfer has rank one, and the \(t\)-shift chain
with first state modulo \(H\) has generic nullity one: the
stable start flag is already stationary at step \(t\),
and subsequent states are uniquely determined by \(P\).

The scalar transfer gives a primitive polynomial column
\(\mathbf r(n)\), of degree \(d\), and coprime multiplier
\(G=\beta/\alpha=\tau(1-d/n+O(n^{-2}))\) with \(\tau\ne0\).
The degree through \(b\) is \(d-2\). Each block grows by
exactly one degree, and the leading growth is on its odd
fiber at the proper clock \(\tau\), by the nonzero leading
class in the displayed block quotient. In particular the
final zero fiber is even, so \(h\le\lfloor g/2\rfloor\) and
\(t\ge2\) for \(g\ge3\).

## The second-deficient allocation has the same scalar reduction

Suppose instead the first central block is full and the second
has internal split \((g-1,g-1)\). All other levels are saturated,
so the normalization \(b\) and \(\ell=m-g^2\) are unchanged.
The second block supplies a clock-invariant supported subspace
\(S\subset\ker D\) of dimension \(g-1\); split equality
makes its fibers even, just as on a full block. Every vector
in \(\ker D\) still vanishes through \(b\), by restricting to
the end of the full first block. Hence \(H\) is its zero-clock
part. Since \(S\) is codimension one in \(\ker D\) and has at
most \(\lfloor g/2\rfloor\) zero directions, \(h<g\).

The common entrance applies with the one fewer infinity
loss from \(S/(S\cap H)\). For its finite predecessor test
use the end of the first full block: its zero fiber has
primitive image equal to kernel. Full clock invariance
of the final kernel is not needed at this step.

Its rank is at most one. Indeed normalize at the first
block's start. For rank \(r\), applying \(B_I\) to the full
block equation makes its proper-row leading matrix at degree
two have rank \(r\), by injectivity of \(B_I A\) on the prior
leading \(r\)-plane. This also makes \(G_\infty\) invertible
by the transfer on those proper rows, so zero rows remain
regular and no proper row exceeds degree two. Thus the final
leading plane is in \(\ker D\) and projects with rank \(r\)
through the first block. That projection has rank at most one
because \(S\) is supported on the second block.

For the scalar transfer its degree-two leading vector is a
proper-clock eigenvector in \(\ker D\) not in \(S\), by (1)
and its nonzero first-block read. This restores full clock
invariance of the end kernel. Therefore \(H\subset S\), with
support on the second block, and finite no-predecessor follows
from the first full block just as for two short intervals.
The preceding two-short and second-deficient configurations now
have the same scalar analysis.

## The shared scalar exit

In both remaining allocations the clock-invariant final kernel
is fully supported after \(b\), its zero part \(H\) is on the
last block's even zero fiber, and the first block has supported
end kernel. The primitive image of that final zero fiber is
\(H\). These are the hypotheses of the
[supported numerator argument](DIRK-TWO-SLACK-TRANSFER.md#discharging-the-numerator-hypothesis),
which rules out a numerator other than a multiple of \(n\).
The [shared scalar obstruction](DIRK-TWO-SLACK-TRANSFER.md#the-shared-scalar-obstruction)
then rules out the actual sample bank. No dead-axis quotient,
valuation continuation or separate primitive-chain degree is needed.

Only the first-deficient allocation remains; see the
[preceding-plateau proof](DIRK-ALL-FIRST-DEFICIENT.md).

[Earlier expanded proof](https://github.com/dzhang314/RKResearch/blob/0fb4f1030ad4203bb286282fedb5dfc6b2157e37/ai-generated/research/DIRK-SUPPORTED-TWO-SLACK.md).
