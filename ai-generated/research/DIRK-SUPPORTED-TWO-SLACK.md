# Supported intervals with two missing rank charges

**Independently audited written reduction.** For \(g=k-1\ge3\),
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
\(\ell\), suppress the prefix subscripts and put
\[
 H=\ker T\cap\ker D,\quad h=\dim H,\qquad K(n)=\ker(T-nD).
\]
Use the [shifted-chain determinant](DIRK-HIGHER-GAIN.md#an-invertible-rational-transfer)
with \(t=g-h\) shifts, subtracting \(H\) from the first state only.
The first \(t(\ell-g)\) rows are the constant shift equations;
the remaining \(\ell+tg-h\) primitive rows carry degree. The
endpoint losses from free first states in \(\ker T,\ker D\)
and the standard decreasing chain flag give the stated
transfer in each case:
\[
        P R(n+1)G(n)=T R(n),\qquad (T-nD)R(n)=0.             \tag{1}
\]
We use the same [proper-clock degree cap](DIRK-HIGHER-GAIN.md#a-nonzero-clock-allows-at-most-two-degrees)
and [block quotient growth](DIRK-HIGHER-GAIN.md#the-two-intervals-force-at-least-three-degrees).

## Mixed intervals with supported kernels

If both first split coordinates equal \(g\), both end kernels
are fully supported on the respective blocks, by the row-image
and row-kernel inclusions. This includes \((g,g-2)\); clock
invariance follows from the clock-invariant row image without
asserting block commutation in that shorter case.
In this section at least one block is full.

Here \(\ell\le m-g^2+2\). Also \(h<g\): the last block has
more than \(g\) physical rows when \(g\ge3\), and every proper
fiber has a nonzero column kernel by the fiber half-dimension
bound. The determinant with \(t=g-h\) has degree at most
\(\ell+tg-2g+h\) and all \(m-t\) starts are nonzero for \(t\ge2\).
At \(t=1\) its degree is \(\ell-1\), and the projected pair
count still wins because \(m-\ell>2h\).
The supported kernels give finite no-predecessor as before.
Thus a stable transfer exists. The full block earns two degrees
and the other supported block at least one by its quotient
pencil, a contradiction.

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
block; \(h\le\lceil g/2\rceil\). An invertible stable transfer
exists using \(t=g-h\) shifts. In the shifted-chain determinant
the degree after its two endpoint losses is at most
\(\ell+tg-2g+h=m-2g-h(g-1)\). If \(t\ge2\), all \(m-t\)
actual starts are nonzero after projecting the first state
modulo \(H\): otherwise all states vanish through \(b\) and the
latter two are exact successors at a proper clock, impossible.
For \(g\ge3\) the only case \(t=1\) is \(g=3,h=2\). Here the
degree is 22 and there are at least 24 nonzero starts:
projected zero pairs lie in a space of dimension
\(m-\ell+h=11\), runs have length at most two, and their union
has at least \(3/2\) times as many independent columns as pairs.
This is enough for the same decreasing chain flag, since
\(t=g-h\). No successor can land nontrivially in \(H\):
restricting to the end of the first block puts the predecessor
in its common kernel, hence it vanishes through \(b\);
its full clock image cannot supply a nonzero zero-clock axis.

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

Use the same determinant with \(t=g-h\), but at infinity
initially claim only \(t-1\) losses from \(S/(S\cap H)\).
Together with \(t\) losses at zero this leaves degree at most
\(\ell+t(g-2)-h+1\). For \(t\ge2\) all \(m-t\) starts
are nonzero, exceeding that bound by \(g-1+gh\). For \(t=1\)
the bound is \(\ell\); vanishing pairs use a space of dimension
\(g^2+g-1\), and runs have at most two pairs, so at least
\(m-1-2(g^2+g-1)/3>\ell\) starts remain (\(g\ge3\)).
There is a nonzero generic chain out of \(H\).
No generic predecessor can land nontrivially in \(H\):
\(T\ker D\cap PH=0\) since a hypothetical pair there vanishes
through \(b\) and would give \(X\mathbf u=\mathbf h\) exactly.
Since \(D\) has full row rank, the pencil kernel specializes
at infinity to \(\ker D\), where
\(\operatorname{rank}(T|_{\ker D})=g-h\). This is also the
generic rank on \(K(n)=\ker(T-nD)\), so the directness of the
sum with \(PH\) at infinity proves \(T K(n)\cap PH=0\)
generically. The ordinary
decreasing flag gives the invertible stable transfer.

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

## A valuation form of no-predecessor

Write the scalar transfer using a primitive polynomial
column \(\mathbf r(n)\) and coprime multiplier \(G=\beta/\alpha\):
\[
 (T-nD)\mathbf r(n)=0,\qquad
      \alpha(n)T\mathbf r(n)=\beta(n)P\mathbf r(n+1).
\]
Let \(H=\ker T\cap\ker D\). Assume \(P|_H\) injective, and
\[
      T\ker(T-bD)\cap PH=0\qquad\text{for }b\ne0.             \tag{2}
\]
This condition is meant also after extension to an algebraic closure.

We claim \(\mathbf r(a)\notin H\) whenever \(a-1\ne0\).
Primitivity means \(\mathbf r(a)\ne0\), so \(P\mathbf r(a)\ne0\)
if it belongs to \(H\). Put \(b=a-1\). If \(\beta(b)\ne0\),
the transfer at \(b\) forces \(\alpha(b)\ne0\) and gives the
forbidden nonzero \(T\)-image in \(PH\). Otherwise let
\(e=\operatorname{ord}_{b}\beta>0\); then \(\alpha(b)\ne0\).
The coefficients of \(\mathbf r(b+z)\) below order \(e\) lie in
\(H\), since both \(T\mathbf r\) and \(D\mathbf r=T\mathbf r/n\)
vanish to that order. At order \(e\) the pencil coefficient
\(\mathbf r_e\) lies in \(\ker(T-bD)\) (the previous coefficient
is killed by \(D\)). The transfer gives
\(T\mathbf r_e=\lambda P\mathbf r(a)\) for a nonzero scalar
\(\lambda\), contradicting (2).

In particular \(\mathbf r(0)\notin H\). A nonzero root of
\(\beta\) must put its primitive vector in \(H\) by the pencil,
so the only possible nonzero root is one. If \(\beta\) vanishes
to order at least two at zero, the pencil makes
\(T\mathbf r(0)=D\mathbf r(0)=0\), which is impossible.
If \(\beta(1)=0\), the transfer at zero gives \(\beta(0)=0\)
because \(P\mathbf r(1)\ne0\). Thus the only nonconstant
multipliers can have numerator proportional to \(n(n-1)^u\),
provided the degrees of numerator and denominator are equal
(as they are for the normalized scalar line).

## A quotient supported on the final block

Both allocations now have a scalar transfer, normalization
prefix \(b\) detecting \(W\) by the primitive, and two block
intervals \(I,J\). The first block's prefix kernel \(\ker D_{\max I}\)
is supported on \(I\). The final \(\ker D\), of dimension \(g\),
is clock-invariant, and \(H\) is its zero-clock part, supported
on \(J\). The zero fiber of \(J\) is even: in the two-short
case the one odd fiber is the proper growing clock, and in the
second-deficient case every fiber of its block is even.
On this zero fiber \(B_J\) is square zero with image and
kernel both \(H\), of dimension \(h\). In the second-deficient
case any additional final kernel dimension beyond that block
is proper, as given by the scalar leading eigenvector.

If \(h=0\), the previous root argument already gives the linear
multiplier. Suppose \(h>0\). Quotient the final prefix by \(H\)
and use primes for the induced data. This is only a projection of
the final prefix, not a deletion from the physical input bank.
Both matrices descend algebraically: \(XH=0\) and \(BH=0\)
(the primitive image is in \(W\), and its zero read through
\(b\) forces zero). No triangularity of the induced \(B'\) is
required. The projected actual inputs still span and satisfy the
compressed equations, so \(T',D'\) have full row rank.
The projection of \(W\) is injective and still detected by the
primitive through \(b\), a prefix the quotient did not change.
In particular \(\dim\ker D'=g\) and \(P'|_{\ker D'}\) is injective.

The projection of the old \(\ker D\) gives \(g-h\) independent
proper directions of \(\ker D'\). On the zero fiber of \(J\),
the quotient by \(H=\operatorname{im}B_J=\ker B_J\) supplies
\(h\) more directions, all killed by the induced \(B'\) and \(X'\).
These span \(\ker D'\); hence \(H'\) consists of just the latter
directions and is still supported on \(J\).
For detail on the support conclusion, the proper directions
vanish through \(b\) because all original end-kernel directions
did; the new zero directions do also. Thus if \(T'\mathbf v=0\)
on the end kernel, \(X'\mathbf v\in W'\) and its read through
\(b\) is zero, so \(X'\mathbf v=0\) exactly. The proper part
must vanish.

The finite no-predecessor property holds before and after this
quotient, for the same reason. If \(T\mathbf u=P\mathbf h\)
with \(\mathbf h\in H\) and \(0\ne n\) in the pencil,
restricting through the earlier block \(I\) makes both primitive
and clock reads of \(\mathbf u\) zero there. Its restriction
lies in the earlier supported kernel, hence vanishes through
\(b\). The error \(X\mathbf u-\mathbf h\in W\) with zero read
through \(b\) must vanish. A clock image has no zero-fiber
entries, so \(\mathbf h=0\). After quotienting, the argument
is identical with \(H'\) supported on \(J\) and the earlier
prefix unmodified. It uses no claim about lifting the last
input to a previous physical stage.

## Why a nonlinear multiplier is impossible

Suppose \(\beta(1)=0\). Let \(q_*(n)\) be the gcd of the projected
coordinates of \(\mathbf r(n)\). They are not identically zero
because the stable line is not contained in \(H\). The valuation
lemma gives \(q_*(0)\ne0\) since \(\mathbf r(0)\notin H\);
but \(q_*(1)=0\) since \(\mathbf r(1)\in H\).
Divide by \(q_*\) to obtain a primitive projected column
\(\mathbf s\). The descended pencil and clock equations have
multiplier
\[
               G' = G\,\frac{q_*(n+1)}{q_*(n)} .
\]
Since \(G\) has a simple zero at 0 and the new shift factor
vanishes at 0 with nonzero denominator there, \(G'\) vanishes
to order at least two there. This is intrinsic to the rational
function, so canceling common factors does not remove it.
The valuation lemma after quotienting forbids this double zero.
Hence \(\beta(1)\ne0\).

The remaining multiplier is \(G=\tau n/(n+d)\), from its
constant and subleading terms at infinity. A constant multiplier
is impossible: normalizing to a primitive polynomial column
\(\mathbf r\) of degree \(d\), the growth through both blocks
is two above its degree through the normalization prefix. On
a maximal proper row of degree \(d\), comparison of the next
highest coefficient yields \(G=\tau(1-d/n+O(n^{-2}))\).
Already the raw chain-cofactor degree \(\ell+tg-h-1\)
below bounds \(d\), and it is at most \(m-1<p\).

## The linear multiplier cannot cover the path

The \(t\)-shift chain cofactors use \(\ell+tg-h-1\) primitive
rows after keeping all \(t(\ell-g)\) shift rows. Each endpoint
loses \(g-h-1=t-1\) after deleting a column. Write
\[
           M=\ell+t(g-2)-h+1 .
\]
If \(\nu\) actual starts have higher nullity, the degree of
the primitive chain plus \(\nu\) is at most \(M\).
Indeed the exceptional sample factors divide all cofactors.
The degree of the primitive chain is at least \(d\) because
its final state uses the primitive \(\mathbf r(n+t)\).

For the surviving numerator \(G=\tau n/(n+d)\), compute the
degree of the chain explicitly.
In the primitive chain, state \(a\) is \(\mathbf r(n+a)\)
times
\[
   \prod_{i<a}\beta(n+i)\prod_{i\ge a}^{t-1}\alpha(n+i),
\]
with the first vector projected modulo \(H\).
There is no common factor in these states: at a possible root
\(-i\) of the final scalar, \(i\ge1\), use state \(i\), which
has no vanishing factor; at 0 use the first state and
\(\mathbf r(0)\notin H\). All integers compared are within
\(\pm(2m)\), paid by \(p!\). Thus the degree is \(d+t\), and
\[
           d+\nu\le m-3g-h(g-2)+1 .
\]
Now \(t\ge2\), and the least number of good path edges
covered by the good chains is \(m-1-\nu\): each distinct
additional good starting slot adds at least one edge to the
union. Removing the first edge \(n=2\) cannot lose more than
one vertex (every remaining endpoint of that chain still has
its next edge). This allows reading predecessors. Recover the
unprojected first state of each good chain by its preceding actual clock step,
using just its predecessor's first \(b\) coordinates. The
predecessor agrees there with the scalar prediction, since
when the successor agrees modulo \(H\) their difference is
in the common kernel through the first block, supported
strictly after \(b\).

At least \(m-2-\nu\ge d+3\) aligned edges remain, with literal
nonzero scalar multipliers at those indices and their
predecessors. The [linear-multiplier continuation](DIRK-THIRD-GAIN-18.md#linear-multiplier-extend-the-whole-sampled-path)
applies with any number of tail rows, without a nonzero-clock
assumption there. At a zero row with zero diagonal, the
predecessor difference again vanishes through the first \(b\)
rows. Thus all retained columns fit the same polynomial span,
of dimension at most \(d+1\), and at most \(\nu+1\) full columns
remain unaligned. The rank is at most \(d+\nu+2<m\).
This closes both scalar configurations. All remaining two-slack counterexamples would
therefore have the first-deficient split stated at the outset.
