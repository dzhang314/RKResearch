# Twenty real DIRK stages of order thirteen with the order-14 scalar bush paid

This is a distinct literal twenty-stage real ordinary DIRK tableau of
**exact order thirteen**, using the same old Jacobi bank and selected
last-clock shape as the [earlier real order-thirteen witness](../dirk14-degree-seven-half-trapezoid-local-origin-order13/README.md).
Its scalar rule is exact through degree **thirteen**, unlike that
predecessor. An original mixed order-14 condition still fails:
\[
 112\,b^{\mathsf T}c^5 A(c^7)-1
       \in(-0.000340366597,\,-0.000340366596).
\]
This proves exact order thirteen and does **not** improve the real
DIRK14 stage bound or the existing 18-stage DIRK13 upper bound.
The independent replay checks all 20,299 original rooted conditions
through thirteen on the new literal matrix.

## Scalar extension with two causal clocks

Use the same exact real two-coordinate contraction for the freely
selected old measured clock \(v\) and the last proper new clock \(z\),
and the same actual penultimate-clock equation for \(x_6\). These
certificates from the predecessor are rerun, including the old
weighted row construction and all pivots. Reflect the clock by
\(X=1-c\), and write \(B(X)\) for the monic five-clock measured old
hull, whose sites include \(0,1,v\). Keep \(x_i=i/7\) for
\(i=1,2,3\), but replace the next **two** physical proper reverse
clocks \(x_4,x_5\).

Let \(F\) be the monic ten-site hull of the five measured old values,
\(x_1,x_2,x_3,x_6,z\). If \(m_j=\int_0^1 X^j F(X)\,dX\), solve
\[
 \begin{pmatrix}-m_1&m_0\\-m_2&m_1\end{pmatrix}
 \binom{s_*}{p_*}=\binom{-m_2}{-m_3}.
\]
The replay verifies a live pivot and \(0.361<s_*^2-4p_*<0.363\).
Take \(x_4<x_5\) to be the two real roots of
\(X^2-s_*X+p_*\); the checker isolates them in
\((0.155,0.156)\) and \((0.756,0.758)\). These names indicate
their physical slots; no increasing numerical order of the earlier
clocks is required for triangularity.

The twelve distinct measured sites have exact cardinal weights.
Their full monic hull \(F(X)(X^2-s_*X+p_*)\) integrates to zero
both alone and after multiplication by \(X\), by the defining
linear system. Division of any degree-at-most-thirteen polynomial
by this hull leaves a degree-at-most-eleven remainder and a
quotient of degree at most one. The scalar rule therefore integrates
it exactly. The actual mass at the shared \(X=0\) is still split
equally between the old copy and the physical first reverse origin.
Every individual old/new weight used for a diagonal conjugation is
strictly nonzero in the replay.

## Why the original order certificate still applies

The new reverse rows use the same graded construction and all
physical row checks as the predecessor. In that construction the
original \(D_3\) target only needs to lie in \(\theta P_2\) with
its first two physical heights prescribed. Here take the affine
interpolant of those actual two heights, so in fact
\(D_3\in\theta P_1\) and \(D_3\perp BP_4\). The third physical
row is solved with that target, rather than assuming its height
zero. The fourth original null tap still pays the true \(MD_2\)
height, and the four actual starting proper rows still calibrate
the actions of \(M(\theta P_2)\) in \(\theta P_3\).

The proof of the fifth omitted feature read depends on \(x_6,z\)
and the true degree-twelve hull moment, not on the old fixed
choices of \(x_4,x_5\) or the third \(D_3\) height. More explicitly,
on the first five proper sites the unique feature relation has
the form \(p+(\theta/w)q\), with \(p(0)=0\). The two cardinal
relations for its lower part and the independent primitive
relation are paid by the same previously certified penultimate
cubic. The scalar corrections they use still have degree at most
three in the marker, and the checker again verifies the six-row
minor and every actual fifth read. At the last proper row the
same two earlier contracted contacts pay the two old orthogonal
\(D_4\) directions. The unique last physical null tap pays the
remaining one. Their derivation uses the degree-twelve hull moment,
which is included in the new degree-thirteen rule. All chronologically
used pivots and the three actual \(D_4\) tests are rechecked.

Thus the original graded residual containments, reflected
integration-by-parts identities, and one-heavy-child induction
of the predecessor apply with the same or stronger input
conditions. This gives exact rooted order through thirteen; interval
containment of the full census is an independent check, not the
reason a rooted error is exactly zero.

For failure at order fourteen take a root with five leaf
children and one child with seven leaf children. Its elementary
weight is \(b^{\mathsf T}c^5 A(c^7)\); its required value is
\(1/(14\cdot8)\). The strict outward residual above is computed
from the actual new matrix and makes this a nonzero ordinary
defect. It is not the former scalar-bush defect.

## Replay

The only direct executable dependency is the immutable
earlier order-thirteen replay (its manifest is pinned to
`0dbd3436f432cf518b0ceb4969c2fd72b38cf52012143954010bcde3e04bdef9`).
The new verifier checks the exact source hash before applying
the displayed scalar and affine-target substitutions in memory,
reruns all necessary predecessor checks, and checks the census.
The inherited old-bank dependency chain is unchanged.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
