# Three live residual blocks leave two local true axes, neither support works

Keep the literal real fixed-first-nine degree-seven two-print
\(12+8\) fold with individually live new weights, a sole first
new origin, four proper shared singleton labels, one proper
repeated off label \(p\), and a proper off singleton \(r\).
The preliminary actual space \(K\) has its four shared axes
and the opposite raw line on the \(p\) pair. Assume exactly
three of those **five numerical blocks** have a nonzero
restriction of the original \(\Gamma_6\). At a shared singleton
this means its single residual is live; at the pair it means
its two literal residuals differ. Ordinary order fourteen is
impossible. In particular this treats the pure-support cases
left out of the earlier mixed leaf as well as the two-shared-zero
nonflat case. No assumption on individual weight signs is made.

## Local chronology forced by actual grades

The
[original raw rank and scalar quotient
proof](../dirk14-degree-seven-two-off-repeated-exterior-final-old-cap/README.md)
gives \(W_8^0\subset K\) and strict successive inclusions from
\(W_{12}^0\) to \(W_8^0\). Since \(\Gamma_6\) is nonzero on
\(K\), their dimensions are \(0,1,2,3,4\). The defects \(D_0,D_1\)
vanish on proper rows. The three independent actual pads
\(\Gamma_6,X\Gamma_6,X^2\Gamma_6\) on the three live numerical
blocks give \(W_{10}^0\) exactly the two localized axes
at the other labels \(l,m\). \(W_9^0\) is those two axes
plus one cofactor line on the three live blocks, by the first
two pads. The possible vertical axis is kept as a physical
two-coordinate line, not a reconstructed stage.

The off singleton \(r\) is pure \(P_5\), so cannot occur in
the first four proper rows by the original degree-five donor
test. The second \(p\) copy cannot occur there either (indeed
not even fifth): adding the two **literal raw** comparisons
for a common degree-five vanishing donor hull cancels their
scalar defects through degree five in \(K\), and the positive
whole \(p\) mass would force a forbidden zero primitive.
This is the summed test in the
[nonflat one-zero
leaf](../dirk14-degree-seven-two-off-repeated-exterior-nonflat-one-zero-cap/README.md),
but needs only containment in \(K\), not nonflatness. Thus
the first four proper rows are distinct; at a local label
that happens to equal \(p\), only its earlier physical copy
can contribute.

The actual \(H=D_2\) and \(G=MH\) are supported on the
two local axes. The first proper row is the genuine
trapezoid, so has a live \(H\) height and is one of
\(l,m\). The second must be the other. Otherwise its
quadratic scalar rule is pure, and its only earlier
proper donor has nonzero tap (the integral of
\(X(X-x)\) is \(-x^3/6\)). The true \(MH\) would
then be nonzero at that outside row, contrary to
\(G\in W_{10}^0\). Write \(t,u\) for the third and
fourth proper rows, both outside these axes.
They have \(D_2,D_3,G=0\) because these vectors are
in \(W_{10}^0\).

## A single live height forces a forbidden clock

At \(t\) the pure \(P_3\) rule on \(0,l,m,t\) gives
the literal earlier taps
\[
 a_l=\frac{t^3(2m-t)}{12l(l-m)(l-t)},\qquad
 a_m=\frac{t^3(2l-t)}{12m(m-l)(m-t)} .
\]
Because \(G_t=0\), the sole live \(h=H/w\) tap must
vanish if precisely one local height is nonzero.
This gives \(t=2m\) if \(h_l\ne0\), or \(t=2l\)
if \(h_m\ne0\). Neither is possible on the actual
seven proper Lobatto clocks. The replay checks all
42 ordered distinct proper pairs at the completely
split place 1237. The usual multiplication
determinant in the finite free ordered-root algebra
transfers this unit to every real clock ordering.

## Two live heights have the independent quartic obstruction

If both heights are live, their true \(MH=0\) relation
at \(t\) makes both taps live: either zero would force
both zero and give \(t=2l=2m\). This covers both polar
numerators before any division. The actual
\(U=M(XH)\) at \(t\), divided by \(w_t h_l\), is
\((l-m)a_l\ne0\). Both \(D_4\) and \(U\) are in
\(W_9^0\), so their restrictions outside the two local
blocks are proportional by the one cofactor line.
The proportion is fixed by the true quartic defect
at \(t\) and its centered read, not an independent
parameter at \(u\).

Test at \(u\) the two actual degree-four donor
polynomials \(X(X-m)(X-t)(X-u)\) and
\(X(X-l)(X-t)(X-u)\). Only the \(l\) and \(m\) taps,
respectively, can contribute. The true \(G_u=0\)
expresses these two taps in terms of \(U_u\);
\(D_4|_{\rm outside}\) fixes its actual scalar
effect relative to that same variable. This is
exactly the pair of original scalar quartic
equations in the
[mixed proof](../dirk14-degree-seven-two-off-repeated-exterior-mixed-cap/README.md),
with labels \(p,s\) there replaced by \(l,m\).
There is no tap from a later copy and no
extra term from an already read row: the
donor polynomials literally vanish there.
The pinned computation gives their coefficient
and primitive determinant
\[
            \frac{l u^3(l-m)(l-t)(t-u)^3}{10(2m-t)}
\]
nonzero by distinctness and the proved nonpolar taps.
This transfer uses the earlier lemma only for the two
literal quartic equations and determinant; it does
not reuse its flat-pair or shared-zero hypotheses.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
