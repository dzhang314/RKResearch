# A paid internal gap at 13 and the exact scalar residue guard

This is a second non-arithmetic seven-node signed remainder for the
factorial-only DIRK12 width-19 search. It has a true unpaid
**internal** gap, even though the complete cubic remainder
moments are paid. It is not a completed tableau.

Take the fixed five sites \(R=\{1/6,1/4,1/2,2/3,5/6\}\)
and weight \(X(1-X)^3\). Their two-node pencil has
\[
 (m_0,m_1,m_2)=(-1/40320,-1/332640,-17/23950080),\qquad
 D=m_1^2-m_0m_2=-13/1517477068800.
\]
The exact Möbius move from the other non-AP remainder replaces
\((1/18,1/3)\) by \((q,t)=(1/9,3/2)\). The result is
\[
 C'=\{1/9,1/6,1/4,1/2,2/3,5/6,3/2\},
\]
and the signed offsets, in the same order, are
\[
 \boldsymbol\Delta=
 (-59049/1925000,\ 519/24640,\ -9472/433125,\ -127/27720,\
 -321/385000,\ -9/61600,\ 1/46200000).
\]
The numerator guard is exact, not a reduction at generally
singular cardinal formulas: all eight moments
\(\sum_{x\in C'}\Delta_x x^j=-j!/(j+4)!\), \(1\le j\le8\),
hold in \(S=\mathbb Z[1/12!]\). The sole unpaid gap in
\(\{0,1\}\cup C'\) is \(5/6-1/9=13/18\). This is precisely
the allowed simple internal collision from the pencil determinant
\(D\). In the paid four-trap continuation criterion one may put
\(1/9\) first among the remainder slots, so the top interpolation
does not need that gap. Both its own offset and the offset at
\(3/2\) are units, and their mutual gap \(25/18\) is a unit.
The clocks \(1/9,1/6,1/4\) already force any consecutive
endpoint grid containing them to have mesh denominator at least
36, so this cannot be an arithmetic-grid seed of width 13.

## A sharp scalar restriction for the two-copy route

For a 12-node scalar splice with this fixed remainder and three
other trap clocks, reduce modulo 13. The base \(\{0,1\}\cup C'\)
has exactly eight residues \(\{0,1,3,5,7,8,10,11\}\).
Anchored degree-eleven scalar quadrature needs at least eleven
residue sites, so the three head reductions must be distinct
unused labels. The two omitted labels must have the same value
of the truncated harmonic polynomial
\(\rho(a)=\sum_{j=1}^{12}a^j/j\) in the canonical F13 weight
template \(\theta+\rho(a)\). Among the five unused labels
\(\{2,4,6,9,12\}\) the only equal pair is \(2,12\).
Therefore the three head labels are forced to be
\(\{4,6,9\}\), and the actual terminal score is \(6\bmod13\).
This necessity uses no assumption that the other gaps are units.

There are exact rational scalar lifts, for example the two
literal head triples
\[
 (-1/3,-1/2,1/3),\qquad (7/18,-1/2,1/3).
\]
Integrated cardinal formulas produce all paid weights and
all twelve scalar moments, despite the one internal gap.
However, their terminal scores are respectively \(69647/1478400\)
and \(278137/6098400\), and each ratio of a head weight to its
terminal score is unpayable. All their terminal-head gaps are
units. Even the first proper trapezoid would require the literal
tap \(w_h(1-h)/(2w(1))\), from the first two pointwise
reverse moments and chronological triangularity. Thus neither
concrete scalar lift extends to the two-copy scheme, for any
permutation of its three head clocks. This does not exclude other
paid choices with the necessary head residues.

For a different inexpensive parameterization, hold two proper
head clocks \(b,c\) fixed. Put
\[
 F(X)=\prod_{x\in\{0\}\cup C'}(X-x)(X-b)(X-c),\quad
 U=\int_0^1 XF(X)\,dX,\quad V=\int_0^1 F(X)\,dX.
\]
Here the product over \(\{0\}\cup C'\) is the initial factor;
the two head factors occur once each. For the final released
head \(h\), the terminal cardinal gives exactly
\[
 \theta=\frac{U-hV}{(1-h)F(1)},\qquad
 h=1+\frac{U-V}{V-\theta F(1)}.
\]
Thus a candidate paid unit terminal score determines \(h\) by an
exact rational pencil. Paidness requires the unpaid divisor of
\(V-\theta F(1)\) to be absorbed by \(U-V\), before reconstructing
any tableau. More generally the first causal tap has
\(w_h(1-h)/(2\theta)=-(U-V)/(2\theta F(h))\), so
\(\theta\mid (U-V)\) in \(S\) whenever this tap is paid.
These are arithmetic constraints independent of a nonlinear
reverse fit.

The standalone exact replay checks the two-node move, the signed
moments, the sole internal gap, the F13 omitted-pair data,
and both actual scalar lifts. The core Lean receipt checks the
eight weighted moments and the finite omitted-pair guard on all
four listed releases. No full order-twelve claim is made.
