# A signed scalar attachment with seven actual rows for the null-restore fold

This exact partial real DIRK14 construction uses the new
[eight-old null-restore architecture](../dirk14-eight-old-null-restore/README.md).
It pays degree-thirteen scalar quadrature and the first seven
actual reverse rows. It is not a width-twenty tableau.
The eighth row fails at every unused label for this fixed
scale; a later continuous-branch calculation changes the scale.

## The literal seven existing reverse rows

Use the [seven-row entrance of the width-18 fold](../dirk13-eighteen-repeated-pair-real/README.md),
with the three normalized arrays \(Y,g,h\) in the source.
The first six physical rows are the exact quadratic-field
rows there. At seventh use its smaller fifth proper contact
\(v\) and the exact height \(-I(v)/A(v)\), in the source's
polynomial notation. Scalar degree five plus \(g\) are
seven independent physical inputs: six scalar labels
are distinct and \(g\) separates the pair. So these actual
targets choose a unique causal seventh row.

For completeness, the two additional marked equations
here are exact, not inferred from interval containment.
Let \(P\) be the degree-four representative of the first
six \(h+\kappa g\) values from that source, and \(M\) the
hull of their five different labels. On those inputs
\(Xh+\kappa g\) is \(XP\) because \(Xg=g\). At the seventh
row, the scalar \(M\)-read gives its self \(d\) by
\(dM=JM+hT(M)\). The two marked comparisons after
subtracting their scalar representatives have self
surpluses \(h-P\) and \(X(h-P)\); the adjusted right sides
are \(V_0=h(Q_0+\kappa-T(P))-JP\) and
\(V_1=h(R+\kappa-T(XP))-J(XP)\).
Their difference \(V_1-X V_0=-h A-I\), using the source's
\(A,I\), is zero by the selected height.
For the first comparison multiply
\(M V_0-(JM+hT(M))(h-P)\) by \(A^2\).
Substitute \(h=-I/A\); the result is minus the source's
coefficientwise exact squared eliminant, zero at \(v\).
Both \(M(v)\) and \(A(v)\) are live. Thus all 63 scalar and
marked comparisons on these seven rows hold exactly.

## Exact affine scalar solve and signed roots

Fix the older scale \(1/3\), with weighted old reflected
clocks \(1,2/3\) and first-forward new clock \(1/3\).
Take the inherited late scale \(\eta=61/100\).
There are five already prescribed proper labels \(X_i=\eta Y_i\)
with pooled normalized heights \(h_i\ne0\): use half the
second height at the pair, because its two physical
weights will be equal shares. Let \(E\) be their monic
hull, \(B_3=(X-1)(X-2/3)(X-1/3)\), \(W=XB_3\), and
\(L\) a monic quartic of four further proper labels.
The scalar hull is \(\Omega=WEL\), of degree thirteen.

Set \(U(X)=\eta^3(\alpha+\beta X/\eta)\).
The desired five true cofactor matches are
\[
 m_i=\int_0^1\Omega(X)/(X-X_i)\,dX
       = X_i U(X_i)/h_i .
\]
By the five cardinal interpolants, they are equivalent to
\[
 \int_0^1 W(X)L(X)X^j\,dX
   =\sum_i \frac{Y_i(\alpha+\beta Y_i)}{h_i E_Y'(Y_i)}
                  (\eta Y_i)^j,\qquad 0\le j\le4,
\]
where \(E_Y\) is the normalized five-label hull. Also
impose \(\int\Omega=0\). These are six affine equations
in the four lower coefficients of \(L\) and \(\alpha,\beta\).
They have a unique exact real solution by the strictly
live matrix determinant. The four disjoint rational
sign brackets and derivative tests in the replay give
simple real roots near \(.07019,.25186,.35929,.89041\).
All thirteen numerical labels are distinct.

The actual scalar weights are their degree-twelve cardinal
integrals; they are signed and all nonzero. The exact
\(\int\Omega=0\) also integrates degree thirteen, by dividing
a polynomial of that degree by the monic \(\Omega\).
At a late proper label take its normalized height to be
\(X_i U(X_i)/m_i\), as in the matches. If \(B_2=(X-1)(X-2/3)\)
and \(L_{10}\) is the hull of all ten proper late labels
(including \(1/3\)), the actual pooled product of its
scalar weight with normalized height is
\[
                 \frac{U(X_i)}{B_2(X_i)L_{10}'(X_i)} .
\]
At the repeated label use equal nonzero scalar shares;
the true \(g\) values are opposite there so that raw
\(G\) remains a local difference. The two prescribed
nonzero old weights are on the literal old clean copies.
The formula pays the five weighted height matches while
keeping the actual physical rows from the previous section.

The scalar order-fifteen witness
\(15\sum b_iX_i^{14}-1=-15\int X\Omega\) is strictly positive
near \(2.490831984699\times10^{-7}\).
This is a scalar comparison, not an order claim.

## Eighth failure at this fixed scale

For any next unused label (converted back to normalized
units \(t\)), the old representatives \(p_0,p_1\in P_5\)
of \(h+\kappa g,Xh+\kappa g\) are their unique interpolants
on the six old numerical labels. They agree on both
copies. At candidate height \(h\) define
\[
 \begin{aligned}
 E_0&=h-p_0(t),&E_1&=t h-p_1(t),\\
 V_0&=h(Q_0+\kappa-T(p_0))(t)-Jp_0(t),&
 V_1&=h(R+\kappa-T(p_1))(t)-Jp_1(t).
 \end{aligned}
\]
The actual two marked comparisons require one common
self \(d\) with \(d E_0=V_0,\ d E_1=V_1\).
The cleared test \(V_0E_1-V_1E_0=0\) is necessary even at
a zero self or surplus. Each of the five possible next
labels has a strict nonzero enclosure. Thus this particular
scalar rule genuinely attaches the first seven rows only.

    PYTHONDONTWRITEBYTECODE=1 python replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS

An optional argument selects the research directory holding the
width-18 source. The arithmetic requires SymPy and python-flint.
