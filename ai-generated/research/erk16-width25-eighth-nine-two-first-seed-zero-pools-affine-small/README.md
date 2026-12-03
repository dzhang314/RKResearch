# The small zero-pool affine branch: exact Gaussian and Lobatto stops

Assume an original strictly explicit width-25 order-sixteen
tableau with eighth pure rank nine and two genuine numerical
first-seed labels. Assume the original \(E_7\)-restriction is
uniform on each full physical first-seed fibre. On its
[exact double reconstruction](../erk16-width25-eighth-nine-literal-two-first-seed-labels-complete/README.md)
let \(I=\operatorname{supp}h\) and let \(H\) be the literal
coordinate space on nonorigin sites where \(h=\beta=0\).
Assume no live \(\beta\)-site occurs strictly after the
last nonzero \(h\)-site, every signed numerical \(h\)-pool
vanishes, and the actual positive fourth fit \(Q,P\) has
\(P\ne0\) and \(|I|+\dim H\le15\).

Then this branch is impossible over every **ordered field**.
Without ordering, the two sharper statements below hold
in characteristic zero and characteristic \(103\): the
eight-ordinary-pool case is impossible, and so is the
nine-ordinary-pool case with both endpoint pools. No
unordered claim is made for the nine-pool no-unit case.
Neither \(P=0\), zero fourth fit, nor the genuinely
nonuniform \(E_7\)-fibre chart is handled by this proof.

## 1. The literal mask and exact physical budget

The cyclic row retains at least six numerical labels.
Zero signed \(h\)-pools cost at least two physical sites
per label, so \(|I|\ge12\).
The [actual low-fit proof](../erk16-width25-eighth-nine-two-first-seed-double-crop-low-fits/README.md)
with the full-fibre weighted transfer gives
\(\dim H\ge3\), a one-dimensional fourth fit, and
\[
                   h w=hQ(y),\qquad \beta w=hP(y),\qquad
               w\in F_4,\quad \deg Q\le4,\quad\deg P\le1 .
\]
Consequently \(|I|=12,\ \dim H=3\), with eight physical
positions outside \(I\) and the blind axes. Positivity
forces \(f_4=4\) and \(H=F_4\cap H\), by the
[blind-three geometry](../erk16-width25-eighth-nine-four-first-seed-sites-blind-three-positive/README.md#1-the-genuine-forward-mask-and-the-true-contrast).
It also gives the actual forward mask
\(\theta=q(c)-w-g\), \(q(X)=Q(1-X)\), \(g\in H\) clearing
the blind values. The degree-two forward primitive
correction lies in \(F_7\), zero on every live off-\(I\)
receiver by the true uniform-weighted product with \(E_8\).
The actual reverse port for \(V_0=\beta Q-hP\) is paid
off \(I\) for ordinary and signed degrees at most \(6,3\).
The weighted contrast \(YV_0\) has at least five numerical
labels by the same terminal-independent weak-four exit.

If \(q(0)=0\) and the origin cannot carry a separate
nonzero \(\theta\)-read, the true forward cubic gate
already applies. In fact after the literal mask there
is no such read when \(q(0)=0\): the original pure
values vanish at the origin, and the mask has only
\(q(c_i)\) at every other live off-\(I\) site.
Choose the first two distinct nonzero numerical
\(\theta\)-support clocks in physical order, using the
unit as a true forward receiver if warranted. The
unmasked \(1,X,X^2\) and then masked \(X-u,X(X-u)\)
tests give the paid cubic gate on \(q/X\), as in the
seed-origin argument of the blind-three proof.
In particular the original origin cannot belong to
\(I\), because there its true pure \(w\)-value would
force \(Q(1)=0=q(0)\).

A numerical ordinary pool means the actual signed sum
of \(\beta\) at that label. A nonzero pool with no live
off-\(I\) contribution forces \(Q=P=0\) there, by
pooling \(\beta Q=hP\) on \(I\) and using the zero
signed \(h\)-pool. There is at most one such pool
because \(P\) is nonzero affine. At least eight
nonzero ordinary pools are necessary by the original
unchanged scalar quadrature through exponent fifteen
(the ordinary Cauchy obstruction to a hull of degree
at most seven). At most eight can have exterior
contributions, since there are only eight physical
positions there. Thus the ordinary numerical count
is exactly eight or nine.

## 2. Eight ordinary pools: paid Gaussian hull, no actual unit donor

If there are exactly eight nonzero ordinary pools,
their monic hull is shifted Legendre degree eight:
its eight zero moments follow from the actual scalar
quadrature, and uniqueness is the paid Cauchy Gram on
degrees up to seven. In particular neither endpoint
\(y=0,1\) is a nonzero ordinary pool.

If all eight pools have exterior contributions, all
eight available physical positions are representatives
of those distinct proper pools, so no actual exterior
unit is possible. If just seven pools are exterior,
their seven physical representatives leave one spare
position outside \(I,H\). The original origin is
off \(I\) by Section 1 and cannot represent a nonzero
pool at \(y=1\). It is therefore precisely the spare
position. It must have \(\beta_o=0\):
if it were live, the other seven exterior sites are
already occupied by distinct proper pools, so the
signed \(\beta\)-sum on \(I\) at one would be
\(-\beta_o\ne0\) to cancel its zero total pool.
Pooling \(\beta Q=hP\) on \(I\) then gives \(Q(1)=0\)
and hence \(P(1)=0\) at an actual \(h\)-site.
But the eighth, wholly seed-only, nonzero ordinary
pool is a proper label \(\xi\ne1\) with \(P(\xi)=0\),
contradicting the nonzero affine \(P\).
Thus again there is no actual exterior unit.
In particular \(V_0\) and \(YV_0\) have identical
support with nonzero reflected labels.

The physically last and last-different contrast at
\(v,r\) now give the exact unweighted three and two
stops, at multipliers \(1,Y,Y^2\) and
\(Y-v,Y(Y-v)\), with degrees \(6,3\). The
[unweighted determinant](../erk16-width25-eighth-nine-four-first-seed-sites-blind-four-ordered/README.md#2-the-positive-quadratic-after-exact-normalization)
forces \(10r^2-15rv+6v^2=0\); the normalization
uses only \(v\ne0,\ r/v\ne0,1\).
This is already impossible over ordered fields.
For characteristic zero without ordering and for
characteristic \(103\), use instead the exact
Gaussian grid replay below: no two distinct roots
of shifted \(L_8\) satisfy that homogeneous equation.

## 3. Nine ordinary pools: the endpoint guard earns Lobatto

If there are nine nonzero pools, exactly eight are
exterior. The eight physically available exterior
positions are all live, with distinct numerical
labels and nonzero ordinary pools. The origin is
exterior by Section 1 and therefore pays the actual
pool at \(y=1\). The ninth ordinary pool has no
exterior contribution and is a common root \(\xi\)
of \(Q,P\), distinct from all eight exterior labels.
Also \(Q(1)\ne0\), since otherwise Section 1's
forward cubic argument applies at the live exterior
origin. Thus the origin is true contrast.

If no exterior physical site has reflected clock
zero, then the unweighted support again has only
nonzero labels. The same 3+2 reverse-stop determinant
excludes this layout **over ordered fields only**.
No fixed Lobatto model is asserted in that layout.

If there is an exterior reflected-zero site, the
exact occupied-position count makes its pool
nonzero. Thus the actual nine nonzero ordinary
pools include both endpoints, and the common-root
pool \(\xi\) is proper. Write their monic hull
as \(Y(Y-1)Z_7(Y)\). The genuine ordinary scalar
moments through exponent fifteen give the seven
\(Y(1-Y)\)-weighted zero moments on \(Z_7\) through
test degree six. The monic \(Z_7\) is the monic
shifted \(L_8'\): it has those moments by
integration by parts against \(L_8\).
For uniqueness, a possible difference \(p\)
of degree at most six gives \(Y(1-Y)p\) of degree
at most eight orthogonal to all degrees through six
for the ordinary weight. It lies in the span
of \(L_7,L_8\) by the paid ordinary Cauchy test
and the two genuine Legendre degrees.
Both endpoint values vanish, so both coefficients
vanish by \(L_7(0)=-1,\ L_8(0)=L_7(1)=L_8(1)=1\)
and the unit 2. This proves the Lobatto hull
without an ordered argument. All moments and
differentiations here have paid denominators.

Let \(u,z\) be the first and last proper forward
contrast clocks in physical order.
They exist and are distinct because there are
at least five numerical contrast labels including
the distinct original origin.
If the unique unit gives a nonzero \(\theta\)-read
and is physically before \(u\), use \(X,X^2\) at
the unit itself to obtain the two full-interval
forward moments of \(Xq,X^2q\). At the last
proper contrast \(z\) the unweighted reverse support
has no later site: the only additional possible
unit is earlier. The three unweighted reverse
tests \(1,Y,Y^2\) are paid there, so the
[early-unit determinant](../erk16-width25-eighth-nine-four-first-seed-sites-blind-three-positive/README.md#4-the-lone-interfering-unit-both-physical-chronologies)
is \(-(v-1)^6/9\ne0\) with \(v=1-z\).
Thus this early-unit layout is impossible.

Otherwise the unit contributes no earlier forward
read at \(u\), so the true \(X,X^2\) masks earn
the two outer forward tests at \(u\). The true
weighted reverse support has no unit, so the
ordinary two outer reflected tests at \(z\) are
paid. Finally \(q(1-\xi)=0\). The three proper
forward values \(u,z,1-\xi\) are distinct fixed
Lobatto roots: the last belongs to a wholly
seed-only pool, unlike the first two.
These are the five homogeneous scalar rows tested
by the Lobatto replay below. Their determinant
is nonzero in characteristic zero and \(103\),
contradiction.

## 4. Exact replay and the two field transfers

Run python3 -B replay.py with python-flint.
At 103 and 1033 it obtains all eight distinct
Gaussian roots in the advertised finite splitting
extensions and checks the 56 ordered pair tests
directly. It also obtains all seven distinct
proper Lobatto roots in the advertised splitting
extensions and checks the five homogeneous
outer/evaluation rows at every one of the
210 ordered triples of distinct proper roots.
No sign or root ordering is assumed in these
finite checks.

At characteristic 103 the finite splitting
checks exhaust the geometric roots, so they
apply over every extension. In characteristic
zero the corresponding fixed polynomials have
leading coefficients units at 1033 and separable
reductions there. Every actual point in their
splitting field is integral at a place over 1033,
and distinct roots have distinct reductions
because the full reduced polynomial is simple.
The homogeneous Gaussian pair expression and the
Lobatto determinant use only paid denominators
and the proper fixed roots. Their nonvanishing
in the finite splitting fields proves their
nonvanishing over characteristic zero before any
tableau coefficient is specialized.
This is not a transfer for the nine-pool chart
where one endpoint is missing.

Thus the complete small no-late affine branch
is excluded over ordered fields. The two
fixed-grid subcases are also excluded in the
other stated fields, separately.
