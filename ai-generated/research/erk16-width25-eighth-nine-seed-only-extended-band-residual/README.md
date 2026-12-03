# The extended seed-only bands reduce to a five-degree fit in seventeen physical seeds

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen in characteristic zero or
characteristic \(103\). Use actual pure and full spaces \(F_j,E_j\)
in rooted grade \(j\) (size minus one), \(c=A\mathbf1,\ y=1-c\),
\(N=A^{\mathsf T}\), \(s=Nb-yb\), and \(d=2N(yb)-y^2b\).
Assume \(f_8=9,\ s=0\), at least fifteen distinct numerical
quadratic seed labels, and an entirely seed-supported
\(E_8^\perp\). Assume one of the two extended-band forms
\[
                  E_8^\perp=gK[Y]_{\le6}(y),\qquad
                      d=g D(y),
\]
where \(D=1\) or \(D=Y-\xi\) for a clock \(\xi\) not among
the seed labels, and \(g\) is supported on precisely those
original physical seeds. These are the polynomial and
unshared divided forms of the [activated extra classification](../erk16-width25-eighth-nine-seed-only-activated-extra/README.md), not the localized extra shape.

Then a survivor has exactly seventeen physical seeds,
a rank-two fifth polynomial trace \(Dw\) on the original
seeds, and three nonorigin blind rows outside the seeds.
Its genuine effective fit has three or four distinct
numerical contrast labels. With three, the original
origin must satisfy \(d_o=b_o=0\) and the effective
polynomial does not vanish at \(1\). With four the roles
are saturated. This is a necessary-case theorem, not a
width-25 exclusion. No vanishing signed \(d\)-pool is used.

## 1. Keep the seed numerator and its two paid port budgets distinct

By the [seed-only minimum physical theorem](../erk16-width25-eighth-nine-seed-only-sixteen-physical/README.md)
the physical seed count \(m\) is at least seventeen.
Every offseed original axis lies in \(E_8\).
In particular the literal terminal earns \(f_5=5,f_6=6,f_7=7\)
and the exact two single \(Y\)-spans. Every \(bw\) with
\(w\in F_7\) is seed-supported by its paid \(E_8\) product.

For \(w\in F_5\), the row \(dw\in E_8^\perp\)
gives the actual polynomial trace
\[
                       D(y_i)w_i=Q_w(y_i)
                         \qquad (i\text{ a physical seed}),\qquad
                       \deg Q_w\le6 .
\]
The division is only by \(g_i\ne0\) at those seed
sites. The factor \(D(y_i)\) is nonzero there,
so the zero trace has the same physical kernel
as the ordinary seed restriction. If the fifth
trace were zero, the whole \(F_7\) would be
seed-null by the two clock spans and lie in
the compensated blind carrier \(\mathcal H\).
Exactly the zero-fit part of the seed-only
minimum physical theorem then contradicts
the first four literal receivers: \(\mathcal H\)
is pure in \(E_8\), and the common projected
image has too small a rank. This use needs no
nonzero ordinary polynomial fit.

Let \(r>0\) be the trace rank on \(F_5\).
The \(F_6\) trace is its \(Y\)-span with one
new top degree by degree-seven separation
on the distinct seed labels. Thus both
trace kernels coincide, are invariant under
\(Y\), and have rank \(5-r\). The
[original paid outgoing gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
at grade five gives \(5-r+3\le6\), hence \(r\ge2\).
The same top-degree comparison gives the
consecutive trace basis \(Q_0K[Y]_{\le r-1}\)
with \(\deg Q_0\le7-r\). The kernel lies in the
compensated blind carrier \(\mathcal H\) on the
original nonorigin nonterminal zero-\(d\),
\(yb\)-zero rows and the terminal. Thus its
physical blind count \(h\) satisfies \(h\ge5-r\).

Choose actual fifth lifts \(w_j\) of \(Y^j Q_0\)
for \(0\le j<r\). Since \(D\) never vanishes at
a seed, \(bw_j=Y^j bw_0\) on every seed, and
offseed these rows are all zero.
The next row \(Y^r bw_0=bYw_{r-1}\) is a true
grade-six product in \(E_9^\perp\); the marks
through \(r-1\) are in \(E_{10}^\perp\).
This pays the scalar moments of \(bw_0\)
through degree \(r+9\), and all the displayed
marked rows through mark \(r\) are in \(E_9^\perp\).

Put \(Q=Q_0\) and use the actual contrast
\[
                             V=Yb(Q(y)-D(y)w_0).
\]
It vanishes at the seeds and equals \(ybQ(y)\)
offseed, so it is supported on the true
\(J=\{i:d_i=0,\ y_i b_i\ne0\}\).
Its scalar moments are \(I_{0,1}(YQR)\) for
\(\deg R\le10\) when \(r\ge3\), or \(\deg R\le9\)
when \(r=2\). Indeed \(\deg(YDR)\) is at most
\(r+9\) in these respective ranges, and the
ordinary scalar moment of \(YQR\) costs at
most degree fifteen.

For the reverse port, use multiplier degree
at most two when \(r\ge4\), at most one when
\(r=3\), and the constant multiplier \(1\)
when \(r=2\). The degree of \(YDR\) is then
at most \(r\), making \(Y D(y)R(y)bw_0\) a
paid row in \(E_9^\perp\). Its actual transpose
is in \(E_8^\perp\), hence is zero offseed.
The actual monomial primitive discrepancy of
\(bY RQ\) is in \(L_6\subseteq E_8^\perp\)
by \(\deg(YRQ)\le6\) and the
[paid reverse primitive law](../erk16-paid-physical-weak-ingress/README.md).
Therefore
\[
                     (N(R(y)V))_i=b_iI_{0,y_i}(Y RQ)
                                                 \qquad(i\in J)
\]
at these precise degrees. If \(r=2,\ D=1\) and
\(\deg Q\le4\), the degree-one reverse tests and
degree-ten scalar tests are also paid, with the
same mark budget. No additional degree-one
reverse test is presumed for the general
quintic or divided base.

## 2. The only remaining physical budget

If \(r\ge4\), then \(\deg Q\le3\) and all exact
three-plus-two reverse stops are paid. The
moment Gram forces at least two true contrast
labels and the [paid cubic veto](../erk16-paid-physical-weak-ingress/README.md#4-the-cubic-gate-and-the-remaining-forward-replacements)
contradicts \(Q\ne0\).

If \(r=3\), then \(\deg Q\le4\) and the
degree-one reverse stops are paid. The
global hull test rules out at most three
numerical contrast labels; exactly four are
ruled out by the
[paid low-degree weak-four](../erk16-paid-low-degree-weak-ports/README.md)
or
[paid quartic weak-four](../erk16-paid-weak-four-quartic-second-stop/README.md).
Therefore there are at least five numerical
contrast labels. With \(m\ge17,\ h\ge2\), the
disjoint physical roles force \(m=17,\ h=2\)
and exactly five physical contrast sites
with different labels. The origin is seed or
true contrast, since all roles are occupied.
In the seed case \(Q(1)=0\) by \(w_0(o)=0\);
the three original right stops and six
hull moments pay the
[root-one five-contrast veto](../erk16-width25-five-contrast-root-one-reverse-only/README.md).
In the contrast case label 1 is the true
first physical origin and the four other
labels are internal; the same three and six
tests are the
[characteristic-103](../erk16-width25-five-contrast-reverse-only-103/README.md)
or [characteristic-zero](../erk16-width25-five-contrast-reverse-only-charzero/README.md)
reverse-only exit. Hence \(r=2\).

Now \(Q\) has degree at most five. There
are at least three numerical contrast
labels: a hull \(Z\) of at most two labels
times the powers through degree seven is
within the multiplier degree-nine budget
and would kill the nonzero \(QZ\) (degree
at most seven) by the paid weight-\(Y\)
Cauchy Gram. The width count
\(m+h+3+1\le25\), with \(m\ge17,\ h\ge3\),
gives \(20\le m+h\le21\).

Suppose there are three numerical contrast
labels and let \(Z_3\) be their hull.
If \(Q(1)=0\) or \(1\) is a contrast label,
the nonzero polynomial \(QZ_3/(Y-1)\)
of degree at most seven has all seven
moments of degrees zero through six for
\(Y(1-Y)\), from the true scalar
multipliers \(Z_3Y^j\), \(j\le6\).
It is thus a nonzero multiple of the
[fixed monic Jacobi polynomial](../erk16-paid-reflected-rank-one-quotient-grid/README.md)
\(B_7\). Thus \(Q\) is a nonzero multiple
of the five grid factors missing from
the true contrast hull. At the physically
latest contrast, strictness and the
actual unmasked right port give the
single primitive \(I_{0,a}(YQ)=0\).
Its clock need not be internal: the
[147 interior stops](../erk16-width25-fixed-grid-three-contrast-one-right/README.md)
and the
[21 endpoint-one stops](../erk16-width25-fixed-grid-three-contrast-endpoint-one/README.md)
together rule out every \(a\) in the
three contrast labels. In particular
this also covers a late repeat of
numerical label 1.

Thus \(m+h=21\) cannot occur: it would
force exactly three distinct physical
contrast sites, with origin seed
or true contrast. Either yields the
required factor at 1. Hence
\(m=17,\ h=3\) and at most four
numerical contrast labels. At four
there are four distinct physical
contrast sites and the roles are
saturated. At three the fixed-grid
argument requires any survivor to
have \(Q(1)\ne0\) and no contrast
label 1. Pure anchoring then rules
out a seed origin, and the zero
contrast value at the original
origin forces \(b_o=0\). Thus the
three-contrast case has a genuine
dead physical origin \(d_o=b_o=0\),
without silently dropping a late
physical repeat. No claim for this
dead-origin scalar shape or the
four-contrast case is made.

In the polynomial form \(D=1\), if
the base degree were at most four,
the two marked weak-four ports and
degree-ten scalar moments earned at
the end of Section 1 would require
at least five contrast labels.
Thus any survivor of that form has
base degree exactly five.
