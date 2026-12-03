# Four first-seed sites: positive fourth fit with three literal blind axes

Assume an original strictly explicit width-25 ordinary
order-sixteen Runge–Kutta tableau over a field \(K\) of
characteristic zero or \(103\). Use rooted size minus one
as the grade. Assume \(f_8=9\), exactly two numerical
labels on the true nonzero first reverse seed, and exactly
four physical first-seed sites. Use the
[simultaneous same-clock pair crop](../erk16-width25-eighth-nine-two-first-seed-double-crop/README.md)
\(B=\Pi AR,\ \beta=R^{\mathsf T}b\) of width 23, and its
cyclic row \(h=Ns_a\) from the earlier-finishing first pair.
Let
\[
                  I=\{i:h_i\ne0\},\qquad
 H=\operatorname{span}\{e_i:i\ne o,\ h_i=\beta_i=0\}
\]
on the crop, with \(o\) the physical origin. If \(\dim H=3\),
the actual fourth fit is positive, and at least one signed
numerical pool of \(h\) is nonzero, then the original tableau
is impossible. This is about a **literal blind carrier**,
not a hypothesis that the original terminal is literal.
The four-site case with zero fourth fit, all \(h\)-pools zero,
or other blind ranks is not excluded by this packet.

## 1. The genuine forward mask and the true contrast

The [low-fit proof](../erk16-width25-eighth-nine-two-first-seed-double-crop-low-fits/README.md)
gives the exact cover \(E_8^\perp=hP_{\le4}(y)\) on the
crop, \(H\subset F_8\), \(F_3\subset H\), and a genuine
one-dimensional fourth fit:
\[
                  hw=h Q(y),\qquad \beta w=h P(y),
          \qquad w\in F_4,\quad 0\ne Q\in P_{\le4},\quad P\in P_{\le1}.
\]
Its kernel is \(F_4\cap H\). In fact \(f_4=4\): if \(f_4=3\)
then \(f_3=2\), which cannot be invariant by the paid
outgoing gain of two into \(F_4\); hence
\(F_4=F_3+YF_3\subset H\), contradicting positivity.
On the other hand the rank-one fit and \(\dim H=3\)
bound \(f_4\le4\). Thus \(H=F_4\cap H\) in the actual crop.

Regardless of the intermediate ranks, every \(F_7\)-column
vanishes on every off-\(I\) site with \(\beta_i\ne0\).
Indeed for \(u\in F_7,\ v\in E_8\), their true original
pure product has rooted size at most \(7+8+1=16\).
It pairs to zero with the original \(b\). The two pair
values are copied in both factors, so \(\beta u\in E_8^\perp\)
on the crop. The latter is supported on \(I\); this gives
the individual vanishing on off-\(I\) live sites.

Define the reflected/forward polynomials and the two true
contrasts by
\[
         q(X)=Q(1-X),\qquad V_0=\beta Q(y)-hP(y),\qquad V=YV_0 .
\]
Write \(J=\operatorname{supp} V\), referring to physical sites.
The low-fit reverse port with multiplier \(R_0\) is
\[
        (B^{\mathsf T}(R_0(y)V_0))_i
                    =\beta_i\int_0^{y_i} R_0(X)Q(X)\,dX
        \quad(i\notin I,\ \deg(R_0 Q)\le6,\ \deg(R_0 P)\le3).
                                                               \tag{1}
\]
The original scalar global moment uses degrees \(15,12\),
respectively, rather than \(6,3\). For \(V=YV_0\) substitute
\(R_0=YM\) when using a reflected multiplier \(M\).
These are original lifted grades, not an assumed full
order-sixteen crop.

Take \(g\in H\) which equals \(q(c)-w\) on the literal blind
axes, and put \(\theta=q(c)-w-g\).
This cancels \(I\) and \(H\) pointwise. At every remaining
nonorigin site, \(\beta_i\ne0\), and the pure contribution
vanishes, so \(\theta_i=q(c_i)\). If such a row is not in
\(J\), it is either a unit clock \(c_i=1\), or \(Q(y_i)=0\)
and it contributes no forward support.
The true forward grade-\((5+\deg R)\) law, for \(\deg R\le2\),
gives
\[
        B(R(c)\theta)-
                \left(\int_0^{c_i}R(X)q(X)\,dX\right)_i
                         \in F_{5+\deg R}\subset F_7 .           \tag{2}
\]
In particular the correction vanishes at every actual
off-\(I\) live receiver, including a live unit when used below.

## 2. Exact physical counts and the seed origin

At least fourteen signed numerical \(h\)-pools must be
nonzero: a nonzero pool among at most thirteen such pools
would be isolated by degree-twelve interpolation, contradicting
the original \(h\)-moments. Put \(m=|I|\), so \(m\ge14\).
As in the [literal four-site proof](../erk16-width25-eighth-nine-literal-two-first-seed-pairs-complete/README.md#2-five-actual-contrast-sites-are-forced),
the **same** reverse and moment tests give at least five
different numerical contrast labels. That argument does
not use the terminal for this particular assertion:
up to three labels the weighted Cauchy budget is \(15,12\);
at exactly four labels the two latest distinct reverse
stops have budgets \(6,3\) and give the all-paid weak-four
obstruction. The physical sets \(I,H,J\) are disjoint, so
\[
                  23\ge m+3+|J|,\qquad m=14\text{ or }15,
                  \qquad 5\le \# y(J)\le |J|\le6 .
\]
There is at most one unassigned physical site, and one
occurs only if \(m=14, |J|=5\). The origin cannot be blind.

If the origin belongs to \(I\), then \(q(0)=0\) by the
original pure origin value. Every actual nonzero
\(\theta\) now lies on an off-\(I\) live site of nonzero
forward clock: a possible extra unit is such a site, and
no \(\theta\) survives at a zero clock by \(q(0)=0\).
At least two distinct forward clocks occur because \(J\)
contains at least five distinct labels. Choose the
first supported \(\theta\)-site and the first such site
with different clock \(a\), and call the first clock \(u\).
Use \(R=1,X,X^2\) in (2) at \(u\) and
\(R=X-u,X(X-u)\) at \(a\), killing repeated earlier
copies of \(u\) as necessary. With \(q=X\bar q\) the five
tests give the
[paid cubic gate](../erk16-paid-physical-weak-ingress/README.md#4-the-cubic-gate-and-the-remaining-forward-replacements)
on \(0\ne\bar q\in P_{\le3}\), contradiction.
This argument uses a possible unit as a genuine forward
receiver when its chronology demands it, not as a
numerical contrast.

## 3. Dispatch without an interfering unit

In this section there is no additional nonzero unit read
of \(\theta\): its support is contained in \(J\) plus
possibly the unassigned original origin.
At the first physically occurring nonzero forward contrast
clock \(u\), masks \(X,X^2\) give the left outer tests in
(2), killing all earlier zero-clock contrast or origin
support. At the first contrast clock \(a\) outside
\(\{0,u\}\), use \(X(X-u)\), which similarly kills every
earlier supported value. In the reverse direction let
\(z\) be the physically last contrast and \(k\) the last
one of a different clock. Use \(M=1,Y\) at \(z\) and
\(M=Y-(1-z)\) at \(k\) in (1) with \(R_0=YM\).
These have exact degrees at most \(6,3\), and use the
true \(V\); a forward zero clock is allowed in this
reverse selection.

* If there are five numerical contrasts including
  forward clock zero, their four other labels provide
  a quartic hull \(Z_4\). The six global moments have
  weight \(X(1-X)\) against \(qZ_4\). Explicitly use
  \((1-Y)Z_4(1-Y)Y^j\) as \(M\) for \(0\le j\le5\).
  The largest degrees are \(1+1+4+5+4=15\) and
  \(1+1+4+5+1=12\). The
  [arbitrary-repeat scalar exclusion](../erk16-width25-five-label-zero-clock-arbitrary-repeats/README.md)
  uses exactly these moments and the stopped equations
  just verified. It covers even \(z=0\) or shared outer
  values, and uses a single forward inner stop when
  a reverse inner root is not available. This exit is all paid.
* If all five numerical contrasts are nonzero in the
  forward coordinate, the ordinary origin is not in
  \(J\) and, after Section 2, is the unique unassigned
  site. Its possible nonzero \(\theta\)-value has already
  been suppressed by the two forward masks. With the
  quintic hull \(Z_5\) of all five labels, use
  \(M=Z_5(1-Y)Y^j,\ 0\le j\le5\). The weight is \(1-X\),
  not \(X(1-X)\); the exact top degrees are
  \(1+5+5+4=15\) and \(1+5+5+1=12\).
  The [five-nonzero scalar obstruction](../erk16-width25-dead-origin-five-nonzero/README.md)
  excludes these four outer equations and six moments
  in characteristic zero and \(103\). Its scalar part
  needs no extra hypothesis about the original origin
  once the actual stops are paid.
* If there are six numerical contrasts, all six
  are physical singletons and there is no spare site.
  The origin must be a contrast by Section 2, so there
  are five distinct nonzero, nonunit forward labels.
  In particular \(u,a,z\) are distinct proper labels.
  For their quintic hull \(Z_5\), use
  \(M=(1-Y)Z_5(1-Y)Y^j,\ 0\le j\le4\).
  The five global equations have weight \(X(1-X)\),
  with exact top degrees \(1+1+5+4+4=15\) and
  \(1+1+5+4+1=12\). The four outer and genuine single
  inner forward equations are precisely those needed
  by the [six-contrast scalar exclusion](../erk16-width25-six-contrast-one-inner/README.md),
  valid over characteristic zero and \(103\).

In each case the forward substitute preserves the
appropriate scalar test span: \(Y^j\) reflects to
\((1-X)^j\), with exact degree cap. The cited good-place
arguments are applied to the scalar equations, not to
any assumption that the actual tableau or contrast clocks
lie in the prime field.

## 4. The lone interfering unit: both physical chronologies

It remains that \(\theta\) is nonzero on a live unit outside
\(I,H,J\). This is the unique unassigned site, so \(m=14\)
and \(J\) consists of exactly five distinct physical sites.
The origin is a contrast (it is not seed by Section 2,
and the spare site is the unit). Hence there are four
distinct proper contrasts in addition to the origin,
and none has forward clock one. Let \(u,z\) be the first
and last of those proper contrasts in physical order.

If the unit occurs **after** \(u\), masks \(X,X^2\)
still pay both true forward outer equations at \(u\).
The two true reverse outer tests and the penultimate
reverse inner test are unchanged, since the unit has
\(V=0\). That penultimate contrast is proper and different
from both \(u,z\). The six global moments are the
five-label zero-included moments of Section 3.
Low degrees and the cubic use the usual paid weak-five
gates. For degree four the projection cutoff and unit
hull apply with the same guards as in the literal
four-site proof. In the three exceptional primes its
[exact scalar replay](../erk16-paid-weak-five-quartic-exceptional-primes/README.md)
checks the reverse primitive alone to be coprime to the
common interior quadratic. Thus the actual penultimate
reverse inner test suffices. No left inner equation is
inferred with the intervening unit.

If the unit occurs **before** \(u\), all strictly earlier
\(\theta\)-support at that unit is the physical origin.
Using \(X,X^2\) in (2) there gives
\(\int_0^1 Xq=\int_0^1 X^2q=0\).
The *unweighted* \(V_0\) can use this unit, but that extra
site is physically before all four proper contrasts.
At \(z\), the true latest nonzero \(V_0\)-site, one can
therefore use the three unweighted multipliers
\(R_0=1,Y,Y^2\) in (1). The ordinary and signed degrees
are still at most six and three. Write \(v=1-z\ne0,1\).
We have
\[
 \int_0^v Y^j Q(Y)\,dY=0\quad(j=0,1,2),\qquad
 \int_0^1(1-Y)^j Q(Y)\,dY=0\quad(j=1,2).
\]
The first three tests have rank three on quartics by the
scaled Cauchy matrix on degrees through two. Their
two-dimensional kernel is spanned by the genuine
scaled shifted Legendre polynomials
\[
\begin{aligned}
 L_3^v&=20Y^3-30vY^2+12v^2Y-v^3,\\
 L_4^v&=70Y^4-140vY^3+90v^2Y^2-20v^3Y+v^4.
\end{aligned}
\]
Direct monomial integration verifies each of their three
zero moments, and the leading coefficients are units.
The last two tests on this basis have matrix
\[
 \begin{pmatrix}
  -\frac{(v-2)(v-1)^2}{2}&
       \frac{(v-1)^2(3v^2-14v+14)}{6}\\
  -\frac{(v-1)^3}{3}&\frac{(v-2)(v-1)^3}{3}
 \end{pmatrix}.
\]
Its determinant is \(-(v-1)^6/9\), a unit as a field
element because \(v\ne1\). The adjacent standard-library
replay checks the five polynomial moment formulas and
the determinant as exact rational identities.
This forces \(Q=0\), contradiction, in every paid field.

Thus every remaining physical layout is excluded in
characteristic zero and \(103\). The two unit chronologies
and the zero-included five-label tests require only the
paid factorial, whereas the all-nonzero five-label and
the distinct six-label scalar branches retain the stated
characteristic restriction.
