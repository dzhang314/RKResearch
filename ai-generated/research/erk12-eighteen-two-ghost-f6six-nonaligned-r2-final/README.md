# The sole living pair cannot complete the nonaligned two-ghost rank-two head

**Result.** A strict real eighteen-stage order-twelve ERK with exactly
two zero output weights, noninvariant \(f_6=6\), a nonzero actual
first backward residual \(\ell_1=bA-bY\), forward \(r=2\), and
both literal ghost axes in \(F_5\) is impossible.
This packet treats the outstanding **two-member** living mask;
the [contrast-marker packet](../erk12-eighteen-two-ghost-f6six-nonaligned-r2-contrasts/README.md)
treats the three-member mask and the one-ghost-axis rank-one
intersection. The [dormant-origin packet](../erk12-eighteen-two-ghost-f6six-q2-end/README.md)
treats the other one-axis case. Thus all nonaligned \(r=2\)
two-zero topologies are closed. Grade denotes rooted size minus one.
The conclusions below do not treat aligned backward flags or wider
zero-weight counts.

Use the exact numerical and pure ranks and band of the
[full-backward small-core reduction](../erk12-eighteen-two-ghost-f6six-full-backward/README.md).
Here \(B=\mathrm{diag}(b)\), \(c=A1\), \(Y=I-C\),
\(U=G+\mathbb R s\), \(G=\ker B\) is the genuine plane of two
internal ghost axes, and \(s\in F_4\) is the indicator of the sole
living mask, a same-clock pair of opposite nonzero weights.
Choose the true grade-four head \(w\) zero on \(G\) and on this mask.
In the tight band the true \(E_7,E_8,E_9\) equal their comparison
spaces \(\mathcal E_j=E_6+\cdots+C^{j-6}E_6\) and have ranks
14, 15, 16 respectively. In particular
\[
 \mathcal E_j=P_j(c)+U+wP_{j-4}(c),\qquad
 F_5=U+wP_1(c),\quad F_6=U+wP_2(c),\quad
 W=\operatorname{Ann}(E_6)=L_5 .
\]
The actual ranks of \(L_j\) are \(j\) through five.
The pair contrast \(\sigma\) belongs to
\(L_2=\operatorname{Ann}(E_9)\). Let \(\Omega\) be the fourteen
actual living rows off this pair (both pure ghosts also excluded).
A feature is a pair \((c_i,w_i)\) on \(\Omega\).

## 1. Invariant \(L_2\): a causal aggregation of one exact duplicate

If \(L_2\) is clock invariant, so is \(E_9\).
On each offmask clock, \(E_9\) restricts to the span of
\(1,w\); its genuine \(w^2\) read shows there are at most
two distinct amplitudes on that clock. Invariance separates
all different clock fibres by interpolation. The two
ghost axes and the one mask indicator are independent, and
the mask can be cleared without affecting any offmask read.
Thus its rank sixteen counts three mask directions and
thirteen different offmask features. Exactly one pair
of offmask physical rows repeats an identical feature.
Its contrast \(\tau\), together with \(\sigma\), spans \(L_2\).
All original rooted inputs through \(E_9\) are constant on
this repeated feature. No mask or ghost axis is counted as
one of the thirteen distinct offmask features.

Let \(\pi\) aggregate coefficient columns in reverse chronology:
sum the two \(\tau\) coordinates, leave the others unchanged.
Represent the aggregate at the **earliest primal** peer of
the pair, and let \(E\) insert there, with zero on the other
peer. Thus \(\pi E=I\) and \(I-E\pi\) has image in the true
\(\tau\) line. With \(N\) the original strict reverse transpose,
let \(N_*=\pi N_{\Omega\Omega}E\). This really is strict in
reverse chronology on the representatives. Equivalently its
primal transpose reads the earliest primal target row and
sums its actual taps to both donors in a repeated donor feature;
a donor's earliest representative cannot be later than either
actual donor. Strictness excludes any equal-or-later
representative from contributing. A primal vector constant on
the repeated feature is copied back by \(\pi^\mathsf{T}\), so
these are precisely its original actual advances at the
representatives whenever the original mask/ghost inputs are
cleared. This assertion is for the paid inputs, not ordinary
order of a compressed tableau.

Choose \(\rho\in L_3\setminus L_2\), clearing its live-mask
reads by \(\sigma\) and one of its repeated-feature reads by
\(\tau\); the raw ghosts are already zero.
The localization argument of the contrast-marker packet
works unchanged: if the remaining nonzero \(\rho\) lived at at
most three clocks, its first two shifts in \(W\) would isolate
a nonzero localized row outside \(L_2\), impossible.
Thus
\[
 L_3=L_2+\mathbb R\rho,\quad
 L_4=L_2+\rho P_1(c),\quad W=L_2+\rho P_2(c).
\]
After aggregation on features the actual \(Bw\) satisfies
\[
                  v_* w=\rho_* R_1(c),\quad
  v_*=\pi b_{\Omega}^{\mathsf T},\quad
  \rho_*=\pi\rho_{\Omega}^{\mathsf T},\quad
  \deg R_1\le1,\quad R_1\ne0 .
\]
The nonzero claim follows because the true head uses at least
six effective numerical labels, and at most one feature
can lose its weight by aggregation.

For \(j=0,1,2\) the actual scalar residuals are
\(N(vy^j)-v y^{j+1}/(j+1)\in L_{j+1}\).
Removing the original mask donors contributes an input
in \(\mathbb R\sigma\) (zero ordinary mask mass); the two
original ghosts are zero in those inputs. Replacing
the original offmask \(vy^j\) by \(E\pi(vy^j)\)
changes it by a multiple of \(\tau\), since the pair's
clock is identical. Both errors have actual advances in
\(L_3\); after aggregation the departures from the scalar
primitive are therefore exactly the constants in
\[
             N_*(v_* y^j)=v_* y^{j+1}/(j+1)+a_j\rho_*,
                            \qquad j=0,1,2.                    \tag{1}
\]
This also holds at a possible zero-pooled output row.

On the nonzero pooled weights, divide only by those weights.
The three genuine scalar tests in (1) are just the normalized
ingress of [the previous proof](../erk12-eighteen-two-ghost-f6six-nonaligned-r2-contrasts/README.md#1-exact-reverse-primitive-ingress-without-reverse-order).
The equal-first-clock case would have equal \(\rho_*/v_*\)
and hence equal \(w\) by the displayed relation; there are no
repeated features on the retained set.
It produces a feature at \(c=1\) with nonzero ordinary
pooled weight, zero \(\rho_*\) and \(w\), and no summed tap
to any later living feature reveal. In particular its
unit feature indicator \(\chi_1\) in the original coordinates
belongs to \(E_6\), by the exact annihilator.
True \(F_5,F_6\) vanish there by testing with \(\chi_1\)
and its nonzero pooled weight; the numerical reads of
these spaces are uniform on the feature. The actual
model of \(\chi_1\) is \(XD_5\), exactly as for a literal
clock-one axis.

If the extra pair has ordinary pooled weight zero, it is
the sole zero-pooled feature. Its \(\rho_*\) cannot be zero.
Otherwise its original unit feature indicator would belong
to \(E_6\), with all six ordinary moments zero.
If it does not include physical origin, its anchored model
is zero, so the indicator would be in \(F_6=U+wP_2\).
A degree-two head cannot isolate this single feature on
at least six effective head labels. If it does include
physical origin, its true scalar model is the normalized
shifted Legendre \(L_6\), with \(L_6(1)=1\). At the clock-one
marker the actual indicator is zero and \(F_6\) vanishes,
contrary to that model value. Thus the sole zero-pooled
feature is read by \(\rho_*\). The undivided equations (1)
at that feature show, as before, that it comes after
the first two nonzero ordinary reverse clocks, and so
before the clock-one marker in the primal reveal order.
No division at that feature is made.

This gives exactly either the thirteen-living-feature case
or the twelve-living-plus-one-raw-feature case of the
contrast-marker proof. For clarity the transfer there is
literal on the original grades:

* Square and first terminal-model relations are actual
  \(E_8,E_6\) relations and restrict uniformly to these
  thirteen distinct features. All ordinary moments use
  the actual pooled weights; the cleared live mask has
  zero ordinary pool.
* Every time an endpoint axis is tested, use its
  **original entire feature indicator**. It belongs to
  \(E_6\) precisely when the corresponding aggregated
  \(\rho_*\) read is zero. Its origin/clock-one scalar
  anchor and all requisite ordinary moments are unchanged.
  A mixed origin and raw-feature indicator uses the same
  linear combination of the two actual indicators.
* The original pure mask and both true raw ghost axes are
  cleared in genuine grade five. If there is a zero-pooled
  feature at numerical zero with nonzero head, its input
  is exactly \(w v(0)\), and it contributes the same extra
  normal reveal. It is never silently deleted.
* All causal flags use the earliest primal representatives.
  On all actual earlier copies the tested input agrees
  with its feature value. If the clock-one marker is
  earlier than a reveal, the exact projected scalar
  ingress already made its summed tap to that actual
  target zero. The same holds with a retained zero-pooled
  feature by its independently proved predecessor guard.
  This is the only use of the compressed matrix for a
  forward-support assertion.

The omitted-factor, degree-ten / degree-twelve and
common-root arguments of the contrast-marker proof now
apply at these same paid grades with feature rather than
literal endpoint indicators. This excludes invariant
\(L_2\), with either zero or nonzero pool at the extra pair.

## 2. Noninvariant \(L_2\): exact forward rank and terminal localization

If \(\ell_1\) were independent of \(\sigma\), its first
paid \(C\) mark, together with invariance of the
\(\sigma\) line, would make \(L_2\) invariant. Thus
\(\ell_1\) is a nonzero multiple of \(\sigma\).
Set \(u=\sigma A\). This is nonzero: otherwise the
two physical mask rows have literally identical incoming
rows, so their rooted numerical profiles agree at all
grades. Redirecting every tap from the later one to
the earlier one and combining their output weights
preserves all rooted equations and gives width seventeen.
Strict causality is preserved because the redirected donor
is earlier, contradicting the width-eighteen floor.
Moreover nonzero \(u\) cannot be a multiple of \(\sigma\)
by strict nilpotence of \(A\).
It is zero on the true ghost axes and on both mask reads:
its later pair read is zero by strictness, and it kills
their indicator.

Hence \(L_2=\mathbb R\sigma+\mathbb Ru\).
Using the three paid clock shifts through \(W\), \(u\)
must use at least five clocks. If at most three, its
separate localized pieces in \(W\) would belong to
\(L_2\) and force invariance there (or an extra
direction); if exactly four, the four shifts and the
mask contrast would make \(W\) invariant.
Consequently
\[
 W=\mathbb R\sigma+uP_3(c),\qquad
 L_3=\mathbb R\sigma+uP_1(c),\qquad
 L_4=\mathbb R\sigma+uP_2(c),\qquad
 Bw=u R_2(c),\ \deg R_2\le2 .
\]
The last identity uses the true \(w\in F_4\) and its
zero mask reads. The fourteen actual offmask features
are all distinct: any repeated feature would give a
second localized row in \(L_2\) supported only offmask,
where every nonzero row is proportional to the
multiclock \(u\).

A living offmask row at clock one with \(u=0\) is
impossible. Its literal axis would be in \(E_6\)
by the exact \(W\); \(w=0\) there, so its true model is
\(XD_5\). The marker and square proof in
[the preceding packet](../erk12-eighteen-two-ghost-f6six-nonaligned-r2-contrasts/README.md#2-the-actual-clock-one-literal-marker-and-the-square-algebra)
applies with this literal marker: the scalar square part
is \(H_0=\zeta X(1-X)D_4\ne0\). Only the
first-head moments and distinct head features were used
to exclude \(\zeta=0\). The other **thirteen** features
obey \(XD_5=wQ\), with \(\deg Q\le2\).
For \(Q=0\), the six \(XD_5\) roots with at most two
amplitudes cannot supply thirteen. Otherwise their
square eliminant has degree at most twelve and is
nonzero (fixed \(D_4,D_5\) coprimeness), and a shared
root has multiplicity at least two for at most two
features. The count again fails.

If the physical terminal is outside the pair, it is
already such a marker: \(\ell_{1,18}=u_{18}=0\) and
\(b_{18}\ne0\), so its clock is 1.
Thus the terminal is in the live mask. Orient
\(\sigma\) with +1 at terminal and −1 at its earlier
peer. Physical 17 is living by the actual weighted
order-eleven floor, since \((bA)_{17}\ne0\) and
\(\ell_1\) is zero at any ghost. It is not the earlier
mask peer: otherwise \(u_{17}=A_{18,17}\ne0\)
would contradict the exact zero mask reads of \(u\).
Therefore physical 17 is the first retained offmask
row in reverse, and its reflected clock \(t\ne0\)
because \((bA)_{17}=b_{17}y_{17}\).

## 3. The actual third reverse row cannot exist

Work in reverse chronology on the fourteen actual
offmask living rows only, dividing by their nonzero
weights. The actual omitted mask part of any \(v y^j\)
is a multiple of \(\sigma\), whose advance offmask is
\(u\). The true scalar discrepancies of grades 1,2,3
therefore give residual coefficients of degrees
none higher than \(0,0,1\) multiplying \(u/v\).
The true \(uA\in L_3\) and \(u(Y-t)A\in L_4\) give
respectively an affine and quadratic multiplier
for advances of the normalized head and its first
mark, with no missing ghost reads. No reverse
rooted order is assumed.

Scale the reflected clock by \(t\), the numerical
reverse matrix by \(1/t\), and gauge its response
\(z\propto u/v\) to take value 1 at the first retained
row with clock 1. That gauge exists by the first
constant scalar equation. Denote the rescaled
matrix by \(M\) and the rescaled clock column by \(y\).
The first actual row calibrates
\(M1=y-z\), \(My=(y^2-z)/2\).
At the second retained row with clock \(s\), both
input columns \(1,y\) have the same first read,
so \(z=s(2-s)\).
If \(s=0\) this produces the forbidden unscaled
clock-one marker with \(u=0\); if \(s=1\) it repeats
the first feature by \(Bw=uR_2\).
If \(s=2\), then \(z=0\), and the actual equality
of the first reads on \(1,y^2\) would give
\(2=8/3\), impossible. Thus \(s\ne0,1,2\).
On these two rows the affine residuals for
\(My^2\) and \(Mz\) calibrate uniquely to
\[
 My^2=y^3/3-\frac z3
       \left[1+\frac{(s-1)(y-1)}{2-s}\right],
          \qquad       Mz=\frac{y-1}{2-s}z.                  \tag{2}
\]
These follow by substituting the actual first
two clock and response values \((1,1)\) and
\((s,s(2-s))\).

At the third actual offmask row with clock \(x\)
there are only those two earlier retained donors.
Their reads satisfy \(y^2=(1+s)y-s\) and
\(z=s+(1-s)y\), so
\[
     My^2=(1+s)My-sM1,qquad Mz=sM1+(1-s)My .
\]
Let \(d_*=2-s\ne0\).
Substituting the actual primitives and clearing gives
the two affine equations in the third response \(z\):
\[
\begin{split}
 F&=2d_*x^3-2z[d_*+(s-1)(x-1)]-3d_*(1+s)(x^2-z)
                                          +6d_*s(x-z)=0,\\
 G&=2(x-1)z-2d_*s(x-z)-d_*(1-s)(x^2-z)=0 .
\end{split}
\]
Their cleared coefficient determinant is
\(4x(x-s)^2(s-2)(x-1)\).
These are exact scalar identities, with a new
portable Lean module and independent replay.

Thus \(x=0,1\), or \(s\).
At \(x=0\), the second gate is \(-s(s-1)z=0\),
again producing the forbidden clock-one marker.
At \(x=1\) the two gate expressions are
\((s-2)(3s-1)(z-1)\) and \(-(s-2)(s+1)(z-1)\).
The coefficients cannot both vanish in characteristic
zero, so \(z=1\) and the first feature repeats.
Finally \(M[(y-1)z]=zP_2(y)\) is genuinely paid
by the actual marked \(u\) advance noted above.
Its quadratic coefficient polynomial vanishes
at 1 and \(s\) by strictness of the first two
reads and their nonzero responses. At \(x=s\),
the third row must then have zero tap to the second
donor, the only preceding nonzero \((y-1)z\) read.
It sees only the first donor, so the original two
primitive equations again force \(z=s(2-s)\).
This repeats the second feature, including the
exceptional possible numerical ratio \(s=3\).
Thus no third row is possible, contradicting
fourteen actual offmask living rows. This closes
the noninvariant \(L_2\) alternative.

## Coverage consequence

Nonzero \(\ell_1\) forces the full tight backward
band. The one-core \(r=4\) exit, the \(r=3\)
tight-band and dormant-origin exits, and the
complete \(r=2\) ledger above exclude it for
noninvariant \(f_6=6\) with exactly two zero
output weights. The upstream \(f_6=7\) and
invariant \(f_6=6\) ranks already force alignment.
Therefore any real eighteen-stage order-twelve
candidate with exactly two zero weights must
satisfy the actual \(bA=bY\).
This does not close the aligned two-zero families
or any higher-zero families.
