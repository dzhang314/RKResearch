# The minimum noninvariant ERK12 eigenline is impossible by one true weighted insertion

**Result.** Let a strict real ordinary rooted order-twelve ERK
tableau have nonzero first residual \(\ell=bA-b(I-C)\) supported
at a **single numerical clock**, clock-noninvariant genuine
\(L_2\), and \(\dim L_5=5\). These hypotheses are impossible.
There is no pure-rank, zero-weight, or terminal-in-support
assumption. In particular this closes all remaining nonaligned
\((f_5,f_6)=(5,7)\) single-label cases at width nineteen,
including the four-peer mixed grade-\((5,6)\) phase, and closes
the analogous genuine minimum \(L_5\) case at \((5,6)\).
Higher true fifth rank and first-residual alignment are distinct.
The unrestricted real order-twelve interval remains **19–21**.

The proof uses a strict one-coordinate numerical reconstruction,
then the published unit-free weighted four-cost veto. The
reconstructed stage need not have zero ordinary weight, and
the reduced method is not asserted to have ordinary order
twelve.

## 1. The genuine minimum adjoint orbit

Use grade rooted size minus one, \(C=\operatorname{diag}(c)\),
\(Y=I-C\), and scalar polynomial rooms \(P_j\). The actual
marked backward recurrence is
\[
   \ell_j=bY^{j-1}A-bY^j/j,\qquad
   L_{j+1}=L_j+L_j A+L_jY+\mathbb R\ell_{j+1}.
\]
True \(L_i E_k=0\) when \(i+k\le11\).
The
[genuine strict growth](../erk12-nineteen-high-pure-rank/README.md#1-adjoints-and-exact-degree-caps)
from \(L_1=\mathbb R\ell\ne0\) and rank \(\dim L_5=5\)
forces \(\dim L_j=j\) for \(1\le j\le5\).

Both \(L_3,L_4\) are clock-noninvariant by the
[two-detector outgoing Hermite gain](../erk12-nineteen-minimal-sixth-backward-dispatch/README.md#2-invariance-at-genuine-minimum-grade-five-is-impossible).
Here are the exact guards of that application. An invariant
\(K=L_k\) for \(k=3,4\) decomposes by clock, kills the constant,
and hence cannot match the full \(b\)-row on any fibre with
nonzero pooled \(b\). There are at least two such distinct
nonzero reflected labels, by the positive scalar integral
of \(Y\) times a squared hull if there were at most one.
In strict reverse chronology, take the first two different
nonzero labels \(a_1,a_2\) where the measured \(b\)-read fails
to match \(K\). With \(H(X)=X(X-a_1)\), one actual \(K\)
correction clears \(bH(Y)\) before the second failure; its rows
at zero or at \(a_1\) were already zero, and other earlier
fibre restrictions were matchable. Mark it by \(q(Y)\) for
\(q\in P_1\), staying in \(K\) by invariance. Advance the
corrected input and subtract its scalar primitive
\(bJ(Hq)(Y)\), giving a row in \(L_{k+1}\): the highest
primitive seed has grade four and the \(K\)-advance is
genuine. If that corrected defect lies back in \(K\), strictness
and the two chronological failure detectors force
\(J(Hq)(a_1)=J(Hq)(a_2)=0\). Together with the zero at
origin and its derivative zeros at \(0,a_1\), these are
five roots with multiplicity in degree at most four.
Thus \(q=0\) and the actual gain is at least two, not one.

Choose any actual \(\rho\in L_2\setminus\mathbb R\ell\).
Since \(\ell\) is a clock eigenrow, the assumed noninvariant
\(L_2\) and the just proved noninvariant \(L_3,L_4\)
make each subsequent clock mark provide its one new room:
\[
                 L_j=\mathbb R\ell+\rho P_{j-2}(Y),
                                    \qquad 2\le j\le5.
\]
In particular \(\ell A\in L_2\), but there is no need
to know whether it vanishes or spans the second direction.

## 2. The exact strict one-row reconstruction

Let \(j\) be the latest physical position in
\(\operatorname{supp}\ell\). Use \(\pi\) to retain every
other position and \(S\) to reconstruct the omitted read from
\(\ell x=0\). Its donors are all strictly earlier and at
the same actual clock. Thus \(\pi S=I\), \(S\pi\) fixes
\(\ker\ell\), \(S\mathbf1=\mathbf1\), and \(YS=SY_*\)
for the retained clock diagonal \(Y_*\). The reconstructed
matrix \(A_*=\pi AS\) is strict, and its clock is the
original retained clock. For every original row \(r\) its
**actual** advance is
\[
              (rS)A_*=rAS-\frac{r_j}{\ell_j}\ell AS.               \tag{1}
\]
This follows from \(S\pi=I-e_j\ell/\ell_j\); the second
term may not be discarded.

Set \(\beta=bY,\ \beta_*=\beta S,\ z=\rho S\).
The row \(\beta_*\) is a genuine paid output for density
\(1-X\) through grade ten on \(A_*\): \(\beta\) and the
actual \(bA\) agree on \(E_{10}\) by \(\ell E_{10}=0\),
and \(bA\) is the original true outer extension. Every
rooted profile up to that cap reconstructs exactly at every
child, so its retained numerical evaluation transports.
Also \(\beta_*=(bS)Y_*\) has zero read at **every** unit
position, not just its literal last row. It has
\[
       \beta_*\mathbf1=1/2,\qquad
       \beta_*Y_*\mathbf1=1/3,\qquad \beta_*Y_*^2\mathbf1=1/4
\]
by the original scalar moments and exact clock/constant
transport. The row aggregation kernel is exactly
\(\mathbb R\ell\); hence the image of \(L_5\) is \(zP_3\)
of rank four, so there are at least four distinct
\(z\)-active numerical labels. No assumption of distinct
physical clocks, or nonzero pooled weights, occurs here.

The genuine first weighted residual
\(h_*=2\beta_*A_*-\beta_*Y_*\) is a multiple of \(z\):
apply (1) to \(\beta=bY\) and use the actual second seed
\(\ell_2\in L_2\) and \(\ell A\in L_2\).
It is nonzero: if it vanished, the last nonzero
\(\beta_*\)-coefficient would have reflected clock zero by
strictness in \(2\beta_* A_*=\beta_*Y_*\), contrary to the
unit-free support and \(\beta_*\mathbf1=1/2\).
This also covers the case \(\ell_2S=0\), in which the
genuinely nonzero first residual comes wholly from
the reconstruction term. Finally \(h_*Y_*\mathbf1=0\)
because it is a multiple of \(\rho S\) and
\(\rho Y\mathbf1=0\) by its true original grade two.

## 3. Four true weighted costs, even with a nonzero insertion

For every word \(w\) in right \(A_*,Y_*\) of length \(d\le4\)
on \(\beta_*\), its state is the \(S\)-read of a canonical
original row
\[
             r_w=\kappa_w bY^{d+1}+\rho p_w(Y),
                              \qquad \deg p_w\le d-1.
\]
At \(d=0\) the polynomial term is absent. The constant
\(\kappa_w\) is the true scalar density coefficient, with
base density \(Y\): a mark multiplies by \(Y\), an advance
takes its primitive from reflected zero.

Here is the exact induction. A further \(Y\)-mark commutes
with \(S\) and multiplies the correction polynomial by \(Y\).
For an advance at \(d\le3\), the original ordinary row
\(bY^{d+1}A\) has scalar part \(bY^{d+2}/(d+2)\) and
correction \(\ell_{d+2}\in L_{d+2}\). The row
\(\rho p_w\) is already genuinely in \(L_{d+1}\) (when
present), so its advance also belongs to \(L_{d+2}\).
The additional insertion (1) belongs to original \(L_2\),
hence again \(L_{d+2}\). After aggregation that entire
correction room is exactly \(zP_d(Y_*)\), since the true
first line disappears. This proves the next state and
coefficient, including the literal last cost four.
There is no assumption of a zero original omitted coefficient
for any word, and no higher generator was assigned a
smaller genuine grade.

Consequently every zero-density word difference through
positive cost \(d\le4\) on \(\beta_*\) belongs to
\(h_*P_{d-1}\). The
[general unit-free weighted four-cost theorem](../erk12-nineteen-aligned-minimum-many-labels/README.md#1-a-reusable-four-cost-weighted-comparison-with-no-score-at-unit)
now forbids four or more active \(h_*\)-labels on any such
strict paid comparison. All of its hypotheses are checked:
the three scalar nonzero/zero moments, first genuine
residual, complete four-cost band, and individual absence
of a unit score. Its signed same-clock folds apply exactly
as stated. This contradicts the rank-four image of \(L_5\).
The original \(b\) was *not* aligned, and neither
\(\ell A=0\), \(L_2\)-invariance, a terminal reorder, nor a
top-order nonunary repair is needed.

At width nineteen with \((f_5,f_6)=(5,7)\) and nonalignment,
the actual rank cap forces \(\dim L_5=5\);
this is the full one-label noninvariant case. At
\((5,6)\) it removes precisely the true minimum fifth-rank
one-label noninvariant case, not the rank-six accessory.
[WeightedInsertionCosts.lean](WeightedInsertionCosts.lean)
checks the ordinal and marked degree ledger on four stock
Lean releases. The dual room, strict reconstruction and
weighted obstruction are written with the cited proof.
