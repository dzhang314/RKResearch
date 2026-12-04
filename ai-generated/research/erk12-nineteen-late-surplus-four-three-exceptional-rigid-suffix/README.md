# The entire exceptional four/three chart has the same eight physical final slots

**Theorem.** In a real width-nineteen ordinary ERK12 tableau in the aligned
late-surplus, full-spread, one-clock-escape four/three chart, the final
eight original physical slots are forced:
\[
\begin{array}{c|cccccccc}
 i&12&13&14&15&16&17&18&19\\ \hline
 \text{reverse role}&\text{fifth distinct score}&b&a&
  \text{exceptional break}&\text{first double}&
  \text{first half}&\text{first backward defect}&\text{terminal}.
\end{array}                                                        \tag{1}
\]
The labels \(a,b\) are in reverse order of first scoring, not sorted
by numerical value. No restrictions on the defect clock, its
stationarity, or equality of forward clocks 6 and 7 are required.

By the [regular-double exclusion](../erk12-nineteen-late-surplus-four-three-regular-complete/README.md)
the reflected double \(\xi=2t\) is one proper fixed failure; call the
other \(\eta\). Write \(\beta=1-\xi,\ \epsilon=1-\eta\) for their
forward abscissae, \(\rho(X)=\pi(1-X)\) for the normalized cubic
in that variable, and \(\mathbf w\) for the genuine forward
cubic. Physical slots **3--11** consist of two distinct nondirty
\(\beta\)-peers, five rows having nonzero third-adjoint weights
on five distinct new labels, and exactly two further rows. There
are two alternatives:

* If a compensated-scored, zero-adjoint witness at \(\epsilon\)
  is pure through grade six, write \(e\) for that row. The other
  slot is a nondirty row \(j<e\) off \(\beta\) with \(c_j\ne0\),
  \(w_j\ne\rho(c_j)\), and zero third-adjoint read. Its individual
  tap into \(e\) is nonzero and determined below. Here \(e=9,10\)
  or \(11\), and \(e\ge10\) if \(c_6\ne c_7\). This alternative
  always applies when the backward defect clock differs from \(\eta\).
* Otherwise the backward defect clock is precisely \(\eta\). The
  two further rows are both compensated-scored at \(\epsilon\)
  with zero third-adjoint read. Together with 18 they are the
  entire support of the backward defect. They are nondirty, have
  cubic amplitude zero, and have three distinct forward accessory
  values. In this case no claim about a single honest row or about
  the tap formula is made.

In either alternative, if \(c_6=c_7\), then **exactly one** of
the equal-clock pairs \(4,5\) and \(6,7\) has abscissa \(\beta\).
No assertion that width nineteen is globally impossible follows.

## Ten earlier slots are already occupied

The [stationary theorem](../erk12-nineteen-late-surplus-four-three-exceptional-stationary-fibre/README.md)
and [nonstationary theorem](../erk12-nineteen-late-surplus-four-three-exceptional-nonstationary-five/README.md)
supply two nondirty original peers at \(\beta\), distinct from 18
and both measured doubled sites, **strictly before** the fifth score
in forward order. The five already measured individually active
numerical labels are the half, double, \(a,b\), and the fifth score.
Before it in *reverse* order there cannot be a nonzero third adjoint
\(g_i\) on any other label: off the double nonzero \(g_i\) implies
nonzero \(B_i\), and the zero-clock reads have \(g_i=0\) up to that
point by the [firstness proof](../erk12-nineteen-late-surplus-four-three-fifth-scored-clock/README.md).
There are exactly ten distinct individually active labels
([rank and residue proof](../erk12-nineteen-late-surplus-four-three-rigid-two-failure-tail/README.md)).
Thus **five further** physical rows before the fifth score have
nonzero \(g\) at mutually distinct new labels. At these off-double
reads \(w_i=\rho(c_i)\ne0\), individually, without a sign assumption.

The [live-square theorem](../erk12-nineteen-late-surplus-four-three-live-square/README.md)
also supplies a row \(e\) before the fifth score at the other failure
\(\epsilon\) with \(B_e\ne0,\ g_e=w_e=0\). It is nondirty by the
compensated identity \(B_i(d_f)_i=0\), where \(d_f=Ac-c^2/2\).
Here \(B=v+2d\) denotes the true compensated ordinary score.
Neither 1 (zero forward abscissa) nor 2 (dirty) is this row.
The forward origin and the dirty 2 both have \(g=0\), also when
the two adjoint invariant fibres are co-located: on a stationary
chart \(Bw=Tg\); on a nonstationary one both \(d,Z\) vanish at
2 and the nonendpoint double misses 1, with \(w_1=w_2=0\).
We have counted at least \(2+2+5+1=10\) distinct earlier physical
slots. At the other end there are eight distinct slots **including**
the fifth score: the roles displayed in (1) in their indicated
order. There is therefore at most one free slot. The key is to
prove that it must also be physically *before* the fifth score.

## An honest witness forces exactly one nonmodel donor

Suppose first a witness \(e\) as above is pure-six-zero: all genuine
primal defects through grade six vanish there. This is automatic
off the backward defect clock, since \(v_e=B_e\ne0\),
\(\operatorname{diag}(v)U\subset K\), the local adjoint invariant
space is zero, and \(w_e=0\). The claimed lower timing of \(e\)
is the [actual honest-path bound](../erk12-nineteen-nonneutral-four-three-pure-six-zero-path/README.md).

A genuine input of grade at most five is
\[
 z_i\coloneqq[\rho(c_i)-w_i]\,c_i(c_i-\beta)+\gamma(d_f)_i,       \tag{2}
\]
with \(\gamma\) chosen to make \(z_2=0\). Every dirty row has
the same clock \(c_2\), the same nonzero \((d_f)_2\), and \(w_i=0\),
so this same scalar also cancels *every* dirty row. On nondirty rows
the input vanishes at the origin, at every doubled peer, and at
every cubic model read. Its exact scalar part is
\(\rho(X)X(X-\beta)\): the remaining terms are genuine pure
columns of grade at most five. Thus honesty and strict explicitness
give the original single-stage equality
\[
           \sum_{k<e} A_{ek}z_k
               =\int_0^\epsilon\rho(X)X(X-\beta)\,dX\ne0 .        \tag{3}
\]

For the nonzero assertion let
\(D(X)=132X^5-330X^4+300X^3-120X^2+20X-1\), the fixed polynomial
with the five distinct interior Lobatto abscissae as roots.
Since the cubic \(\rho\) contains the other three and has
leading coefficient \(-1\), the integral is
\(-\frac1{132}\int_0^\epsilon X D(X)/(X-\epsilon)\,dX\).
For each root \(e_0\) of \(D\), this last integral, without its
factor \(-1/132\), equals \(J(e_0)\), with
\[
 J(Y)=957Y^6/5-847Y^5/2+325Y^4-100Y^3+10Y^2 .
\]
Indeed integrate \(X[D(X)-D(e_0)]/(X-e_0)\) term by term.
The exact resultant \(\operatorname{Res}(D,J)=172369708203/12500\)
is nonzero; no choice of either failure or ordering of inlet
clocks is needed. In particular (3) holds even with repeated abscissae
elsewhere in the tableau.

It follows that some earlier nondirty off-double \(j<e\), at a
nonzero forward abscissa, has both \(A_{ej}\ne0\) and
\(w_j\ne\rho(c_j)\). It cannot be one of the five new g-reads
because those are all model. Nor can it be 1,2, the two doubled
peers or \(e\). Thus it spends the last available physical slot.
All other earlier summands in (3) vanish. In particular
\[
 A_{ej}=
 \frac{\displaystyle\int_0^\epsilon\rho(X)X(X-\beta)\,dX}
      {[\rho(c_j)-w_j]c_j(c_j-\beta)} .                           \tag{4}
\]
This is an individual tap in the original \(A\), not an aggregate
over an abscissa or an inference from a diagram.

## When the witness is not honest, two silent original peers are forced

It remains to account for the case in which there is no honest
compensated-scored zero-adjoint witness at \(\epsilon\). Necessarily
\(\alpha=\eta\ne\xi\), so the line \(K^\eta=\mathbb R d\) is
one-dimensional, and \(d_iw_i=w_{18}d_i\).
On this fibre \(U=\langle d_f,u_*,Cu_*\rangle\) has only the
single accessory \(u_i=(u_*)_i\) on nondirty rows. Nonhonesty
of the witness above means \(u_e\ne0\). Since
\((v\odot u_*)^\eta=k d\), a zero \(d_e\) would give
\(v_e=B_e\ne0\) and \(u_e=0\). Thus \(d_e\ne0\).
The true \(d\odot d_f=(d_f)_{18}d\) now makes the entire support
of \(d\) nondirty, and stationarity makes \(w=0\) on that support.

On these sites the entire \(E_6\)-carrier has rank at most two:
it comprises \(1,u_*\). Its supported annihilators lie on the
single line \(K^\eta\), so there are at most three such sites.
If their accessory value were the constant \(h\), evaluation at
18, where \(v_{18}=-2d_{18}\), would give \(k=-2h\).
Then \(B_eu_e=(v_e+2d_e)h=0\), impossible. If there were
only two distinct accessory values, the genuine \(d\)-moments
on \(1,u_*\) would make both nonempty \(d\)-pools zero separately,
requiring at least four sites. Consequently the support has exactly
three sites, all with distinct accessory values. One is 18.
At either of the other two,
\[
        v_i u_i=-2u_{18}d_i,\qquad
                       B_i u_i=2d_i(u_i-u_{18})\ne0 .
\]
Thus both sites have \(B_i\ne0\), and \(g_i=0\) because
\(B_iw_i=Tg_i\) there and \(w_i=0\). Both are strictly before
the fifth score in forward order: at \(x=\eta/t\notin\{0,2\}\)
the actual primitive \(V_i=B_i x^2(x-2)^2/4\) is nonzero, and the
first reverse \(V\)-read is the fifth score itself with \(g\ne0\).
Neither can be 1 or 2. The second witness is therefore again an
additional, genuinely distinct earlier physical slot. This proof
does **not** convert a nonhonest witness into an honest one.

In both cases eleven places now precede the fifth score and eight
roles occur from it through 19. This proves (1), and accounts
exactly for all nine slots from 3 through 11. In particular the
five off-double \(g\)-reads there are all at distinct new labels.

Finally, physical 4,5 are same-clock unequal-amplitude nondirty
peers, and when 6,7 coincide they too are nondirty and have unequal
amplitudes; their common clock is different from the 4,5 clock by
the [literal prefix](../erk12-nineteen-nonneutral-four-three-seventh-row/README.md).
An equal-clock unequal-amplitude pair off the double must have a
zero \(g\)-read, since a nonzero one always has the fixed model
amplitude. In the honest case only one eligible exceptional slot
\(j\) is available this early: \(e\ge9\). In the nonhonest case
all eligible silent sites outside the double lie at the **same**
abscissa \(\epsilon\). Both distinct early clock pairs cannot
therefore be off-double. Since the pairs are at different
abscissae, exactly one is the doubled pair.

This is a conditional-chart written theorem plus a rational arithmetic
replay. It neither supplies a nineteen-stage method nor changes the
unrestricted real bound.
