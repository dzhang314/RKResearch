# Four distinct scored amplitudes at a stationary exceptional double

**Theorem.** In the real ordinary ERK12 width-nineteen aligned late-surplus
full-spread one-escape four/three chart, suppose \(\xi=2t\) **is** a
proper fixed failure. Write \(p=\pi(\xi)\), and assume the backward
quadratic defect satisfies
\(\mathbf d\odot\mathbf w=w_{18}\mathbf d\). This is automatic when
the backward invariant clocks \(\alpha,\xi\) are distinct. Then:

* At \(\xi\) exactly **four physical rows** have nonzero compensated
  ordinary score \(B_i\); they are also exactly the four nonzero
  third-adjoint reads there. Their forward cubic amplitudes
  \(a_1,\ldots,a_4\) are distinct and none belongs to \(\{0,p\}\).
  The first two (in reverse physical order) have the fixed values
  \(T\) and \((p-T)/(1-\lambda)\). The other two occur physically
  *before* the fifth reverse score.
* If \(\alpha\ne\xi\), these are the only nondirty rows on the
  doubled fibre. If \(\alpha=\xi\), any additional nondirty row
  must be the silent first backward pivot 18 and must repeat one
  of those four amplitudes. In this latter possibility the two
  equal-amplitude peers support \(\mathbf d\). If \(\mathbf d\)
  is instead on the dirty block, there is no extra nondirty peer.
* Let \(\omega_\xi>0\) be the fixed Lobatto mass. With \(\ell_j\)
  the cardinal cubic for the four distinct \(a_j\), their actual
  compensated weights are
  \[
                  B_j=\frac{\omega_\xi p}{p-a_j}\ell_j(0).       \tag{1}
  \]
  These are ordinary weights too if \(\alpha\ne\xi\).
  In particular the whole third adjoint needs at least 13 nonzero
  physical slots, leaving at most six zeros.

This is not an exclusion of a fixed double. In particular one must not
reuse the two-pair, two-amplitude conclusion of the *regular* case.

## The quadratic measured at the first two reads

Use the measured normalization from the
[reciprocal inlet](../erk12-nineteen-late-surplus-three-adjoint-inlet/README.md).
The invariant row \(\mathbf Z\) is supported at \(\xi\) and is
normalized to zero at the backward defect pivot if that pivot has
the same clock. At the first doubled measurement \(B_i=g_i\ne0\).
At the exceptional repeat the two-component pairs \((B_i,g_i)\)
are independent. Both measurements have
\(Z_i=B_i-\lambda g_i\). Here \(\lambda\) is the actual reciprocal
coefficient, **not** \(T/p\) at an exceptional double.

Under the stated stationarity, the
[actual product relation](../erk12-nineteen-late-surplus-four-three-fifth-scored-clock/README.md)
gives \(\mathbf B\odot\mathbf w=T\mathbf g\) everywhere,
and \(T=-4\pi(t)\ne0\). On this fibre
\(\mathbf B\odot(\mathbf w^{\odot2}-p\mathbf w)\) lies in
\(K^\xi\): the ordinary part does by the true square and
\(\operatorname{diag}(\mathbf v)U\subset K\), and if
\(\alpha=\xi\) the added \(\mathbf d\) sees only the one amplitude
\(w_{18}\). In the co-located case this product is zero at 18
since \(B_{18}=0\); in the distinct case \(K^\xi\) is already a
single line. Calibration at the first measured doubled site gives
on every physical peer
\[
          B_i w_i(w_i-p)=\sigma Z_i,\qquad
                 \sigma\coloneqq \frac{T(T-p)}{1-\lambda}.        \tag{2}
\]
The exact finite exceptional inlet ledger below verifies
\(T\ne p,\ \lambda\ne1,\ p\ne0\), hence \(\sigma\ne0\).

At either measured site \(B_i\ne0\), otherwise \(g_i=0\) too.
Substitute \(g_i=B_iw_i/T\) and the calibrated \(Z_i\) in (2).
The resulting monic quadratic is
\[
              w_i(w_i-p)=\sigma(1-\lambda w_i/T).
\]
Its first root is \(T\); its other root is
\(w_*=(p-T)/(1-\lambda)\), by their product \(-\sigma\).
Independent \((B,g)\) ratios force the exceptional repeat to
take \(w_*\). The real checker additionally separates \(w_*\)
from \(0,p,T\) in every fixed-double inlet choice.

The same quadratic applies at **every** nonzero-\(B\) doubled
read strictly before the fifth score in reverse chronology.
Indeed the [firstness theorem](../erk12-nineteen-late-surplus-four-three-fifth-scored-clock/README.md)
makes the incoming compensated sums at its two already new
labels \(a,b\) vanish separately up to that point. Therefore
the doubled receiver still has precisely the same incoming
positive moments as if only normalized labels 1,2 were present.
In particular the true marked fourth primitive on its left is
\((20B_i-8g_i)/3\); on its right it is
\(32B_i/5+(-8/3+4\lambda/15)g_i+4Z_i/15\). Their difference
gives \(Z_i=B_i-\lambda g_i\). This uses exactly the two genuine
calibrations in the [seventh-rank proof](../erk12-nineteen-late-surplus-three-adjoint-forced-seventh/README.md).
No such equality is assumed at the later two peers.

## A four-node signed quadrature identity, not four similar reads

Every \(B_i\ne0\) is forward nondirty by the [compensated
dirty-block identity](../erk12-nineteen-late-surplus-four-three-regular-distinct-exclusion/README.md).
Thus (2) implies \(\mathbf Z\) is zero on dirty rows. On nondirty
doubled rows the invariant pure \(U\)-features have at most one
direction, since \(U=\langle\mathbf d_f,\mathbf u_*,C\mathbf u_*\rangle\).
The true square \(w^2-pw\) is nonzero at the first measurement,
so it supplies that direction. The local carrier for \(E_6\) on
those rows is consequently the span of the evaluations of
\(1,w,w^2\). In particular, repeated nondirty amplitudes give
literal differences in \(K^\xi\). The genuine \(Z\) annihilates
all three moments \(1,w,w^2\).

First suppose \(\alpha\ne\xi\). Here \(K^\xi=\mathbb R Z\).
No nondirty amplitude can repeat, as the resulting literal pair
contrast would be independent of \(Z\), already nonzero at the
two distinct amplitudes \(T,w_*\). The three annihilated moments
then require at least four nonzero reads on distinct amplitudes.
The rank-three carrier and one-dimensional null space allow at
most four nondirty coordinates. Thus all four are nonzero
\(Z\)-reads, and by (2) are scored, with \(w_i\ne0,p\).

If \(\alpha=\xi\), the backward defect sees just one \(w_{18}\)
on its support, and also just one forward dirty amplitude by
\(\mathbf d\odot\mathbf d_f=(d_f)_{18}\mathbf d\).
When its support is dirty, it accounts for a relation disjoint
from all nondirty rows, and the preceding rank-one proof applies
on the nondirty block. Otherwise its support is nondirty and
has a constant amplitude. It has at least two sites since
\(\mathbf d\) kills the constant. Their literal contrast and
\(Z\), the latter already nonzero at two different amplitudes,
use up the whole rank two. In particular precisely two sites
have this repeated amplitude and the true \(\mathbf d\) is
their contrast up to a nonzero factor. Every other nondirty
amplitude is a singleton. At least four distinct amplitudes
have nonzero \(Z\)-pool: if all pools vanished, \(Z\) would be
the same single pair contrast; if between one and three were
nonzero the Vandermonde moments of orders 0--2 forbid them.
There are therefore at least five nondirty coordinates including
the repeated one, and at most five by the local rank-three
carrier and rank-two null space. Exactly four distinct
amplitudes remain, all with nonzero pool, all outside \(0,p\)
by (2). One of the repeated peers is 18, \(B_{18}=Z_{18}=0\);
its other peer is necessarily scored. Thus there are precisely
four scored sites, one per amplitude, also in this case.
All have nonzero \(\mathbf g\)-read. Since before the fifth
reverse score only \(T,w_*\) are allowed, the other two must
be physically earlier. The fifth score itself is off-double.

Finally the true compensated ordinary residue on constants at
this proper failure reads
\(\sum_i B_i(p-w_i)=\omega_\xi p\), since
\(\mathbf B\odot\mathbf w=T\mathbf g\) and \(\mathbf d\) kills the
localized constant. For \(m=1,2,3\) the corresponding sum with
\(w_i^m\) inserted is zero by (2) and the three \(Z\)-moments.
Therefore on cubics the weights \(B_i(p-w_i)\) realize
\(\omega_\xi p\) times evaluation at zero. The four distinct
nodes give (1) by ordinary interpolation. This conclusion does
not posit any sign for an individual tableau entry.

The replay uses the existing exhaustive fixed-inlet isolations,
including both possible fifth-clock roots at an exceptional half
when present, and checks all additional nonzero comparisons with
rational interval arithmetic. As before there are ten distinct
individually active labels; the four at this one require at least
\(9+4=13\) nonzero physical \(\mathbf g\)-entries in total.
