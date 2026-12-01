# A causal same-clock quotient forces strict descent of the restored flags

The following elementary lemma is independent of rooted
tree identities. Its application is to the exact real
[restored eight-old/twelve-live-late fold](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md)
with true $D_0=D_1=0$; it is not a general width theorem.

## Causal clock-quotient lemma

Let $\mathcal A$ be a real lower triangular matrix in
physical chronology, let $X=\operatorname{diag}(x_i)$
act by the actual numerical clocks, and write
$\mathbf x=X\mathbf1$. Suppose $U$ is a linear space
invariant under both $X$ and $\mathcal A$ and that

$$
 \mathcal A\mathbf x-\tfrac12 X^2\mathbf1\in U,\qquad
 \mathcal A X^2\mathbf1-\tfrac13 X^3\mathbf1\in U .
$$

Then $\mathbf x\in U$. In particular these premises
are impossible if $\dim U$ is less than the number
of distinct nonzero clock labels. The lemma allows
repeats and zero coordinates of quotient clock vectors.

### Exact same-clock pivots and triangular section

Clock cardinals on the finite distinct clock set
give the spectral projections of $X$. Invariance of
$U$ under $X$ makes $U$ the direct sum of its pieces
supported at the individual numerical clock groups.
Within **each** group, visit physical coordinates
in their original chronological order. Select a
coordinate as a pivot when its evaluation functional
on that group's piece of $U$ is independent of the
earlier selected evaluations. A retained coordinate
$i$ has, on that piece, its evaluation equal to a
linear combination of earlier pivots $p<i$ **at the
same clock**. These earlier pivots suffice even if
other-clock groups are interleaved or this clock
group has additional pivots later.

For each retained $i$ let the quotient coordinate
map subtract that combination:

$$
        (Tv)_i=v_i-\sum_{p<i,\ x_p=x_i}c_{ip} v_p .
$$

The number of pivots in a group is its dimension,
since all its coordinate evaluations span its dual.
So there are exactly $\dim U$ pivots in total.
Let $E$ be the section inserting zero at every pivot
coordinate and the prescribed entries at retained
coordinates (in their inherited physical order).
Then $TE=I$ and $TU=0$, so $\ker T=U$ by dimension.
The same-clock property gives $TX=\bar X T$, where
$\bar X$ is diagonal with the retained clocks.
This quotient does not require inverting any
coordinate value of the constant vector.

Set $\bar{\mathcal A}=T\mathcal A E$.
It is lower triangular: output $i$ of $T$ uses only
physical rows at or before $i$, and $\mathcal A$
in any such row cannot read a later retained column.
Also $I-ET$ has image contained in $U$.
Since $\mathcal A U\subseteq U$, it follows that
$T\mathcal A=\bar{\mathcal A}T$.
Thus both the causal section and the intertwining
are consequences of the **earliest** pivots,
not of a general similarity transform.

### Earliest nonzero quotient clock component

Put $e=T\mathbf1$. The assumed two identities become

$$
 \bar{\mathcal A}\bar X e=\bar X^2e/2,\qquad
 \bar{\mathcal A}\bar X^2e=\bar X^3e/3 .
$$

If $\bar X e$ were nonzero, choose its earliest
nonzero entry $i$. All earlier entries of both
input vectors vanish, whether the zero is in
$e$ or the clock. Since $e_i x_i\ne0$, the two
true diagonal equations force respectively
$\bar{\mathcal A}_{ii}=x_i/2$ and $x_i/3$,
impossible at $x_i\ne0$.
So $T\mathbf x=\bar X e=0$ and $\mathbf x\in U$.
If that vector belongs to $U$, its spectral
pieces at **every nonzero clock** are nonzero,
linearly independent, and belong to $U$.
This proves the stated dimension obstruction.

## Restored true flags are 4,3,2,1,0

In the restored frame, use both indices in reverse
chronology and conjugate the actual $N^\top$ by
the individually live weight diagonal. The resulting
lower triangular $\mathcal A$ executes the actual
normalized defects:
$\mathcal A X^j\mathbf1-X^{j+1}\mathbf1/(j+1)=D_j/w$.
The real scalar rule and actual overlap clocks give
at least six distinct nonzero proper late labels:
there are at least five distinct genuine off labels
including origin by the continuous squared-hull test,
and two further distinct nonzero old overlap labels.

For every $j\ge8$ in these grades, the true
$X W_{j+1},N^\top W_{j+1}\subseteq W_j$
follows from the rooted residual shifts in the
restored rank theorem. If two consecutive
grades coincide while the common space contains
$H=D_2$, normalize it by the same live weight
diagonal to obtain a space $U$ invariant under
both $X$ and $\mathcal A$. It contains $H/w$,
and the true first reverse defect is zero.
The lemma applies, contradicting dimension at
most four versus at least six proper clocks.
So $W_8\supsetneq W_9\supsetneq W_{10}\supsetneq W_{11}$:
each equality would contain $H\in W_{11}$.

The restored theorem gives $\dim W_8=4$.
Also $H\ne0$: at the earliest nonzero late clock
the original $D_1=D_2=0$ would be inconsistent
by the two original self equations, the
[zero-defect lemma](../dirk14-eight-old-restored-d2-zero-pool-ledger/README.md).
Therefore $\dim(W_8,W_9,W_{10},W_{11})=(4,3,2,1)$.
If $W_{12}$ were nonzero it would equal $W_{11}$
and contain $H$, giving the same contradiction.
Hence $W_{12}=0$ (and all subsequent grades vanish).
In particular no saturated lower-grade branch
can survive, including vertical multi-copy groups.

## Replay

Run python3 -B replay.py with SymPy, compare
expected.txt and run sha256sum -c SHA256SUMS.
The replay illustrates the general construction
with interleaved groups, two pivots in one group,
a zero quotient constant entry at a proper
retained row, and exact causal intertwining.
The universal proof is the argument above.
