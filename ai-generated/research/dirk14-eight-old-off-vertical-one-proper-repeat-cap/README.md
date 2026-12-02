# The all-off restored single proper repeat also fails with a vertical second defect

Use the [original regular restored 8+12 fold](../dirk14-eight-old-restored-forced-origin/README.md),
with all twelve individual late weights nonzero, all late numerical
labels disjoint from the three actual measured old clocks, and
exactly one repeated numerical label, a proper pair at $q\ne0$.
An order-fourteen completion is impossible if the actual second
defect $H=D_2$ has zero pool at every numerical label. Signed weights
and zero scalar mass at the repeat are permitted. The nonzero-pooled
case has a [separate proved exclusion](../dirk14-eight-old-off-diffuse-one-proper-repeat-cap/README.md).
These results close the specified one-proper-pair chart, not the
unrestricted real twenty-stage problem.

## Actual S is necessarily diffuse

The true $D_0=D_1=0$ and exact rank $\dim W_8=4$ follow from
the forced-origin proof. There is a unique first physical origin
with zero self and zero $H,S$ entries, where $S=MH$ is the actual
reverse transpose and $M=N^\mathsf T$ in reverse chronology.
The first proper row at $y$ is the actual trapezoid, so its
true height $h=H/w$ is $y^3/6\ne0$. Since all numerical pools
of $H$ are zero and the proper pair is the only repeat,
$H$ is supported on exactly those two physical pair columns,
and $y=q$.

Consider the first exterior proper row, at $u\ne q,0$.
Before it the only proper numerical donor is $q$, regardless
of whether its second copy has already returned. Every earlier
$q$ copy has the same actual $h_q=q^3/6$: the exact constant
and linear laws fix the pooled $q$ tap at each such row.
At $u$, $H_u=0$, so its true scalar precision two on $0,q,u$
gives pooled $q$ tap $u^3/[6q(u-q)]\ne0$.
The genuine $\widehat A h=S/w$ read therefore makes $S_u\ne0$.
The row is a singleton, so this is a nonzero numerical $S$
pool. There has been no compression of rooted stage values.

The true $S\in W_{10}$ annihilates $BP_6$. Hence it has at
least eight nonzero numerical pools by interpolation, since
$B$ is nonzero on all physical late labels. At least seven
of these numerical supports are proper exterior to $q$.
The clock pads are independent on that exterior support,
and $H$ is an independent pair vector. The strict ranks
therefore give exactly
\[
 W_{10}=\langle H,S\rangle,\quad
 W_9=\mathbb RH+SP_1,\qquad
 W_8=\mathbb RH+SP_2 .
\]
The existing old overlap positions are not needed in
these rank or literal donor calculations.

## Audit of the common chronological transfer

Write $s=S/w$ and $Jp(x)=\int_0^xp(t)\,dt$. The actual
original scalar and mark grades just earned are
\[
 \widehat A[p(X)] = Jp(X)+h K_H(p)+s K_b(p),\quad
 \widehat A[X^j s]=h c_j+s R_j(X)\quad(j=0,1),
 \qquad \widehat A[X^j h]=q^j s .
\]
Here $p\in P_5$, $K_H(p),c_j$ are constant, $K_b$ is zero
on $P_2$, $K_b(P_{3+i})\subset P_i$ for $0\le i\le2$, and
$R_j\in P_{j+1}$. The formulas use the real normalization
by each live weight; they follow from the actual $D_3,D_4,D_5$
and true $M$ grade descents. There are nine distinct nonzero
exterior proper clocks, so all next separated contacts
required by the prior proofs really exist.

The following prior three arguments use these very same
literal reads, the first singleton pure scalar contact, and
chronological exterior labels. Their old-geometry premises
previously supplied the above grade and proper-label counts,
rather than a specific shared donor in the local calculation:

| First unequal pair height | Prior transfer, now with all donors actually off |
| --- | --- |
| Before any exterior proper | Impossible directly: every $q$ row sees only $0,q$ and has the same true trapezoid height. |
| After exactly one exterior proper | [Early H change](../dirk14-eight-old-vertical-d2-early-y-cap/README.md); the two unequal original pair rows eliminate the H coefficient and the scalar and marked effective contacts use only the actual labels. At the optional Lobatto polar, the omitted-axis correction is zero because $q$ is included as an effective contact. |
| After exactly two exterior proper | [Middle H change](../dirk14-eight-old-vertical-d2-middle-y-cap/README.md); the same original first two exterior contacts and unequal pair define its third effective contact. No old overlap or pure original row is presumed. |
| After three or more exterior proper, or always equal | [Late or flat H](../dirk14-eight-old-vertical-d2-late-y-cap/README.md); the total removed $q$ tap is $s_i/h_q$ while flat, and its true $p(q)$ restoration in the virtual fourth is unchanged. A fourth exterior is necessary even without the virtual row. |

In all three transfers every numeric exterior in the present
case is a singleton, so the additional waiting/exterior-repeat
possibilities admitted by the predecessors cannot add any
donor here. The argument does not identify a repeated
physical row with an automatic evaluation. It forces each
case to fail at a specified scalar or marked contact.
The order-fourteen bound for unrestricted tableaux is
unchanged.

## Replay

From this directory with Python/SymPy:

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```

The replay checks the first true $P_2$ tap and runs the
canonically pinned early, middle and late exact arithmetic.
The chronological transfer and original flags are justified above.
