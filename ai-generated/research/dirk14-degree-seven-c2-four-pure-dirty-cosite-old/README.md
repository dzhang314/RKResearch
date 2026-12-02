# A literal four-pure old decoder bank with a genuinely dirty second co-site row

This is a **partial real old bank**, not a weighted 20-stage
tableau or an ordinary order-fourteen result. It changes a
hypothesis of the closed five-pure endpoint fold: the physical
old clock $c=1$ no longer has any pure copy through size seven.
There are exactly four actual old pure sites. All twelve old
physical rows are lower triangular over $\mathbb Q(\sqrt{14})$,
and their ordinary rooted profiles through size seven and exact
feature ranks are replayed.

Start from the first seven physical rows of the
[generic real two-anchor old fixture](../dirk14-degree-seven-c2-two-anchor-twelve-old-fixture/README.md),
unchanged. Retain its scalar and marked low-profile polynomials
$P,G,R_0,R_1$ with its original two-anchor contribution $L$,
and the old initial scalar numerical sites
$S=(0,4/7,(6-\sqrt{14})/11,(6+\sqrt{14})/11,1)$.
Its row 7 has actual clock $1$ and actual mark $q_7=P(1)=1/35$.

## The new literal dirty co-site and original ninth restoration

At a second **physical** row at $1$, set the genuine mark
$q_8=1/70$. Pay $Jp(1)+q_8(G(p)(1)+L(p,1))$ on all
scalar inputs through degree five, using the actual numerical
cardinals on $S$ and the historical two anchor taps.
The scalar tap into the numerical label $1$ is taken
entirely on physical row 7; the new physical self is zero.
Then the available off-anchor $q$ inputs are exactly
$P(c)$ wherever a nonzero tap is used.
Both centered mark slopes vanish at $1$ and
$JP(1)=J(cP)(1)=0$ by the original exact polynomial relations.
The two genuine marked actions are therefore
$Aq=q_8R_0(1)$ and $A(cq)=q_8R_1(1)$.
The old anchor taps give precisely the actual new
nonzero $q_8$, not a free surrogate row value.
The literal rooted census below checks this directly.

The ninth row retains its original real clock $d=15/16$
and actual mark $m=825/401408$.
Its centered $(c-1)q$ equation cannot see the difference
between the two endpoint marks. It therefore has the same
old exact marked contact. Let $W_1$ be its prescribed raw
numeric scalar tap at $1$, and let $S_0$ be its off-anchor
$q$ action calculated with $P(1)$ on the whole endpoint tap.
Split off the actual donor coefficient

$$
 p_8=(S_0-mR_0(d))/(P(1)-q_8),\qquad p_7=W_1-p_8 .
$$

This makes the actual uncentered $q$ action exact while
leaving the whole scalar row and its centered mark
unchanged. The denominator $P(1)-q_8=1/70$ is live,
and both literal taps are nonzero.
No upper-row lookahead is used.

## Four true pure sites and exact old decoder

Append three actual physical rows at $c=1/8,1/3,7/8$,
with zero taps to the cubic anchors or earlier appended
pure rows. For each, its seven available non-anchor old
physical donors and its own self solve exactly the six
scalar primitive equations for $1,c,\ldots,c^5$ and
the two genuine zero reads $Aq=A(cq)=0$.
Thus it kills $F_6=hP_1+qP_1$ and is a real pure
evaluation through order-seven rooted size. The
replay checks all 85 **original rooted stage profiles**
on the complete twelve physical rows, including the
distinct dirty marks on rows 7 and 8.

The exact feature rank of $P_7+F_6$ is twelve. The
actual cumulative defects satisfy
$F_3=0$, $F_4=\mathbb R h$,
$F_5=hP_1+\mathbb Rq$, $F_6=hP_1+qP_1$,
$F_7=hP_1+qP_2$.
The old padded ranks
$\dim F_7,\dim(F_7+cF_7),\dim(F_7+cF_7+c^2F_7)$
are still $5,6,7$ by actual matrix rank.
The four pure actual physical rows are exactly
1, 10, 11, 12. Thus their reflected numerical
hull in $X=1-c$ has degree four and roots

$$
                 1,\quad 7/8,\quad 2/3,\quad 1/8 .
$$

There is no pure old reflected origin $X=0$.
The old scalar decoder acts as literal evaluation
on these four copies and vanishes on the actual
$F_6$ kernel; each pure row kills $F_6$.
The change in this bank is consequently an actual
old-copy/endpoint change, not a retune within the
five-copy no-go. None of the higher printed
moment shapes, new weighted stages, new flag
closure or an ordinary method is asserted.

## Replay

Python 3 and SymPy. Use the canonical generic
twelve-old packet, whose manifest is pinned in
the exact replay. No interval arithmetic is used.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
