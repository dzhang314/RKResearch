# Complete real order-fourteen exclusion for the restored 8+12 fold with true D0=D1=0

There is no real ordinary DIRK tableau satisfying **all** the order conditions through fourteen and all the following physical assumptions.

1. Its first eight rows are the [literal regular eight-old bank](../dirk13-two-free-copy-eight-bank/README.md) with its degree-five decoder, at a nonzero real scale and any ratio in that bank's stated regular domain. The old weight vector is supported on the three old copy rows. In the clock $X=1-c$ those copy labels are $1,a,b$, distinct with $a,b\ne0$.
2. It has exactly twelve late rows, each with a nonzero individual real weight. There is exactly one physical late row at each of $a,b$ and none at $1$. Other late clocks may repeat arbitrarily, have arbitrary signs, and have any pooled scalar weights. Let $N$ be the actual lower triangular late block.
3. The actual old-to-late action is the [restored split](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md): on an original stage input $v$ it is the exact forward primitive of the old decoder plus $N$ on the original late residual after subtracting the evaluated decoder. With $B(X)=(X-1)(X-a)(X-b)$ this split obeys the literal $N\sigma=B^2$, for $\sigma=-(B^2)'(X)$ evaluated at the late clocks.
4. With $w$ the twelve actual late weights, the two actual defects
\[
        D_j=N^\top(wX^j)-wX^{j+1}/(j+1)
\]
vanish for $j=0,1$.

This is not a theorem that general order-fourteen tableaux can be put in this frame. In particular it does not exclude a different old bank or split, singular regular-bank ratios realized by other coefficients, a missing or repeated proper old overlap, a zero-weight late helper, changing the restore, or nonzero true $D_0$ or $D_1$. It does not raise the general lower bound at width twenty or change the [verified width-21 upper](../dirk14-twenty-one-restored/README.md).

## Common original order evidence

Assume such a tableau. The original rooted conditions give the real scalar rule on $P_{13}$ and the actual $D_j\in W_{13-j}$ used by the [rank theorem](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md). Here $W_j$ is the annihilator of the actual rooted late residuals through size $j$; it is not a freely chosen flag. That argument also gives true $X$ and $N^\top$ lowering to the next available grade, $\dim W_8=4$, and at least five distinct late clock groups off the three old labels. Indeed the earliest physical late reverse row is an off origin by $D_0=D_1=0$, and the old endpoint plus that origin and at most five other distinct labels would give a degree-at-most-twelve weighted hull square whose discrete sum is zero but whose continuous integral is strictly positive. Thus there are at least six distinct nonzero late clocks including $a,b$. The [causal quotient lemma](../dirk14-causal-clock-quotient-strict-flag/README.md) gives $\dim(W_8,W_9,W_{10},W_{11},W_{12})=(4,3,2,1,0)$ in the original, possibly repeated, physical chronology.

Set $H=D_2$ and $S=N^\top H$ in physical coordinates. In reverse chronology divide by the individually live weight diagonal only when passing to heights, so the actual normalized reverse matrix is lower triangular. The first nonzero late reverse clock $x$ has self $x/2$ by the true $D_1=0$ read, and its original $H/w$ is $x^3/6\ne0$. Thus $H\ne0$, without any assumption about the pooled scalar or defect weights.

## All support cases of the true H

A physical clock group carries $H$ if at least one of its coordinates has nonzero $H$, even when its grouped sum vanishes. An **off** group here means a late numerical clock outside $1,a,b$.

| Actual support and pooling | Exact prior implication |
| --- | --- |
| Any off group has nonzero sum of actual $H$ | [Complete nonzero-pooled diffuse exclusion](../dirk14-eight-old-diffuse-d2-complete-cap/README.md); it includes chronological repeats, all origin-return timings, and placement of the two old overlaps. |
| Every off coordinate is zero in $H$, and both overlap coordinates are live in $H$ | [Double-local rank-four exclusion](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md). |
| Every off coordinate is zero in $H$, and only one overlap coordinate is live in $H$ | [Complete one-local exclusion](../dirk14-eight-old-one-local-axis-complete-cap/README.md). |

The $H=0$ alternative was already impossible. Every remaining branch has a genuine off group with nonzero individual entries but zero sum, hence at least two actual cancelling nonzero entries in that group; all off sums are zero. Let $m_H$ count distinct numerical groups carrying actual $H$ across **all** late rows, including the old overlap labels when their entries are live. The following subset of the exclusions does not need any pooled sign or nonzero assumption.

| Physical $m_H$ | Exact leaf |
| --- | --- |
| At least five | [High-support true polynomial flag](../dirk14-eight-old-vertical-d2-high-support-cap/README.md). |
| Four | [Four-support true flag](../dirk14-eight-old-vertical-d2-four-support-cap/README.md), by strict dimensions and the four independent physical pads. |
| Three, all proper | [Three proper support groups](../dirk14-eight-old-vertical-d2-three-proper-cap/README.md). |
| Three, one at origin | [Three support groups including origin](../dirk14-eight-old-vertical-d2-three-origin-cap/README.md). |
| Two | [Complete two-group exclusion](../dirk14-eight-old-vertical-d2-two-support-cap/README.md), including proper unequal/equal variants and origin. |

This leaves exactly one numerical $H$-support group $y$ that is off and vertically cancelling. The first nonzero reverse clock is $y$ by the self relation already given. Thus $y\ne0$. The zero-pooled group may have two or more physically live entries; none are dropped.

## All cases of S when H has one off support group

Now let $m_S$ count distinct numerical groups outside $y$ carrying actual nonzero entries of $S$, including origin if it carries an entry. Do not count repeated $y$ rows as exterior, and do not count only nonzero pooled $S$ sums.

| Physical exterior support of $S$ | Exact leaf |
| --- | --- |
| Zero or one | [Single exterior exclusion](../dirk14-eight-old-vertical-d2-single-exterior-cap/README.md), which in particular forces the first different proper height to be live before excluding that one-group case. |
| Two | [Two exterior exclusion](../dirk14-eight-old-vertical-d2-two-exterior-cap/README.md), including the separate original [nonproportional at y branch](../dirk14-eight-old-vertical-d2-two-exterior-cap/NONPROPORTIONAL.md). |

For $m_S\ge3$, restrict the actual clock pads $S,XS,X^2S$ to the live exterior labels. They are independent there regardless of repeated copies or grouped sums, and the independent $H$ direction is zero there. The strict dimensions yield the actual common flag $W_8=\mathbb RH+SP_2$, $W_9=\mathbb RH+SP_1$, $W_{10}=\mathbb RH+\mathbb RS$. There are at least five distinct proper clocks different from $y$, so the first three **different nonzero exterior clocks** exist. Their chronological cut is based on the actual clock labels; extra origins, copies or zero marked heights do not advance the cut. Compare each actual normalized $h=H/w$ at $y$ to its first value. The first unequal value, if any, is at $y$ and therefore cannot coincide physically with a new exterior clock.

| Location of the first unequal $h$ at $y$ | Exact leaf |
| --- | --- |
| Before the second different nonzero exterior clock | [Early-y exclusion](../dirk14-eight-old-vertical-d2-early-y-cap/README.md). |
| After the second, before the third | [Middle-y exclusion](../dirk14-eight-old-vertical-d2-middle-y-cap/README.md); the two unequal physical rows with equal adjusted height yield an effective third contact, not a claimed pure original row. |
| After the third, or no unequal $h$ at all | [Late-y and always-flat exclusion](../dirk14-eight-old-vertical-d2-late-y-cap/README.md), which separately forbids a preceding $s$-only change at $y$ and carries the actual omitted-axis $P(y)/h_0$ correction to the virtual fourth. |

These are disjoint and exhaustive. In particular an always-flat $h$ is not discarded because $H$ pools to zero: opposite discrete weights can cancel that same height. The late proof also permits repeated exterior rows, including unequal balanced endpoint heights, and tests the actual donor histories. The resulting contradiction exhausts **only** the restored $D_0=D_1=0$ fold stated above.

## Independent receipts

Run

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The small finite replay checks the case partition, not the rooted order theorem itself. The separate linked leaves retain their scope, source hashes, and deterministic arithmetic entry points; they independently carry the order-to-flag and real chronological proofs.
