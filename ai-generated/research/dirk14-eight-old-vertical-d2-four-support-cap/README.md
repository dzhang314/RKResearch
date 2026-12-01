# Four physical true D2 support groups are also impossible

Keep the exact real
[restored eight-old/twelve-live-late frame](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md),
including the stated literal restore, all individually live
late weights, two proper actual old-overlap rows, and true
$D_0=D_1=0$. Assume real ordinary order fourteen and
true $H=D_2$ with exactly four different numerical
groups in its **physical** support (including any old
overlap groups). This is a count of nonzero actual entries,
not of grouped sums.

## Full HP flag at four groups

The actual $H\in W_{11}$ and the clock pad inclusions
give $HP_3\subseteq W_8$. At four distinct live support
groups these four pads are independent by Vandermonde,
so $\dim W_8=4$ makes this equality. The new
[causal same-clock quotient](../dirk14-causal-clock-quotient-strict-flag/README.md)
requires strict dimensions $4,3,2,1,0$ at
$W_8,\ldots,W_{12}$. Since $HP_2\subseteq W_9$,
$HP_1\subseteq W_{10}$ and $HP_0\subseteq W_{11}$,
those are all equalities.

Equivalently, if $W_9$ is proper, its dimension is
three because the first three pads are independent,
so $W_9=HP_2$. If $W_{10}=W_9$, its clock shift
would put $X^3H$ in $HP_2$, impossible on four
different groups. Similarly $W_{11}$ cannot contain
$XH$ or its clock shift would put $X^2H$ in $HP_1$.
This gives the same full flag without using a
fifth distinct support group.
The causal quotient excludes the only other branch,
$W_9=W_8$.

For clarity, the saturated case also has a direct
physical proof. In that case $X,N^\top$ preserve
$W_8$ and the four independent pads localize it to
one line per support group. Normalize its actual
height to $h=H/w$. At the first physical proper
row where $h=0$ all $W_8$ entries vanish; such a
row exists by the required at least six distinct
nonzero proper clocks. Before this row all previous
proper heights are live. There cannot have been a
first nonflat proper repeat at $y$: for each other
proper group $u\ne y$, its localized
$H\mathbf1_{X=u}$ mark has true output proportional
to $h$ at $y$ by $N^\top$ invariance. The earlier
$u$ heights are still flat and live, so this is its
**pooled scalar tap** times a fixed nonzero height.
The proportionality holds even if that group has
not yet appeared at the old $y$ row (its coefficient
is then zero at that row with live $h$).
Consequently the true action of $t(t-y)$ on both
same-$y$ rows is proportional to their respective
$h$ with the same factor, since origin and all $y$
copies are killed. The genuine scalar action is
instead $J[t(t-y)](y)+h$ by $D_1=0,D_2=h$.
Comparing unequal $h$ would force
$J[t(t-y)](y)=-y^3/6=0$, impossible.
So all previous proper groups are flat.
At the first pure proper row the localized marks
vanish by the same invariance, killing all pooled
taps to earlier flat proper groups different from
self's label. The origin can still have any height,
but the scalar action only sees origin and self,
which cannot pay both true scalar powers one and
two at a nonzero clock. This gives an independent
localized proof of the saturated contradiction.

## Causal exclusion with the full flag

The full flag just earned is precisely the actual
premise of the
[high-support causal coverage](../dirk14-eight-old-vertical-d2-high-support-cap/README.md).
Its five-group assumption earned the flag and was
not used in the subsequent rooted scalar/marked
chronology: the after-two polar transfer, after-three
and after-four first-origin reductions, monomial
propagation, and the nonflat fourth continuation
all use only the six literal scalar and three
literal marked identities and the actual scalar
site lower count. Those are all present here.
Thus the exact four-group case is excluded.

Together with the high-support cap, a surviving
candidate in the restored frame must have no more
than three physical true $H$ support groups.
The earlier
[one-local completeness ledger](../dirk14-eight-old-one-local-axis-complete-cap/README.md)
also forces at least one genuine vertical off
group whose pooled $H$ sum is zero.
No unrestricted real width-twenty claim is made.

## Replay

Run python3 -B replay.py with SymPy, compare
expected.txt and run sha256sum -c SHA256SUMS.
The precise earlier causal replays are pinned
separately and the flag argument above is exact.
