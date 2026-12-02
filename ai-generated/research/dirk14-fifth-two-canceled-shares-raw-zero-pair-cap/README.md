# A genuinely weight-zero pair helper does not complete the flat two-share DIRK14 chart

Use the original twelve-old/eight-new diffuse fifth-print fold
and flat reverse origin of the
[all-live two-share analysis](../dirk14-fifth-two-canceled-shares-all-H-cap/README.md).
The two proper shared labels $s,t$ each have one individually live
new row. There is an off pair at $q\ne0$ with actual reverse
chronology $a$ before $b$, and three distinct proper off singletons,
all individually live. The origin is first and its raw row is zero.
Keep the original $D_0=D_1=0$. Now allow **either physical pair
weight to be exactly zero**; assume only $W_q=w_a+w_b\ne0$.
All labels have the same original distinctness and off/shared
meaning. Then ordinary order fourteen is impossible.

In the genuine two-canceled-share subclass (each pair of opposite
old/new weights individually live), there need be no assumption
on the other late weights. After cancellation at $s,t$ there
are at most eight numerical scalar sites: the three remaining
old slots including $X=1$, the new origin, and the four proper
off labels. A degree-thirteen rule on these must have **all
eight numerical sites**, all with nonzero numerical masses:
if at most seven are live and an endpoint survives, its
nonnegative linear endpoint factor times the square of the
hull of at most six other live labels has degree at most
thirteen and strictly positive integral. If neither endpoint
survives, there are at most six live sites and the hull square
alone suffices. Therefore the only possible individual late
zero is one of the two actual $q$ copies. This does not cover
an old/new shared group where both individual weights vanish,
or different numbers of shared or repeated labels.

## Original raw flags and two valid normalized output functionals

Set $M=N^\mathsf T$ in reverse chronology. The proof of
$W_9^0=K=\langle e_s,e_t,e_a-e_b\rangle$,
$\dim W_{10}^0=2$, $W_{11}^0=\langle H\rangle$,
$H=D_2$, is unchanged by a single pair zero weight.
Indeed the first **live proper** physical row has true
self $X/2$ from $D_1=0$, so $H$ there has entry $wX^3/6\ne0$.
Before it all weighted positive powers vanish. The genuine
strict-drop quotient used in the previous proof still
retains the nonzero numerical $q$ pool. It uses no
deweighting and only transports scalar reads.

Consequently $H,S=MH$, and $D_0,\ldots,D_4$ are all
in $K$, with $H\in W_{11}^0,S\in W_{10}^0$.
In particular $M(X-q)H$ and $M S$ lie in $K$.
For a live singleton row $i$, its actual scalar
coefficient at input $j$ is $M_{ij}w_j/w_i$. Its
scalar functional is the true $P_4$ integral to $X_i$.
For the numerical $q$ group, its actual scalar
coefficient at input $j$ is
\[
             (M_{aj}+M_{bj})w_j/W_q.
\]
It gives the true $P_4$ integral to $q$. These formulas
include both outgoing raw rows even when one has zero
individual weight. For a marked raw input $T$, the
corresponding reads are $(MT)_i/w_i$ and
$((MT)_a+(MT)_b)/W_q$, respectively. No division by the
zero pair weight, or deletion of its output or mark,
is valid or used. In particular the centered input
$(X-q)H$ vanishes on **both** actual pair columns and
has only the two shared entries.

If the first copy $a$ has zero weight, $H$ must have
a nonzero shared entry. The first live proper row
where $H$ is live cannot be an off singleton (by $K$).
If it were $b$, then $H_a=0$ because every earlier
weighted positive power is zero, contradicting
$H_a+H_b=0$. This also proves the correct causal
meaning of a useful zero helper: its own $H$ cannot
be born before two distinct live proper inputs, since
$D_1$ would otherwise kill its only possible nonzero
weighted proper tap.

## Return before the second singleton

Let $u$ be the first proper off singleton. The actual
singleton rule at $u$ and numerical group rule at $q$
both integrate $P_4$ on the common numerical support
$0,s,t,q,u$, frozen unavailable taps being zero.
On the shared donors their zero centered reads
$(X-q)H$ are the true two-cardinal equations at $u,q$.
The determinant in the
[original two-share proof](../dirk14-fifth-two-canceled-shares-full-H-timing-cap/README.md)
is strictly nonzero; thus $H_s=H_t=0$.
This is an immediate contradiction when $a$ is zero.

In the remaining case $H$ is the genuine vertical
$q$ direction, so $a$ is live and the first proper
row, and $S_a=(q/2)H_a$. Both raw sums on the pair
are zero, hence $S_b=(q/2)H_b$ without dividing by
$w_b$. Both shares must precede the first of $b,u$:
if $b$ is earlier, this is necessary for pure $P_4$
at the group, and if $u$ is earlier its zero $H$
read kills the sole $q$ tap and again requires both
shares. The first distinct proper row afterwards
(at one of the shares) is the true $P_2$ rule on
$0,q,d$ and has a live tap at $q$. Therefore at least
one shared entry of $S$ is live. Now apply the same
two-cardinal determinant to $S-(q/2)H$, whose pair
entries are both zero and whose original transpose
has zero numerical sums at $q$ and the singleton.
It kills both shared entries of $S$, a contradiction.

## Return after at least two singletons

When $a$ has zero weight the first two singleton
rows $u,v$ have no scalar tap to the $q$ pair (one
weight zero, the other row future). The first
needs both $s,t$ as earlier scalar donors for $P_4$.
Both literal tap vectors at $s,t$ annihilate the same
nonzero shared input $(X-q)H/w$, by their true centered
read. They are therefore proportional, with the
first tap vector nonzero. Retap these two scalar
donors to $0,u$ in affine proportions. Exactly the
[proportional retap proof](../dirk14-fifth-two-canceled-shares-full-H-timing-cap/README.md)
gives the incompatible cubic/quartic hulls on
$0,u,v$.

When $a$ is live and $b$ is zero, all physical
donors available at the first two singletons are
individually live. The prior all-live late-return
steps only use those actual rows. To spell out
the coverage: if $H$ has two distinct numerical
support labels, the two true $H,XH$ reads kill
all such available taps separately, leaving at
most one exceptional donor label for the first
singleton, impossible for $P_4$. If all three
labels are active, the first singleton needs all
three earlier, and the two marks give a
one-dimensional tap space on them for both rows.
Finally if $H$ is monomial, both rows must avoid
its sole available marked donor; the first
distinct flat proper row gives nonzero $S$ on
one of the two other donors by its actual
nonzero $P_2$ tap, so the additional $S$ read
gives proportional taps on those two.
All these cases have the same incompatible
proportional retap. None reaches or divides
the future zero-return weight.

This no-go is independent of the
[exact local five-row zero-helper prefix](../dirk14-fifth-two-canceled-shares-raw-zero-prefix/README.md),
which remains feasible up to its first proper off singleton.

## Replay

From this directory with Python/SymPy:

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```

The written proof carries the raw flag and original
chronology argument; the replay checks the exact
determinant and scalar obstruction arithmetic.
